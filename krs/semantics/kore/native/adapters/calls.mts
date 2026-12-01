// calls: an adapter's side of kink's memoized backend calls (kink-flow README, "Memoized backend
// calls"; kink-flow src/compare/staged.rs), shared by reference-k-direct and llvm-direct.
//
// A leg that declares `calls = { identity }` is sent its request as one stdin line with
// `calls = {protocol, misses}`, and stdin stays open. Before each backend call the adapter states
// it, `{"call": {"session", "request"}}`: `session` the bytes the backend was started with,
// `request` the bytes the call sends. kink answers `{"raw": ..}` (the call's record: no backend
// runs), `{"run": true}` (no record, and the call may be made), or anything else, a stop (no
// record and no call may be made, or kink ended the conversation). A call made live is first
// preceded by a replay of the session's earlier requests its live backend was not sent (all of
// them at a lazy start), each reply stated as `{"replayed": ..}` and checked by kink, which
// answers `{"continue": true}` or a stop; then the call's reply is stated as `{"raw": ..}`.
//
// Nothing here reads, compares or rewrites a request or a reply: they are passed through as kink
// hashes and records them. A reply made live is handed to the leg's logic as its JSON round trip
// with each object's keys in kink's canonical order (sortedKeys), so the leg reads the same value
// whether it was recorded or made now.

import * as readline from "node:readline";

export const CALLS_PROTOCOL = "kink-implementation-calls/1";

// kink stopped the conversation (no record and no call may be made, a replay diverged, or its stdin
// ended): the adapter closes its backends and exits, and kink reads none of its output.
export class Stopped extends Error {}

// A reference tool missing on this host: no reply, which kink never records.
export class Unavailable extends Error {}

// The adapter's stdin, read line by line by one reader for the whole conversation, so no byte
// after the request line is lost to a second reader.
export class Lines {
  private iterator: AsyncIterator<string>;
  private reader: readline.Interface;
  constructor() {
    this.reader = readline.createInterface({ input: process.stdin, crlfDelay: Infinity });
    this.iterator = this.reader[Symbol.asyncIterator]();
  }
  async next(): Promise<string | null> {
    const line = await this.iterator.next();
    return line.done ? null : line.value;
  }
  close() {
    this.reader.close();
  }
}

const say = (value: unknown) => process.stdout.write(JSON.stringify(value) + "\n");

// kink records a reply as its canonical JSON (serde_json's, each object's keys in the byte order of
// their UTF-8) and serves it as recorded. A reply made live is handed to the leg in that same form,
// each object's keys in that order, so that the leg reads the same value, key order included,
// whether the reply was recorded or made now: a later request the leg builds from a reply (a
// server's state passed on to `execute`), or a reason that quotes one, then has the same bytes on
// every compare, and is served from its record. Before this, the first fill built such a request
// from the server's own key order and every later fill from the record's, so it was never served.
// A JSON.parse reviver, so the reordering is no deeper recursion than the parse itself.
function sortedKeys(_key: string, value: unknown): unknown {
  if (value === null || typeof value !== "object" || Array.isArray(value)) return value;
  const object = value as Record<string, unknown>;
  const keys = Object.keys(object).sort((a, b) => Buffer.compare(Buffer.from(a, "utf8"), Buffer.from(b, "utf8")));
  return Object.fromEntries(keys.map((k) => [k, object[k]]));
}

// One call to a session's live backend, kept to replay it.
type Earlier = { send: () => Promise<unknown> };

class Session {
  earlier: Earlier[] = [];
  live = 0; // how many of `earlier` the live backend was sent
}

// The calls of one conversation, by session bytes.
export class Calls {
  private sessions = new Map<string, Session>();
  constructor(private lines: Lines) {}

  private async answer(): Promise<Record<string, unknown>> {
    const line = await this.lines.next();
    if (line === null) throw new Stopped("kink closed the conversation");
    try {
      const value = JSON.parse(line);
      if (typeof value === "object" && value !== null) return value;
    } catch {}
    throw new Stopped(`kink answered no JSON object: ${line.slice(0, 200)}`);
  }

  // Makes `send` live and returns its reply as kink would serve it from its record; a missing
  // tool is stated as no reply and stops.
  private async live(send: () => Promise<unknown>): Promise<unknown> {
    try {
      return JSON.parse(JSON.stringify(await send()), sortedKeys);
    } catch (e) {
      if (e instanceof Unavailable) {
        say({ unavailable: e.message });
        throw new Stopped(e.message);
      }
      throw e;
    }
  }

  // The call `request` of the session started from `session`: its recorded reply, or, where kink
  // has it made, `send`'s, after the session's earlier requests are replayed.
  async call<T>(session: string, request: string, send: () => Promise<T>): Promise<T> {
    let state = this.sessions.get(session);
    if (!state) this.sessions.set(session, (state = new Session()));
    say({ call: { session, request } });
    const answer = await this.answer();
    if ("raw" in answer && Object.keys(answer).length === 1) {
      state.earlier.push({ send });
      return answer.raw as T;
    }
    if (answer.run !== true) throw new Stopped(`kink answered ${JSON.stringify(answer).slice(0, 200)}`);
    for (; state.live < state.earlier.length; state.live++) {
      say({ replayed: await this.live(state.earlier[state.live].send) });
      const go = await this.answer();
      if (go.continue !== true) throw new Stopped(`the replay stopped: ${JSON.stringify(go).slice(0, 200)}`);
    }
    const reply = await this.live(send);
    say({ raw: reply });
    state.earlier.push({ send });
    state.live = state.earlier.length;
    return reply as T;
  }
}

// The request's `calls`, where the leg declares them; null for a plain request.
export function callsOf(request: { calls?: { protocol?: unknown; misses?: unknown } }): { misses: string } | null {
  if (request.calls === undefined) return null;
  if (request.calls.protocol !== CALLS_PROTOCOL || typeof request.calls.misses !== "string") {
    throw new Error(`the request's calls are not ${CALLS_PROTOCOL}: ${JSON.stringify(request.calls)}`);
  }
  return { misses: request.calls.misses };
}

// The request: stdin's first line (kink's request is one line, and under memoized calls stdin stays
// open after it), or, where that line is no JSON, the whole of stdin (a request written by hand).
export async function requestText(lines: Lines): Promise<string> {
  const first = (await lines.next()) ?? "";
  try {
    JSON.parse(first);
    return first;
  } catch {}
  const rest = [first];
  for (let line = await lines.next(); line !== null; line = await lines.next()) rest.push(line);
  return rest.join("\n");
}
