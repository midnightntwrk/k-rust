// serve: an adapter's persistent mode (README.md, "Serve mode"): one process answers many rows,
// each exactly as a one-shot run of the same command answers it, so that the binding is loaded and
// krust's kcompile of kore.k opened once per process instead of once per row.
//
//   bun adapters/<leg>.mts --serve [ARGS..]   (the one-shot command's ARGS after --serve)
//
// The server writes one handshake line, `{"serve": "kink-adapter-serve/1", "leg": NAME}`, once it
// has warmed (loaded the binding and opened the definition where its environment names them; a
// warm-up that fails is ignored, and each row then meets the failure as a one-shot run does). Then
// each stdin line is one row's request, the line kink writes on a one-shot run's stdin; a leg with
// memoized backend calls (calls.mts) converses on the same stdin and stdout as its one-shot run
// does. Each row ends with one line, `{"row": {status, stdout, stderr}}`: the one-shot run's exit
// status, the bytes it prints on stdout after any call lines (its answer and newline, or nothing),
// and the bytes it prints on stderr. A row that throws outside the leg's own answers (a defect,
// which a one-shot run reports as an uncaught exception with the runtime's own text) is answered
// `{"row": {status: 1, stdout: "", stderr, oneshot: true, restart: true}}`, and the server exits:
// its failure is not reproduced byte for byte here, and the state it leaves is not trusted. The
// server exits at the end of its stdin.
//
// Nothing here reads a request or an answer: rows are passed through as bytes.

import { Lines } from "./calls.mts";

export const SERVE_PROTOCOL = "kink-adapter-serve/1";
export const SERVE_FLAG = "--serve";

// What a one-shot run of the row gives: its exit status, its stdout after any call lines, and its
// stderr.
export type Row = { status: number; stdout: string; stderr: string };

const say = (value: unknown) => process.stdout.write(JSON.stringify(value) + "\n");

export async function serve(leg: string, warm: () => void, answer: (request: string, lines: Lines) => Row | Promise<Row>): Promise<void> {
  const lines = new Lines();
  try {
    warm();
  } catch {
    // Each row meets the failure itself, as a one-shot run does.
  }
  say({ serve: SERVE_PROTOCOL, leg });
  try {
    for (let request = await lines.next(); request !== null; request = await lines.next()) {
      let row: Row;
      try {
        row = await answer(request, lines);
      } catch (e) {
        const why = e instanceof Error ? (e.stack ?? e.message) : String(e);
        say({ row: { status: 1, stdout: "", stderr: `${leg}: serve: the row threw outside the leg's answers; ask it one-shot: ${why}\n`, oneshot: true, restart: true } });
        return;
      }
      say({ row });
    }
  } finally {
    lines.close();
  }
}
