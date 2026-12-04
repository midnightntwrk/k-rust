# Adapters

Each `[[implementation]]` of `../FLOW.toml` is one of these adapters, run by kink-flow's `compare` once per program (kink-flow README, "The protocol": one process, one request on stdin, one answer on stdout).
Each adapter's header states its leg; this file states only what they share beyond `kink-implementation/6`.

## Serve mode

A one-shot run loads the k-rust binding and opens krust's kcompile of kore.k (`openRunnableDefinitionNative(KORE_K_KRUST_DEFINITION)`, about 0.7 s and 360 MB) before it answers its one row.
Serve mode (`serve.mts`) does that once per process and then answers many rows, each exactly as a one-shot run of the same command answers it.
It is offered by `krust-direct.mts`, `reference-k-direct.mts` and `llvm-direct.mts`.
Measured 2026-12-05 on krust-direct (`default 100`, the first 50 controls' `kore-k.toml`, 21 finals and 29 rejections, under `nice -n 19` on a host at load 40): one-shot runs 2.7 rows/s, 16.8 s CPU, 334 MiB peak per process; one server 46 rows/s (its handshake 0.7 s in), 1.3 s CPU, 321 MiB, and its outputs byte-identical to the one-shot runs'; over 500 rows, 80 rows/s with its resident memory still 320 MiB.

### Starting a server

The serve command is the one-shot command with `--serve` before the adapter's own arguments:

| Leg | One-shot `command` (FLOW.toml) | Serve command |
| --- | --- | --- |
| krust-direct | `bash adapters/krust-direct-capped.sh default 100` | `bash adapters/krust-direct-capped.sh --serve default 100` |
| reference-k-direct | `bun adapters/reference-k-direct.mts` | `bun adapters/reference-k-direct.mts --serve` |
| llvm-direct | `bun adapters/llvm-direct.mts` | `bun adapters/llvm-direct.mts --serve` |

A server runs in the manifest's directory with kink's environment, as a one-shot run does; it has no per-row arguments or environment, so one server answers the rows of one (command, environment).
Its first stdout line is the handshake, `{"serve":"kink-adapter-serve/1","leg":"<name>"}`, written once it has loaded the binding and opened the definition (a warm-up that fails is ignored: each row then meets the failure as a one-shot run does, `unavailable` included).
Ask for a server only where the leg declares one (below, "Detecting support"), and send no row before the handshake: an adapter without serve mode answers `--serve` as a malformed command (krust-direct before this mode: exit 2) or ignores it and waits for a request on stdin (reference-k-direct and llvm-direct before it), so a first line that is not the handshake, or none within the leg's `time_ms`, says the leg has no serve mode: kill it and run the leg one-shot.

### Framing

- Request: one stdin line per row, exactly the line kink writes on a one-shot run's stdin (`{"protocol":"kink-implementation/6","inputs":..}`, with `calls` where the leg's calls are memoized). A one-shot krust-direct reads its whole stdin as the request; a server reads one line, so a request must not hold a raw newline (kink's canonical JSON holds none).
- Response: one stdout line per row, `{"row":{"status":S,"stdout":O,"stderr":E}}`: `S` the one-shot run's exit status, `O` the bytes it prints on stdout after any call lines (its answer document and newline; `""` where it prints none), `E` the bytes it prints on stderr. kink reads `O`, `S` and `E` as it reads a one-shot run's stdout, exit status and stderr.
- A leg with memoized calls (reference-k-direct, llvm-direct, `calls.mts`) converses per row exactly as its one-shot run does: after the request line it writes `{"call":..}`, `{"replayed":..}`, `{"raw":..}` and `{"unavailable":..}` lines, and kink answers each on stdin as today. The row's `{"row":..}` line ends the conversation, where a one-shot run would print its answer and exit. A one-shot run ends a conversation kink stopped (`{"unrecorded":true}`, `{"stop":..}`, any line that is no answer it expects) with no answer, status 0 and a `stopped:` line on stderr; a server answers that row the same way (`O` `""`, `S` 0), having closed the row's backends, and then reads the next request. Closing stdin ends the server (a row in a conversation is then stopped, as a one-shot run is).
- Rows are answered one at a time, in order. For several at once, start several servers (a pool).
- The server writes nothing on its own stderr but a runtime's report of its own death; drain it.

### Isolation and the restart rule

A row shares with the rows before it only the loaded binding module and the opened definition (each adapter's `openKoreK`): the definition is a function of its directory, its lazily built parts (the program parser among them) are built once and never change, and a row asks it only to read finals at `KorePattern`. Every other part of a row (the request, the binding's checks, krust's run, the backends, temporary directories) is made afresh, as a one-shot run makes it. krust's run through the binding (`krustDirectAnswerNative`) reads the readings and picks of its own response, not the process's record of the readings its command took (`k_rust::backend::readings`, which only the `krust` command line reports). What else the binding keeps between calls is scanned, not proven: k-rust-backend's thread-local scopes and counters (diagnostic positions, stop and emission counts) persist on the server's one thread across rows, and none was found that an answer reads; the evidence that none does is the tests (`serve.test.mts`: repeated rows, refused and malformed rows before normal ones) and the measurement below (50 rows in corpus order and reversed, each byte-identical to its one-shot run).
- A server reads the binding file and the definition directory once, when it warms or at its first row that needs them, so it must not outlive the command that started it (kink digests the binding when its command starts; a rebuilt binding or kcompile is another server's).

- A row that throws outside the leg's own answers (a defect, which a one-shot run reports as an uncaught exception, exit 1, in the runtime's own words) is answered `{"row":{"status":1,"stdout":"","stderr":E,"oneshot":true,"restart":true}}`, and the server exits: ask the row one-shot to obtain its failure, and start a new server for the next row.
- A server that exits or dies without a row's `{"row":..}` line (a native crash in the binding, the memory bound of `krust-direct-capped.sh`, which now bounds the whole server: MemoryMax=8G over every row it holds at once) gave that row no answer: ask the row one-shot, and start a new server for the next row.
- kink's `time_ms` stays the only clock: where a row has not ended in time, kill the server (its process group, as for a one-shot run) and read the row as `timeout`, as for a one-shot run; start a new server for the next row. An adapter keeps no clock of its own.
- `memory_mb` is still the peak of one row's run, and a server holds one row at a time, so a server is admitted as one run in flight is, for its whole life.

### Identity and the answer key

Serve mode changes no answer, so it does not change a leg's identity: the per-row work is the same files the identity already names, and `serve.mts` only frames rows, as `calls.mts` only frames calls (neither is in an identity). kink keys an answer by the leg's `command` (the one-shot command), whichever way it was asked, so a record or cache entry made by a server answers a one-shot run and the reverse. The refactor that made the per-row work a function (`answerRow`) changed the adapter files' bytes once, so each leg's identity digest moved with it; that move is the refactor's, not serve mode's.

### Detecting support: a proposal for kink-flow

kink-flow refuses a key of `[[implementation]]` it does not know (`manifest/implementation.rs`, `known_keys`), so FLOW.toml does not state the serve command yet.
The proposal: an optional `serve = [..argv..]`, the serve command above, in no key or digest (like `memory_mb`), which `compare` uses in place of `command` to ask rows, falling back to one-shot runs where the handshake is missing.
Until kink-flow reads it, every leg keeps answering one-shot exactly as before.

Tests: `bun test adapters/serve.test.mts` (in `native/`; the header names the environment) asks rows of one server and of one-shot runs and compares them byte for byte.
