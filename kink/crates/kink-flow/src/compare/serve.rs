//! An implementation's *serve mode* (`[[implementation]] serve = [..]`): one process, a *server*,
//! that answers many rows, each exactly as a run of the implementation's `command` answers it, so
//! that what a run does before it reads its request (an adapter that loads a native module and
//! opens a compiled definition, say) is done once per server rather than once per row.
//!
//! The framing (`kink-adapter-serve/1`, [`SERVE_PROTOCOL`]):
//!
//! - A server is started from `serve` in the manifest's directory with kink's environment, as a
//!   run of `command` is. Its first stdout line, once it is ready, is its handshake,
//!   `{"serve": "kink-adapter-serve/1", "leg": <name>}`. A first line that is not one, or none
//!   within the leg's `time_ms`, says the leg has no serve mode: the server is killed, and every
//!   row of the leg is a run of `command` for the rest of the command ([`Servers::take`]).
//! - Each row's request is one stdin line: the bytes a run of `command` reads on its stdin, with a
//!   newline. A request that holds a newline of its own is no line, and is asked of `command`.
//! - A leg whose backend calls are memoized (`super::staged`) converses on the server's stdin and
//!   stdout exactly as a run does, and the row ends with one stdout line
//!   `{"row": {"status": S, "stdout": O, "stderr": E}}`: `S` the status a run would exit with, `O`
//!   what it would print on stdout after its call lines, `E` what it would print on stderr. kink
//!   reads `O`, `S` and `E` where it reads a run's stdout, exit status and stderr, by the same code
//!   ([`exit_failure`]), so a row a server answers gives the row, the record and the cache entry a
//!   run gives. A conversation kink ends (`unrecorded`, `stop`) is a row too: kink reads it to its
//!   `{"row": ..}` line, and the server reads the next request.
//! - Rows are answered one at a time; several at once are several servers ([`Servers`]).
//!
//! What is not a row's answer is asked again of `command`, where the row's answer is: a row the
//! server marks `"oneshot": true` (a defect, whose failure only a run states in its own words),
//! and a server that ends, or writes a line that is neither the conversation's nor a row's end,
//! before the row's end (a native crash, a memory bound that kills the server). The server is then
//! killed (by its process, never by a pattern) and the next row starts another. A row marked
//! `"restart": true` is the server's last: it is killed once the row is read. The clock is the
//! leg's `time_ms`, started when the request is sent (a server's start and handshake are no
//! row's): a row it cancels is `timeout`, as a run it cancels is, and its server is killed, never
//! asked again.
//!
//! An implementation's identity is its files' and its answers are keyed by its `command`, so a
//! record or cache entry a server made answers a run of `command` and the reverse: `serve` is in no
//! key, digest or record, and not in the declaration's value.

use super::*;
use std::collections::{HashSet, VecDeque};
use std::io::BufRead;
use std::sync::{Mutex, PoisonError};

/// The protocol a server's handshake names (module documentation).
pub const SERVE_PROTOCOL: &str = "kink-adapter-serve/1";

/// The peak memory, in MiB, a row in flight on a server is admitted at under `--jobs`
/// (`super::jobs`) where it is below the leg's `memory_mb`: a server holds one row at a time, and
/// what a run of `command` loads before its request (counted in `memory_mb`) a server holds once.
/// Measured by krs on its krust-direct leg (`krs/semantics/kore/native/adapters/README.md`,
/// "Serve mode", 2026-12-05): a one-shot run peaked at 334 MiB; one server over 50 rows peaked at
/// 321 MiB, and over 500 rows its resident memory stayed at 320 MiB. 350 MiB covers both. It
/// admits a row of a memoized leg's walk too (no backend starts in it); a record conversation,
/// which starts backends, is admitted at `calls.memory_mb` as ever.
pub(crate) const SERVE_WORKER_MIB: u64 = 350;

/// The failure kind of a row a server gave no answer to (module documentation): never a row's,
/// it is asked again of the implementation's `command` ([`ask`], `super::staged`).
pub(super) const SERVE_LOST: &str = "serve-lost";

/// The memory a row of `implementation` is admitted at under `--jobs`: its `memory_mb`, at most
/// [`SERVE_WORKER_MIB`] where it declares `serve`.
#[must_use]
pub(super) fn row_memory_mb(implementation: &ImplementationSection) -> Option<u64> {
    match (&implementation.serve, implementation.memory_mb) {
        (Some(_), Some(memory_mb)) => Some(memory_mb.min(SERVE_WORKER_MIB)),
        (_, memory_mb) => memory_mb,
    }
}

/// The lines a process prints on stdout, each with its newline (the last without one where it
/// ends without), read on a thread of their own; `None` once stdout is closed.
pub(super) type Lines = mpsc::Receiver<Option<std::io::Result<Vec<u8>>>>;

/// A process started with its stdio piped: its stdin written by a thread of its own (so a write it
/// does not read never holds kink), its stdout read line by line and its stderr to its end, each
/// on a thread of its own.
pub(super) struct Piped {
    pub(super) child: std::process::Child,
    /// Dropped, the writer thread ends and the stdin is closed.
    stdin: Option<mpsc::Sender<Vec<u8>>>,
    pub(super) lines: Lines,
    pub(super) stderr: mpsc::Receiver<Vec<u8>>,
}

impl Piped {
    /// Start `command` (its first word resolved by [`executable`]) in `root`.
    pub(super) fn spawn(command: &[String], root: &Path) -> Result<Self, Failure> {
        let (program, arguments) = command.split_first().expect("a command has a first word");
        let mut child = Command::new(executable(program, root))
            .args(arguments)
            .current_dir(root)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|error| Failure::new("spawn", format!("cannot start `{program}`: {error}")))?;
        let stdout = child.stdout.take().expect("stdout is piped");
        let mut stderr = child.stderr.take().expect("stderr is piped");
        let mut stdin = child.stdin.take().expect("stdin is piped");
        // A write the process does not read (it never reads, or exited) blocks or fails here, on
        // this thread, never on the one that keeps the clock; it ends once the sender is dropped,
        // or at a failed write (the process killed at the deadline, say).
        let (send_in, writes) = mpsc::channel::<Vec<u8>>();
        std::thread::spawn(move || {
            for line in writes {
                if stdin.write_all(&line).and_then(|()| stdin.flush()).is_err() {
                    return;
                }
            }
        });
        let (send, lines) = mpsc::channel();
        std::thread::spawn(move || {
            let mut reader = std::io::BufReader::new(stdout);
            loop {
                let mut line = Vec::new();
                match reader.read_until(b'\n', &mut line) {
                    Ok(0) => {
                        let _ = send.send(None);
                        return;
                    }
                    Ok(_) => {
                        if send.send(Some(Ok(line))).is_err() {
                            return;
                        }
                    }
                    Err(error) => {
                        let _ = send.send(Some(Err(error)));
                        return;
                    }
                }
            }
        });
        let (send_err, err) = mpsc::channel();
        std::thread::spawn(move || {
            let mut bytes = Vec::new();
            let _ = stderr.read_to_end(&mut bytes);
            let _ = send_err.send(bytes);
        });
        Ok(Self {
            child,
            stdin: Some(send_in),
            lines,
            stderr: err,
        })
    }

    /// Have `line` written to the process's stdin; never waits.
    pub(super) fn send(&self, line: Vec<u8>) {
        if let Some(stdin) = &self.stdin {
            let _ = stdin.send(line);
        }
    }

    /// Close the process's stdin.
    pub(super) fn close(&mut self) {
        drop(self.stdin.take());
    }

    /// Kill the process (by its own handle, never by a pattern) and reap it.
    pub(super) fn kill(&mut self) {
        self.close();
        let _ = self.child.kill();
        let _ = self.child.wait();
    }

    /// The next stdout line, waiting until `deadline` at most.
    pub(super) fn read(&self, deadline: Instant) -> Next {
        match self
            .lines
            .recv_timeout(deadline.saturating_duration_since(Instant::now()))
        {
            Ok(Some(Ok(line))) => Next::Line(line),
            Ok(Some(Err(error))) => Next::Error(error),
            Ok(None) | Err(mpsc::RecvTimeoutError::Disconnected) => Next::End,
            Err(mpsc::RecvTimeoutError::Timeout) => Next::Timeout,
        }
    }
}

/// What [`Piped::read`] gives.
pub(super) enum Next {
    Line(Vec<u8>),
    /// Stdout cannot be read.
    Error(std::io::Error),
    /// Stdout is closed.
    End,
    /// The deadline passed first.
    Timeout,
}

/// The end of a row, its `{"row": ..}` line read ([`row_end`]).
#[derive(Debug, Eq, PartialEq)]
pub(super) struct Row {
    pub(super) status: i32,
    pub(super) stdout: Vec<u8>,
    pub(super) stderr: Vec<u8>,
    /// `oneshot`: the row is no answer; it is asked of the implementation's `command`.
    pub(super) oneshot: bool,
    /// `restart`: the server ends after this row.
    pub(super) restart: bool,
}

impl Row {
    /// The row's stdout as the lines a run would have printed ([`Lines`]): each with its newline,
    /// the last without one where `stdout` ends without.
    pub(super) fn lines(&self) -> VecDeque<Vec<u8>> {
        self.stdout
            .split_inclusive(|byte| *byte == b'\n')
            .map(<[u8]>::to_vec)
            .collect()
    }

    /// The failure a run that exited with the row's status and stderr gives, `None` for status 0.
    pub(super) fn failure(&self) -> Option<Failure> {
        (self.status != 0).then(|| {
            exit_failure(
                Some(self.status),
                None,
                (!self.stderr.is_empty()).then(|| quoted_end(&self.stderr)),
            )
        })
    }
}

/// `line` read as a row's end: `None` where it is no `{"row": ..}` line (one key, `row`);
/// `Some(Err(why))` where it is one of another shape than `{status, stdout, stderr}` (an integer
/// and two strings) with `oneshot` and `restart` booleans where written.
pub(super) fn row_end(line: &[u8]) -> Option<Result<Row, String>> {
    let Ok(Value::Object(mut object)) = serde_json::from_slice::<Value>(line) else {
        return None;
    };
    if object.len() != 1 {
        return None;
    }
    let row = object.remove("row")?;
    let shape = || {
        format!(
            "a row ends with `{{\"row\": {{\"status\": <integer>, \"stdout\": <text>, \"stderr\": \
             <text>}}}}` (with `oneshot` and `restart` booleans where written); the server wrote \
             {row}"
        )
    };
    let Value::Object(fields) = &row else {
        return Some(Err(shape()));
    };
    let known = ["status", "stdout", "stderr", "oneshot", "restart"];
    if fields.keys().any(|key| !known.contains(&key.as_str())) {
        return Some(Err(shape()));
    }
    let flag = |name: &str| match fields.get(name) {
        None => Some(false),
        Some(Value::Bool(flag)) => Some(*flag),
        Some(_) => None,
    };
    let status = fields
        .get("status")
        .and_then(Value::as_i64)
        .and_then(|status| i32::try_from(status).ok());
    let text = |name: &str| fields.get(name).and_then(Value::as_str);
    match (
        status,
        text("stdout"),
        text("stderr"),
        flag("oneshot"),
        flag("restart"),
    ) {
        (Some(status), Some(stdout), Some(stderr), Some(oneshot), Some(restart)) => Some(Ok(Row {
            status,
            stdout: stdout.as_bytes().to_vec(),
            stderr: stderr.as_bytes().to_vec(),
            oneshot,
            restart,
        })),
        _ => Some(Err(shape())),
    }
}

/// Whether `line` is a server's handshake (module documentation).
fn handshake(line: &[u8]) -> bool {
    let Ok(Value::Object(object)) = serde_json::from_slice::<Value>(line) else {
        return false;
    };
    object.len() == 2
        && object.get("serve").and_then(Value::as_str) == Some(SERVE_PROTOCOL)
        && object.get("leg").is_some_and(Value::is_string)
}

/// A server, past its handshake: the argv and directory it was started from, and its process.
pub(super) struct Worker {
    key: (Vec<String>, PathBuf),
    pub(super) piped: Piped,
}

/// The servers of one compare: those idle, each ready for its next row, and the legs whose serve
/// command gave no handshake, whose rows are asked of `command`. A row takes an idle server of
/// its leg or starts one, and gives it back once its row ended; so a leg has as many servers as
/// it ever had rows in flight at once, which `--jobs` and the memory admission bound
/// (`super::jobs`). Every server is killed when the compare ends (a server reads the binding and
/// definition it was started with, so it must not outlive its command).
#[derive(Default)]
pub(super) struct Servers {
    idle: Mutex<Vec<Worker>>,
    refused: Mutex<HashSet<(Vec<String>, PathBuf)>>,
}

impl Servers {
    /// A server of `serve` in `root` ready for a row: an idle one, else one started now, once its
    /// handshake is read (within `limit`). `None` where the leg gave no handshake, now or before:
    /// the row is asked of `command`.
    pub(super) fn take(&self, serve: &[String], root: &Path, limit: Duration) -> Option<Worker> {
        let key = (serve.to_vec(), root.to_path_buf());
        {
            let mut idle = self.idle.lock().unwrap_or_else(PoisonError::into_inner);
            if let Some(position) = idle.iter().position(|worker| worker.key == key) {
                return Some(idle.swap_remove(position));
            }
        }
        if self
            .refused
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .contains(&key)
        {
            return None;
        }
        let started = Instant::now();
        let Ok(mut piped) = Piped::spawn(serve, root) else {
            self.refuse(key);
            return None;
        };
        match piped.read(started + limit) {
            Next::Line(line) if handshake(&line) => Some(Worker { key, piped }),
            _ => {
                piped.kill();
                self.refuse(key);
                None
            }
        }
    }

    fn refuse(&self, key: (Vec<String>, PathBuf)) {
        self.refused
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .insert(key);
    }

    /// `worker`, whose row ended, ready for the next.
    pub(super) fn give_back(&self, worker: Worker) {
        self.idle
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push(worker);
    }

    /// How many servers are idle (for tests).
    #[cfg(test)]
    pub(super) fn idle(&self) -> usize {
        self.idle
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .len()
    }
}

impl Drop for Servers {
    fn drop(&mut self) {
        let idle = self.idle.get_mut().unwrap_or_else(PoisonError::into_inner);
        for mut worker in idle.drain(..) {
            worker.piped.kill();
        }
    }
}

/// The answer of the run of `command` in `directory` on `request` under `limit`, asked of a
/// server of `serve` where the implementation declares one and its leg has one (module
/// documentation), else of a run of `command` ([`run_process`]).
pub(super) fn ask(
    servers: &Servers,
    command: &[String],
    serve: Option<&[String]>,
    directory: &Path,
    request: Vec<u8>,
    limit: Duration,
) -> Result<Ran, Failure> {
    let Some(serve) = serve else {
        return run_process(command, directory, request, limit);
    };
    let mut line = request.clone();
    if line.last() != Some(&b'\n') {
        line.push(b'\n');
    }
    if line[..line.len() - 1].contains(&b'\n') {
        return run_process(command, directory, request, limit);
    }
    let Some(mut worker) = servers.take(serve, directory, limit) else {
        return run_process(command, directory, request, limit);
    };
    let started = Instant::now();
    worker.piped.send(line);
    let row = match worker.piped.read(started + limit) {
        Next::Line(line) => row_end(&line),
        Next::Timeout => {
            worker.piped.kill();
            return Err(timeout_failure(limit));
        }
        Next::End | Next::Error(_) => None,
    };
    let row = match row {
        Some(Ok(row)) if !row.oneshot => row,
        // No answer: the server died, broke the framing, or marked the row one-shot.
        _ => {
            worker.piped.kill();
            return run_process(command, directory, request, limit);
        }
    };
    let wall_ms = u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);
    if row.restart {
        worker.piped.kill();
    } else {
        servers.give_back(worker);
    }
    match row.failure() {
        Some(failure) => Err(failure),
        None => Ok(Ran {
            stdout: row.stdout,
            wall_ms,
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_row_end_is_read_by_its_shape() {
        assert_eq!(row_end(b"{\"call\": {}}\n"), None);
        assert_eq!(row_end(b"{\"end\": \"final\"}\n"), None);
        assert_eq!(row_end(b"not json\n"), None);
        let row = row_end(b"{\"row\":{\"status\":0,\"stdout\":\"a\\nb\",\"stderr\":\"\"}}\n")
            .unwrap()
            .unwrap();
        assert_eq!(
            row.lines(),
            VecDeque::from([b"a\n".to_vec(), b"b".to_vec()])
        );
        assert!(row.failure().is_none());
        let row = row_end(
            b"{\"row\":{\"status\":1,\"stdout\":\"\",\"stderr\":\"x\",\"oneshot\":true,\"restart\":true}}",
        )
        .unwrap()
        .unwrap();
        assert!(row.oneshot && row.restart);
        assert!(row.lines().is_empty());
        assert_eq!(
            row.failure().unwrap(),
            Failure {
                exit_code: Some(1),
                stderr: Some("x".to_owned()),
                ..Failure::new("exit", "it exited with status 1")
            }
        );
        for wrong in [
            "{\"row\":{\"status\":\"0\",\"stdout\":\"\",\"stderr\":\"\"}}",
            "{\"row\":{\"status\":0,\"stdout\":\"\"}}",
            "{\"row\":{\"status\":0,\"stdout\":\"\",\"stderr\":\"\",\"more\":1}}",
            "{\"row\":{\"status\":0,\"stdout\":\"\",\"stderr\":\"\",\"restart\":1}}",
            "{\"row\":[]}",
        ] {
            assert!(matches!(row_end(wrong.as_bytes()), Some(Err(_))), "{wrong}");
        }
    }

    /// A server of the fake leg: its handshake (none with a `nohandshake` file), then per row by
    /// the request's word: `restart` a defect's row (`oneshot`, `restart`) and its exit, `crash`
    /// an exit with no row, `sleep` a row that never ends, `fail` a failure, any other an answer.
    /// Each start leaves a file under `servers/`.
    const SERVER: &str = r#"#!/bin/sh
mkdir -p servers; mktemp servers/s.XXXXXX > /dev/null
if [ -e nohandshake ]; then echo 'usage: run'; exit 2; fi
echo '{"serve":"kink-adapter-serve/1","leg":"fake"}'
while IFS= read -r req; do
  case "$req" in
    *restart*) printf '%s\n' '{"row":{"status":1,"stdout":"","stderr":"serve: threw\n","oneshot":true,"restart":true}}'; exit 0 ;;
    *crash*) exit 9 ;;
    *sleep*) exec sleep 30 ;;
    *fail*) printf '%s\n' '{"row":{"status":3,"stdout":"","stderr":"bad input\n"}}' ;;
    *) printf '{"row":{"status":0,"stdout":"answer %s\\n","stderr":""}}\n' "$req" ;;
  esac
done
"#;

    /// A run of the fake leg, which answers each row as its server does; each run leaves a file
    /// under `runs/`.
    const RUN: &str = r#"#!/bin/sh
mkdir -p runs; mktemp runs/r.XXXXXX > /dev/null
req=$(cat)
case "$req" in
  *restart*) echo 'threw' >&2; exit 1 ;;
  *fail*) echo 'bad input' >&2; exit 3 ;;
  *) printf 'answer %s\n' "$req" ;;
esac
"#;

    fn leg(name: &str) -> PathBuf {
        let dir =
            std::env::temp_dir().join(format!("kink-flow-serve-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        for (file, text) in [("server", SERVER), ("run", RUN)] {
            std::fs::write(dir.join(file), text).unwrap();
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                std::fs::set_permissions(dir.join(file), std::fs::Permissions::from_mode(0o755))
                    .unwrap();
            }
        }
        dir
    }

    fn count(dir: &Path, sub: &str) -> usize {
        std::fs::read_dir(dir.join(sub)).map_or(0, Iterator::count)
    }

    /// The leg's row `request`, asked of a server (`served`) or of a run.
    fn asked(servers: &Servers, dir: &Path, request: &str, served: bool) -> Result<Ran, Failure> {
        let serve = ["./server".to_owned()];
        ask(
            servers,
            &["./run".to_owned()],
            served.then_some(&serve[..]),
            dir,
            request.as_bytes().to_vec(),
            Duration::from_millis(2000),
        )
    }

    /// What a row gives the record path: its stdout, or its failure.
    fn given(answer: Result<Ran, Failure>) -> Result<Vec<u8>, Failure> {
        answer.map(|ran| ran.stdout)
    }

    /// One server answers row after row once its handshake is read, each row as a run answers it
    /// (an answer, a failure), and is kept between rows.
    #[test]
    fn a_server_answers_rows_as_runs_do() {
        let dir = leg("rows");
        let servers = Servers::default();
        for request in ["r1", "r2", "fail", "r3"] {
            let served = given(asked(&servers, &dir, request, true));
            let run = given(asked(&servers, &dir, request, false));
            assert_eq!(served, run, "{request}");
        }
        assert_eq!(
            given(asked(&servers, &dir, "r4", true)).unwrap(),
            b"answer r4\n"
        );
        assert_eq!(count(&dir, "servers"), 1, "one server for every row");
        assert_eq!(count(&dir, "runs"), 4, "only the rows asked of runs ran");
        assert_eq!(servers.idle(), 1);
    }

    /// A row the server marks `oneshot` and `restart` is asked of a run, which states the
    /// failure in its own words; the next row starts another server.
    #[test]
    fn a_restart_row_is_asked_of_a_run_and_the_next_row_of_a_new_server() {
        let dir = leg("restart");
        let servers = Servers::default();
        assert_eq!(
            given(asked(&servers, &dir, "r1", true)).unwrap(),
            b"answer r1\n"
        );
        let restarted = given(asked(&servers, &dir, "restart", true));
        assert_eq!(restarted, given(asked(&servers, &dir, "restart", false)));
        assert_eq!(restarted.unwrap_err().stderr.as_deref(), Some("threw\n"));
        assert_eq!(
            count(&dir, "runs"),
            2,
            "the restart row ran once for each ask"
        );
        assert_eq!(
            given(asked(&servers, &dir, "r2", true)).unwrap(),
            b"answer r2\n"
        );
        assert_eq!(count(&dir, "servers"), 2);
        assert_eq!(count(&dir, "runs"), 2);
    }

    /// A server that dies mid-row gave that row no answer: it is asked of a run, and the next
    /// row starts another server.
    #[test]
    fn a_crash_mid_row_is_asked_of_a_run() {
        let dir = leg("crash");
        let servers = Servers::default();
        assert_eq!(
            given(asked(&servers, &dir, "crash", true)).unwrap(),
            b"answer crash\n"
        );
        assert_eq!(count(&dir, "runs"), 1);
        assert_eq!(servers.idle(), 0);
        assert_eq!(
            given(asked(&servers, &dir, "r1", true)).unwrap(),
            b"answer r1\n"
        );
        assert_eq!(count(&dir, "servers"), 2);
    }

    /// The clock cancels a row as it cancels a run: `timeout`, its server killed and never
    /// asked again, and the next row starts another.
    #[test]
    fn a_row_past_its_clock_times_out_and_its_server_is_killed() {
        let dir = leg("timeout");
        let servers = Servers::default();
        let started = Instant::now();
        let failure = given(asked(&servers, &dir, "sleep", true)).unwrap_err();
        assert_eq!(failure, timeout_failure(Duration::from_millis(2000)));
        assert!(started.elapsed() < Duration::from_secs(10));
        assert_eq!(count(&dir, "runs"), 0, "a timeout is no lost row");
        assert_eq!(servers.idle(), 0);
        assert_eq!(
            given(asked(&servers, &dir, "r1", true)).unwrap(),
            b"answer r1\n"
        );
        assert_eq!(count(&dir, "servers"), 2);
    }

    /// A first line that is no handshake says the leg has no serve mode: its rows are runs,
    /// and no server is started again.
    #[test]
    fn a_leg_without_a_handshake_is_run() {
        let dir = leg("nohandshake");
        std::fs::write(dir.join("nohandshake"), "").unwrap();
        let servers = Servers::default();
        for request in ["r1", "r2"] {
            assert_eq!(
                given(asked(&servers, &dir, request, true)).unwrap(),
                format!("answer {request}\n").into_bytes()
            );
        }
        assert_eq!(count(&dir, "servers"), 1);
        assert_eq!(count(&dir, "runs"), 2);
    }

    #[test]
    fn a_handshake_names_the_protocol_and_a_leg() {
        assert!(handshake(
            b"{\"serve\":\"kink-adapter-serve/1\",\"leg\":\"krust-direct\"}\n"
        ));
        assert!(!handshake(
            b"{\"serve\":\"kink-adapter-serve/2\",\"leg\":\"x\"}\n"
        ));
        assert!(!handshake(b"{\"serve\":\"kink-adapter-serve/1\"}\n"));
        assert!(!handshake(b"{\"end\":\"final\"}\n"));
    }
}
