//! Validates hook modules from the command line: `validate PATH... [--cap-bytes N]`.
//! Prints each module's identity, or its refusal, and exits nonzero if any is refused.

use k_rust_hook_validate::{Limits, validate};

fn main() {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let mut cap = 64 * 1024 * 1024;
    if let Some(at) = args.iter().position(|a| a == "--cap-bytes") {
        cap = args[at + 1].parse().expect("--cap-bytes takes a number");
        args.drain(at..=at + 1);
    }
    let limits = Limits {
        memory_cap_bytes: cap,
    };
    let mut refused = false;
    for path in args {
        let bytes = std::fs::read(&path).unwrap_or_else(|error| panic!("{path}: {error}"));
        match validate(&bytes, &limits) {
            Ok(module) => println!("ok      {} {path}", module.identity),
            Err(refusal) => {
                refused = true;
                println!("refused {path}: {refusal}");
            }
        }
    }
    std::process::exit(i32::from(refused));
}
