//! Instruments a hook module from the command line: `instrument IN OUT [--cap-bytes N]`.
//! IN is a module in the binary format, or in the text format with no named items (a name makes
//! `wat` write a `name` section, which the validator refuses). Writes the instrumented module to
//! OUT and prints its meter's export names and charge count, or the error, exiting nonzero.

use k_rust_hook_meter::{CostModel, instrument};
use k_rust_hook_validate::Limits;

fn main() {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let mut cap = 64 * 1024 * 1024;
    if let Some(at) = args.iter().position(|a| a == "--cap-bytes") {
        cap = args[at + 1].parse().expect("--cap-bytes takes a number");
        args.drain(at..=at + 1);
    }
    let [input, output] = &args[..] else {
        eprintln!("usage: instrument IN OUT [--cap-bytes N]");
        std::process::exit(2);
    };
    let bytes = std::fs::read(input).unwrap_or_else(|error| panic!("{input}: {error}"));
    let bytes = wat::parse_bytes(&bytes).unwrap_or_else(|error| panic!("{input}: {error}"));
    let limits = Limits {
        memory_cap_bytes: cap,
    };
    match instrument(&bytes, &limits, CostModel::OperatorsAndBulkLengths) {
        Ok(instrumented) => {
            std::fs::write(output, &instrumented.bytes)
                .unwrap_or_else(|error| panic!("{output}: {error}"));
            println!(
                "ok {} fuel={} exhausted={} charges={} {input} -> {output}",
                instrumented.validated.identity,
                instrumented.exports.fuel,
                instrumented.exports.exhausted,
                instrumented.charges
            );
        }
        Err(error) => {
            println!("refused {input}: {error}");
            std::process::exit(1);
        }
    }
}
