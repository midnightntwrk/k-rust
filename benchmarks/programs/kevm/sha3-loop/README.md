# KEVM SHA3 loop (VMTests)

Origin: HM-22c of the 2026-11 hook-modules effort, to compare `KRYPTO` served natively with `KRYPTO` served from its wasm hook module on keccak-heavy KEVM execution.

`python3 -I gen.py N` (1 <= N <= 65535) prints a VMTests JSON test, in the shape of `../storage-loop/gen.py`'s, whose code hashes the 32-byte word at memory offset 0 N times, each digest stored back as the next input, then stores the last digest in slot 0:

```
PUSH2 N; JUMPDEST; PUSH1 32; PUSH1 0; SHA3; PUSH1 0; MSTORE;
PUSH1 1; SWAP1; SUB; DUP1; PUSH1 3; JUMPI; PUSH1 0; MLOAD; PUSH1 0; SSTORE; STOP
```

The loop runs its body before testing the counter, so N = 0 is refused.
Each iteration is 12 opcodes with one `SHA3` (one `KRYPTO.keccak256` application, through KEVM's `keccak` function), against 13 opcodes and no hash in `../storage-loop`; the whole run is `12 N + 6` opcodes.
Every input differs from every earlier one (the chain of digests does not repeat), so no evaluation of the hook can be served from an earlier identical one.

The `post` state is `{0x00: keccak^N(32 zero bytes)}`, computed by the generator.
Python's standard library has no Keccak-256 (`hashlib.sha3_256` is SHA3-256, which pads with `0x06` where Keccak pads with `0x01`), so `gen.py` implements Keccak-f[1600] and the Keccak-256 sponge (rate 136 bytes) itself.
Every run asserts two known digests first: Keccak-256 of the empty message (`c5d24601...5d85a470`) and of 32 zero bytes (`290decd9...0ef3e563`, the first digest the contract computes).
When it was written, the implementation was also checked against OpenSSL's `KECCAK-256` (through `hashlib.new`, where the OpenSSL build has it) on messages of 0 to 1024 bytes across the rate boundary, and the `post` state for N in {1, 2, 3, 4, 64, 256, 1024} against a small interpreter of the contract's opcodes.

The driver checks the `post` state: a run that matches ends in `<mode> SUCCESS` with exit 0, a wrong digest ends with exit 1.
