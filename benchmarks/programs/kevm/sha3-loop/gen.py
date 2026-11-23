"""Print a VMTests JSON test whose contract hashes a 32-byte word N times, each digest the next input.

Usage: python3 -I gen.py N   (1 <= N <= 65535). README.md describes the contract.
"""
import json, sys

MASK = (1 << 64) - 1
ROUND_CONSTANTS = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
    0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
    0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
]
# ROTATIONS[x][y]: the rho offset of lane (x, y).
ROTATIONS = [[0, 36, 3, 41, 18], [1, 44, 10, 45, 2], [62, 6, 43, 15, 61], [28, 55, 25, 21, 56], [27, 20, 39, 8, 14]]


def rotl(value, shift):
    return ((value << shift) | (value >> (64 - shift))) & MASK if shift else value


def keccak_f(lanes):
    """Keccak-f[1600] on 25 lanes, lane (x, y) at index x + 5 * y."""
    a = [[lanes[x + 5 * y] for y in range(5)] for x in range(5)]
    for constant in ROUND_CONSTANTS:
        c = [a[x][0] ^ a[x][1] ^ a[x][2] ^ a[x][3] ^ a[x][4] for x in range(5)]
        d = [c[(x - 1) % 5] ^ rotl(c[(x + 1) % 5], 1) for x in range(5)]
        a = [[a[x][y] ^ d[x] for y in range(5)] for x in range(5)]  # theta
        b = [[0] * 5 for _ in range(5)]
        for x in range(5):
            for y in range(5):
                b[y][(2 * x + 3 * y) % 5] = rotl(a[x][y], ROTATIONS[x][y])  # rho and pi
        a = [[b[x][y] ^ (~b[(x + 1) % 5][y] & b[(x + 2) % 5][y]) for y in range(5)] for x in range(5)]  # chi
        a[0][0] ^= constant  # iota
    return [a[i % 5][i // 5] for i in range(25)]


def keccak256(message):
    """Keccak-256 as Ethereum uses it: rate 136 bytes, padding 0x01 ... 0x80 (SHA3-256 pads with 0x06)."""
    rate = 136
    padded = bytearray(message) + b"\x01" + bytes(-(len(message) + 1) % rate)
    padded[-1] |= 0x80
    lanes = [0] * 25
    for start in range(0, len(padded), rate):
        for i in range(rate // 8):
            lanes[i] ^= int.from_bytes(padded[start + 8 * i:start + 8 * i + 8], "little")
        lanes = keccak_f(lanes)
    return b"".join(lane.to_bytes(8, "little") for lane in lanes[:4])


# Self-test on every run: the empty message's digest, and that of a word of zeros (the first
# digest the contract computes).
assert keccak256(b"").hex() == "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"
assert keccak256(bytes(32)).hex() == "290decd9548b62a8d60345a988386fc84ba6bc95484008f6362f93160ef3e563"

n = int(sys.argv[1])
if not 1 <= n <= 0xFFFF:
    sys.exit("N must be between 1 and 65535: the loop runs its body before testing the counter")
# PUSH2 N; JUMPDEST (pc 3); PUSH1 32; PUSH1 0; SHA3; PUSH1 0; MSTORE;
# PUSH1 1; SWAP1; SUB; DUP1; PUSH1 3; JUMPI; PUSH1 0; MLOAD; PUSH1 0; SSTORE; STOP
code = bytes([0x61, n >> 8, n & 0xFF, 0x5B, 0x60, 0x20, 0x60, 0, 0x20, 0x60, 0, 0x52,
              0x60, 1, 0x90, 0x03, 0x80, 0x60, 3, 0x57, 0x60, 0, 0x51, 0x60, 0, 0x55, 0x00])
digest = bytes(32)
for _ in range(n):
    digest = keccak256(digest)
addr, caller, code = "0x0f572e5295c57f15886f9b263e2f6d2d6c7b5ec6", "0xcd1722f3947def4cf144679da39c4c32bdc35681", "0x" + code.hex()
acct = lambda storage: {addr: {"balance": "0x0de0b6b3a7640000", "code": code, "nonce": "0x00", "storage": storage}}
json.dump({"sha3loop": {
    "env": {"currentCoinbase": "0x2adc25665018aa1fe0e6bc666dac8fc2697ff9ba", "currentDifficulty": "0x0100",
            "currentGasLimit": "0x0f4240", "currentNumber": "0x00", "currentTimestamp": "0x01"},
    "exec": {"address": addr, "caller": caller, "code": code, "data": "0x", "gas": "0xe8d4a51000",
             "gasPrice": "0x5af3107a4000", "origin": caller, "value": "0x00"},
    "post": acct({"0x00": hex(int.from_bytes(digest, "big"))}), "pre": acct({})}}, sys.stdout)
