#!/usr/bin/env bash
# krust-direct-capped: the L3 leg's command (FLOW.toml, implementation krust-direct), the adapter
# krust-direct.mts run inside a memory bound of its own.
#
#   bash adapters/krust-direct-capped.sh MODE [DEPTH]   (kink runs it in native/, one request on stdin)
#
# Why: kink-flow compare starts one adapter per case, and nothing bounds what one run of krust
# holds. A krust defect (an `\equals` branch that keeps stepping to the depth bound) took two
# adapters to 43G and 48G and starved the shared machine (2026-11-28). The bound makes such a run
# fail alone: each adapter runs in a transient user systemd scope with MemoryMax=8G and
# MemorySwapMax=0, a cgroup bound on the memory the run holds, so the kernel kills it when it
# holds more and kink reports a failed run (no answer, so none is cached). It is no virtual-address
# bound (RLIMIT_AS): bun's JIT reserves address space it never touches, so such a bound measures
# reservations, not memory. 8G is far above what an answering run holds and far below the
# machine.
#
# It fails closed: where the scope cannot be created (no user manager, as in an agent sandbox),
# systemd-run exits nonzero and the adapter never runs, so no case runs unbounded; every case is
# then a failed run, and stderr names systemd-run's refusal.
#
# exec: systemd-run --scope execs the command itself in this process, so the adapter keeps this
# process, its stdin and stdout, and its exit status, and a kill of the command by kink reaches it.
# The arguments are the adapter's (krust-direct.mts, MODE and DEPTH). The row's identity names
# this file, since the bound is part of what the leg runs.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
exec systemd-run --user --scope --quiet --collect \
  -p MemoryMax=8G -p MemorySwapMax=0 \
  -- bun adapters/krust-direct.mts "$@"
