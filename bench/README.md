# bench

`run.sh` measures one `pico-lean` sample phase by phase on the machine that proves. Linux only (it reads
`/proc` and uses GNU `time -v`).

```
bench/run.sh --bin <pico-lean> --file Proof.lean --challenge Challenge.lean --theorem Name \
             [--project <lake project>] [--verifier-challenge HEX32] [--checker nanoda|both] \
             [--elf ELF] [--vkey ID] [--public-module M]... [--gpu <index>] [--skip-prove] \
             [--out DIR] [--interval 30]
```

Without `--verifier-challenge` the script draws a random 32-byte challenge, passes it to both `prove` and
`verify`, and saves it in `verifier-challenge.txt`. `--public-module` (repeatable) and `--checker` go to
both as well; `--elf` goes to `prove` only. `verify` pins `--vkey` when given, otherwise the id `prove` printed, which only
shows the run is self-consistent.

It runs `pico-lean prove --execute-only` (lake build/export, native precheck, guest execute), then the
full `prove` to COMPRESS, then `pico-lean verify`, each under `/usr/bin/time -v`. Phase times are cut at the
CLI's stderr markers, so each includes whatever the CLI does between two markers. Output goes to `--out`:
`summary.md` (table), `result.env` (machine-readable), `host.txt`, `load.tsv`, raw logs.

Recorded: native precheck, guest execute wall and peak RSS, COMPRESS prove wall (keygen + prove + export +
self-verify) and peak RSS, verify wall, proof/bundle/committed sizes, cycles and chunk counts when the CLI or
guest log prints them (otherwise `n/a`), CPU model, cores, RAM, load average at start and end. The execute
run's cycles and chunks come from `executed: N cycle(s) in M chunk(s)`; the COMPRESS chunk count from
`proved: N chunk proof(s)`.

There is no finer split of the COMPRESS phase (keygen, chunk proofs, compress). `pico-lean prove` refuses to
start when `RUST_LOG` or any other variable that makes Pico log or dump witness data is set, because those logs
could leak the private proof. So Pico logs nothing and `private/prove.log` is usually empty.

`sampler.py` runs alongside and, every `--interval` seconds, reads `/proc` (no `pgrep`) for the host load, the
cores busy outside the benchmark's own process tree ("foreign"), and, with `--gpu`, the memory and foreign
compute processes on that card. A run is tagged `CONTENDED` when the mean foreign load exceeds 5% of the cores;
quote the load beside every contended number.

`--gpu N` sets `CUDA_VISIBLE_DEVICES=N`, passes `--gpu` to `prove`, and refuses to start if the card has
>= 1 GiB used or any compute process. The binary must be built with the `cuda` feature. Do not run a GPU prove
and a large execute at the same time.

Peak RSS is the largest single process (`time -v` reports `ru_maxrss` of the biggest descendant), not the sum.
