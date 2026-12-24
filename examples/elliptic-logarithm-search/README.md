# `elliptic-logarithm-search`

A usage example of pico-lean's privacy axis: the prover proves one agreed public statement by a
large Lean development. The verifier builds and trusts only the module the statement comes from
(and Mathlib); the other modules take no part in the verification, and the verifier does not
check them. Whether their source is public is a separate matter: here it is, since the lakefile's
`require` fetches the whole repository, but pico-lean does not need it to be.

The development is [brevis-network/elliptic-logarithms-lean](https://github.com/brevis-network/elliptic-logarithms-lean)
at commit `4f2c31a` (a fork of `LucBefpon/elliptic-logarithms-lean` that adds a lakefile and
rewrites five proofs equivalently so the guest can check them; its pull request says what and
why). It has 880 modules. The theorem proved here, `elliptic_logarithm_search`, states
`EllipticLogarithm.statement` from the module `Review.formal.ProblemStatement`, which imports
only Mathlib. This example takes no position on whether that theorem holds; it shows what
pico-lean does with a development of this size.

## What the verifier sees

The public environment is Mathlib and that one module. The other 879 modules, 13,951
private declarations in all, are the prover's: kernel-checked inside the guest, and neither
built nor checked on the verifier's side (its `lake` fetches the repository but builds only
what the Challenge imports).
`Challenge.lean` states the theorem with `sorry`; `MyProof.lean` proves it by the
development's `EllipticLogarithm.solution`.

## Size

Measured with the pico-lean of commit `8b5306f`, before this change's CLI and checker, with
`prove --split auto --execute-only` (every leaf counted in the emulator, no proof made): 31
leaves, about 222.7 G guest cycles in all, the largest leaf 9.7 G cycles / 1,184 chunks of 2^23
rows. With `--split-cycles 6000000000` the leaves stay at or under about 750 chunks, the size
proved on a GPU so far. The README's [Proofs too large for one run](../../README.md#proofs-too-large-for-one-run)
has these figures beside the earlier checker's. The checker has changed since (nanoda types
`let` as Lean's kernel does, which changes the work of a check), so these figures will move;
they are measured again when a proof is made.

## Running it

No proof ships with this example. From this directory, after `lake exe cache get` and
`lake build`:

```sh
pico-lean prove EllipticLogarithmSearch/MyProof.lean --theorem elliptic_logarithm_search \
  --challenge EllipticLogarithmSearch/Challenge.lean --public-module Mathlib --out out
```

`prove` chooses a proof in several parts by itself, as the estimate is far over the limit of
one proof, and makes it: every leaf, then the aggregator over them; `out/public/` is the
result and `prove` prints its program id, the aggregator's. The README's
[Proofs too large for one run](../../README.md#proofs-too-large-for-one-run) has the options:
`--gpu` proves on a GPU, `--execute-only` plans and counts the leaves without proving,
`--split-cycles 6000000000` keeps every leaf at about 750 chunks, and `prove-leaf out` and
`aggregate out` go on with an interrupted run.

## Verifying it

A proof made in several parts arrives as `out/public/`, the same files as a proof in one piece,
and is verified the same way, under the aggregator's program id:

```sh
pico-lean verify out/public --theorem elliptic_logarithm_search \
  --challenge EllipticLogarithmSearch/Challenge.lean --public-module Mathlib \
  --vkey "$(pico-lean vkey --program agg)"
```

`--vkey` may be given more than once; `verify` then says which of those programs the proof is
for. The statement the proof must commit is what `pico-lean statement
EllipticLogarithmSearch/Challenge.lean --theorem elliptic_logarithm_search --public-module Mathlib
--split` prints. [VERIFYING.md](../../VERIFYING.md#a-proof-made-in-several-parts) has the
verifier's side: what to agree on with the prover and where each trusted value comes from.
