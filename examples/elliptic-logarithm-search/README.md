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

## What this example shows

The development's main theorem, `elliptic_logarithm_search`, is proved with one `prove`
command on one host with 8 GPUs: pico-lean plans the check as leaf proofs and one aggregator
proof (13 leaves for this development; the emulator counts every leaf first, and one over the
rows limit is cut in two), proves the leaves on the cards and aggregates them. The result is one
proof that `verify` accepts under the aggregator's program id.

What the proof says: the statement in `Review/formal/ProblemStatement.lean` (one Turing machine
and constants C, D that, for every prime field, every elliptic curve over it and every two
points, output the order and the discrete logarithm within 2^(C·√(b log b)) steps and
polynomial space) is accepted by the pinned kernel reimplementation, from the axioms `propext`,
`Classical.choice` and `Quot.sound` alone. The verifier builds and trusts only Mathlib and that
statement module; the other 879 modules take no part in the verification. This example takes no
position on whether the theorem holds: it certifies that the development type-checks.

The fork's [pull request](https://github.com/brevis-network/elliptic-logarithms-lean/pull/1)
changes nothing in the statement: it adds a lakefile (Mathlib pinned, `lean-toolchain`
v4.36.0), these example inputs, and rewrites five auxiliary proofs (`generalize` before
`omega`, statements unchanged) so that no single declaration exceeds what one proof can hold.

## What the verifier sees

The public environment is Mathlib and that one module. The other 879 modules, 13,951
private declarations in all, are the prover's: kernel-checked inside the guest, and neither
built nor checked on the verifier's side (its `lake` fetches the repository but builds only
what the Challenge imports).
`Challenge.lean` states the theorem with `sorry`; `MyProof.lean` proves it by the
development's `EllipticLogarithm.solution`.

## Size

Measured with the guests of this change, on one host with 8 GPUs (`prove --gpu --split-cycles
6000000000`; every leaf counted in the emulator, then proved): 13 leaves planned, 75.0 G guest
cycles in all, 47.3 G of it the leaves loading public declarations; each leaf then counted 2 to
3.3 times the cycles planned for it (6.0 G planned, 12.0 to 19.7 G counted), so the leaves over
the rows limit of one proof were cut in two by `prove` itself. The aggregator is about 32.9 M
cycles; the export, precheck and plan took about 11 min. docs/large-proofs.md has these figures
beside the earlier checkers'.

A proof of this example verifies under the aggregator's program id (`pico-lean vkey --program
agg`; the README's [table of ids](../../README.md#two-checkers) has it beside the split
checker's id its statement carries). The proof does not ship with this example.

## Running it

Install pico-lean as the main README's [Install](../../README.md#install) section says; for the
GPU, build it with `--features cuda` as its [GPU proving](../../README.md#gpu-proving) section
says. Then, from this directory, after `lake exe cache get` and `lake build`:

```sh
pico-lean prove EllipticLogarithmSearch/MyProof.lean --theorem elliptic_logarithm_search \
  --challenge EllipticLogarithmSearch/Challenge.lean --public-module Mathlib --out out
```

`prove` chooses a proof in several parts by itself, as the estimate is far over the limit of
one proof, and makes it: every leaf, then the aggregator over them; `out/public/` is the
result and `prove` prints its program id, the aggregator's. The README's
[Proofs too large for one run](../../README.md#proofs-too-large-for-one-run) has the options:
`--gpu` proves on a GPU, `--execute-only` plans and counts the leaves without proving,
`--split-cycles 3000000000` sizes the leaves, and `prove-leaf out` and `aggregate out` go on
with an interrupted run. The planner's cycle constants were calibrated on an earlier checker,
and on this proof each leaf counts 2 to 3.3 times the cycles planned for it: with
`--split-cycles 6000000000`, some of the 13 leaves went over the rows limit and were cut in two
by `prove` itself; with `3000000000` the leaves would come out at 6 to 10 G cycles, about half
the rows limit. Smaller still, and the fixed cost of a leaf, loading the public declarations (3
to 4 G cycles each here), takes a growing share.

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
