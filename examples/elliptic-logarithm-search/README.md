# `elliptic-logarithm-search`

A usage example of pico-lean's privacy axis: the prover proves one agreed public statement by a
large Lean development. The verifier builds and trusts only the module the statement comes from
(and Mathlib); the other modules take no part in the verification, and the verifier does not
check them. Whether their source is public is a separate matter: here it is, since the lakefile's
`require` fetches the whole repository, but pico-lean does not need it to be.

The development is [brevis-network/elliptic-logarithms-lean](https://github.com/brevis-network/elliptic-logarithms-lean)
at commit `4f2c31a`, a fork of `LucBefpon/elliptic-logarithms-lean` whose
[pull request](https://github.com/brevis-network/elliptic-logarithms-lean/pull/1) changes nothing
in the statement: it adds a lakefile (Mathlib pinned, `lean-toolchain` v4.36.0), these example
inputs, and rewrites five auxiliary proofs (`generalize` before `omega`, statements unchanged) so
that no single declaration exceeds what one proof can hold. It has 880 modules. The theorem
proved here, `elliptic_logarithm_search`, states `EllipticLogarithm.statement` from the module
`Review.formal.ProblemStatement`, which imports only Mathlib.

## What this example shows

The development's main theorem is proved with one `prove` command on one host with 8 GPUs:
pico-lean plans the check as leaf proofs and one aggregator proof, counts every leaf in the
emulator first, cuts in two a leaf over the row limit of one proof, proves the leaves on the
cards and aggregates them. The result is one proof that `verify` accepts under the aggregator's
program id. The figures are under [Size](#size).

What the proof says: the statement in `Review/formal/ProblemStatement.lean` (one Turing machine
and constants C, D that, for every finite field, every elliptic curve over it and every two
points, output the order and the discrete logarithm within 2^(C·√(b log b)) steps and
polynomial space) is accepted by the pinned kernel reimplementation, from the axioms `propext`,
`Classical.choice` and `Quot.sound` alone. This example takes no position on whether the theorem
holds: it certifies that the development type-checks.

## What the verifier sees

The public environment is Mathlib and that one module, about 739,000 leaves in all
(`env-roots/roots.json` records its root). The other 879 modules, 13,951
private declarations in all, are the prover's: kernel-checked inside the guest, and neither
built nor checked on the verifier's side (its `lake` fetches the repository but builds only
what the Challenge imports).
`Challenge.lean` states the theorem with `sorry`; `MyProof.lean` proves it by the
development's `EllipticLogarithm.solution`.

## Size

Measured with the guests of this change, on one host with 8 GPUs of 32 GB (`prove --gpu
--split-cycles 6000000000`; every leaf counted in the emulator, then proved): 13 leaves planned,
75.0 G guest cycles in all, 47.3 G of it the leaves loading public declarations. That plan was
made before the constants of the estimate were fitted to this checker: each leaf then counted 2
to 3.3 times the cycles planned for it (12.0 to 25.6 G), and the 7 of the 13 over the rows limit
of one proof were cut in two by `prove` itself. So 20 leaves were proved: 208.5 G cycles in all,
24,938 chunks of 2^23; the largest leaf 14.6 G cycles in 1,749 chunks, 94% of the rows limit, the
smallest 4.4 G in 525. The aggregator is about 32.9 M cycles.

The stages: export, precheck and plan, about 11 min; the leaves' counts in the emulator, those of
the re-cut leaves included, 2 h 20 min, 8 leaves at a time; the 20 leaf proofs 70 min, each leaf
on all 8 cards, 1.5 to 5 min a leaf; the aggregator's proof 3 min 55 s, with `--concurrency 1`.
At the default concurrency the aggregator ran out of GPU memory on a 32 GB card, and `pico-lean
aggregate out --gpu --concurrency 1` made the proof from the leaf proofs `prove` had kept
([Running it](#running-it)). About 3 h 44 min end to end; `prove` peaked at 75 GiB of host
memory, the aggregator at 42 GiB. `out/public/proof.bin` is 248 KB. `verify` took 16 s and
2.9 GiB, and accepted the proof under the aggregator's program id.
[docs/large-proofs.md](../../docs/large-proofs.md#proofs-too-large-for-one-run) has these figures
beside the earlier checkers'.

A proof of this example verifies under the aggregator's program id (`pico-lean vkey --program
agg`; the README's [table of ids](../../README.md#two-checkers) has it beside the split
checker's id its statement carries). The proof does not ship with this example.

## Running it

Install pico-lean as the main README's [Install](../../README.md#install) section says; for the
GPU, build it with `--features cuda` as [GPU proving](../../docs/gpu-and-memory.md#gpu-proving)
says. Then, from this directory, after `lake exe cache get` and `lake build` (on Linux, the
open-file limit and `vm.max_map_count` of [PROVING.md](../../PROVING.md#1-set-up-the-project)
first):

```sh
pico-lean prove EllipticLogarithmSearch/MyProof.lean --theorem elliptic_logarithm_search \
  --challenge EllipticLogarithmSearch/Challenge.lean --public-module Mathlib --out out
```

`prove` chooses a proof in several parts by itself, as the estimate is far over the limit of
one proof, and makes it: every leaf, then the aggregator over them; `out/public/` is the
result and `prove` prints its program id, the aggregator's.
[Proofs too large for one run](../../docs/large-proofs.md#proofs-too-large-for-one-run) has the
options: `--gpu` proves on a GPU, `--execute-only` plans and counts the leaves without proving,
`--split-cycles N` caps the predicted cycles of a leaf, and `prove-leaf out` and `aggregate out`
go on with an interrupted run. Without a cap the rows limit sizes the leaves. With a small one,
the fixed cost of a leaf, loading the public declarations, takes a growing share.

On a 32 GB card the aggregator's proof needs `--concurrency 1`: at the default, `prove` ran out
of GPU memory there once the leaves were proved, and `pico-lean aggregate out --gpu
--concurrency 1` made the proof from the leaf proofs it had kept. On `prove` itself
`--concurrency 1` applies to the leaf proofs as well, and slows them.

## Verifying it

A proof made in several parts arrives as `out/public/`, the same files as a proof in one piece,
and is verified the same way, under the aggregator's program id. The verifier's side needs
`lake exe cache get` first and no `lake build`: `verify` builds the Challenge's module and what
it imports, nothing of the proof's:

```sh
pico-lean verify out/public --theorem elliptic_logarithm_search \
  --challenge EllipticLogarithmSearch/Challenge.lean --public-module Mathlib \
  --vkey "$(pico-lean vkey --program agg)"
```

`--vkey` may be given more than once; `verify` then says which of those programs the proof is
for. The statement the proof must commit is what `pico-lean statement
EllipticLogarithmSearch/Challenge.lean --theorem elliptic_logarithm_search --public-module Mathlib
--split` prints. [VERIFYING.md](../../VERIFYING.md) has the verifier's side:
[what to agree on with the prover](../../VERIFYING.md#verify-a-proof-someone-sends-you),
[where each trusted value comes from](../../VERIFYING.md#where-each-trusted-value-comes-from)
and [a proof made in several parts](../../VERIFYING.md#a-proof-made-in-several-parts).
