# `ecdlp-sqrt12-search`

A usage example of pico-lean's privacy axis: the prover holds a large Lean development and
proves one agreed public statement; the verifier builds and trusts only the public modules, and
the rest of the development takes no part in verification.

The development is the `lean/ec-dlog-sqrt12` tree of
[brevis-network/math](https://github.com/brevis-network/math) at commit `30646b1` (a fork of
`kzoacn/math` that ports the development to Lean v4.36.0, adds a lakefile, and rewrites eight
proofs equivalently so the guest can check them, one of them as 26 lemmas; its
[pull request](https://github.com/brevis-network/math/pull/1) says what and why). The import
closure of its main theorem has 547 modules. The theorem proved here, `ecdlp_sqrt12_search`,
states `ECSolve.Specification.SearchAt (Real.sqrt 12)` from the module `ECSolve.Specification`.
This example takes no position on whether that theorem holds; it shows what pico-lean does with
a development of this size.

## What the verifier sees

The public environment is Mathlib and `ECSolve.Specification`
(`--public-module Mathlib --public-module ECSolve.Specification`), about 743,000 leaves in all
(`env-roots/roots.json` records its root). That module imports 49
modules of the development, so the verifier builds 50 of its 547 modules and takes their
theorems as true. The statement itself uses declarations of only 4 of the 50
(`ECSolve.Specification`, `PrimaryInput`, `PrimaryVector`, `PrimaryDense`, about 1,000 lines:
the field presentation, the curve input and the encodings); the other 46 enter only through the
import chain of the statement's module, two imports in `ECSolve.PrimaryInput`, and trimming
them is a later change. The remaining 497 modules, with the 19,847 private declarations the
proof uses, are kernel-checked inside the guest and take no part in verification: `lake` fetches
the whole repository for the verifier too, since the lakefile requires it, but `verify` builds
only `Challenge.lean` and the modules it imports, and trusts only those. `Challenge.lean` states
the theorem with `sorry`; `MyProof.lean` proves it by the development's
`Sqrt12.Theorem12.theorem_1_2_search`.

## Size

Measured at `30646b1` with the guests of this tree, with `prove --execute-only` and no
`--split-cycles`, so the rows limit sized the leaves: the plan had 85 leaves, about 537 G guest
cycles and 67,135 chunks of 2^23 rows predicted from the native check. Counted in the emulator,
the leaves ran 904.9 G cycles in all, 1.7 times the prediction, and 14 of the leaves counted
were over the rows limit of one proof (103% to 234%) and cut in two by `prove` itself, three of
them halves and one a quarter of an earlier cut, so 99 leaves were proved: 108,031 chunks; the
largest leaf 15.9 G cycles in 1,896 chunks, 99.98% of the rows limit, the smallest 232 chunks.
Against the prediction the leaves ran from 47% fewer cycles to 9 times as many. The aggregator
is about 71 M cycles. Of the 19,847 private declarations, four are predicted over a budget by
themselves and got a leaf each; counted, they fit at 30% to 56% of the rows limit.

The stages: export, precheck and plan, about 15 min, and the leaves' counts in the emulator,
8 at a time on a 124-core host that other work kept busy for the first three hours, 8 h 28 min
in four rounds, the re-cut leaves 2 h 25 min of it: 8 h 44 min in all for `prove
--execute-only`. The 99 leaf proofs on 4 GPUs of 32 GB, one worker to a card, in 13 batches
over seven holds of the machine, each under an hour: 5 h 41 min of holds in all, 5 h 26 min of
it `prove-leaf` wall clock, 0.65 to 0.70 s a chunk on a card and about 1.5 min of setup a
batch. The aggregator's proof 12 min 27 s on one card, with `--concurrency 1`
([Running it](#running-it)). `prove-leaf` peaked at 61.4 GiB of host memory, the aggregator at
107.5 GiB. `out/public/proof.bin` is 254,668 B (249 KiB). `verify` took 6 min 35 s and
15.0 GiB, its first export of the public environment included, and accepted the proof under
the aggregator's program id.

An earlier measurement at `d50aa7a` of `kzoacn/math`, the development before the port, with the
cycle estimate before it was fitted to this checker and `--split-cycles 6000000000`, planned 163
leaves and predicted 117,419 chunks; the largest declaration then, `chart_t_coeff_one_eq`, alone
exceeded the rows limit in the emulator, and at `30646b1` it is 26 lemmas.

## Running it

The proof does not ship with this example. From this directory, after `lake exe cache get` and
`lake build` (on Linux `ulimit -n 65536` first, and `vm.max_map_count` well above 65530, which
importing Mathlib needs; at `30646b1` the development built from source in 8 to 13 min on a
124-core host, about 40 min on a 32-thread machine at `d50aa7a`):

```sh
pico-lean prove EcdlpSqrt12Search/MyProof.lean --theorem ecdlp_sqrt12_search \
  --challenge EcdlpSqrt12Search/Challenge.lean \
  --public-module Mathlib --public-module ECSolve.Specification --out out
```

`prove` finds that the proof does not fit one run and makes it in several parts by itself,
leaves and one aggregator, as
[Proofs too large for one run](../../docs/large-proofs.md#proofs-too-large-for-one-run) says.
Without `--split-cycles` the rows limit sizes the leaves, as in the measurement above; `--gpu`
proves on a build with `cuda`, and `--execute-only` plans and counts the leaves without
proving. The measurement above was made in stages, as a machine shared under a time limit
allows. `prove --execute-only` on a CPU host planned and counted the leaves (a count holds on
any card of the 32 GB tier). On the GPU host, with four cards visible
(`CUDA_VISIBLE_DEVICES=0,1,2,3`), one `prove-leaf out --gpu --leaf N ...` a batch proved the
leaves named and kept their proofs, `prove-leaf` itself spreading them over the cards: one
worker to a card then, while with this tree up to four visible cards prove one leaf together.
`prove-leaf out --gpu` proves every leaf that has none yet. `pico-lean aggregate out --gpu
--concurrency 1` then made the proof from them; on a 32 GB card the aggregator's proof needs
`--concurrency 1` with this tree's defaults.
`prove` prints the aggregator's program id, which the verifier pins; `out/public` is then one
proof, verified in one step.

## Verifying it

With the proof's `public/` directory, the same Challenge and the same public modules, from this
directory:

```sh
pico-lean verify out/public --challenge EcdlpSqrt12Search/Challenge.lean \
  --theorem ecdlp_sqrt12_search --public-module Mathlib --public-module ECSolve.Specification \
  --vkey "$VKEY" --vkey "$VKEY_AGG"
```

`VKEY` is the default guest's id (`pico-lean vkey`, the first id of the README's Install
section) and `VKEY_AGG` the aggregator's (`pico-lean vkey --program agg`, the third); with both
ids given, the verifier need not know whether the proof was made in
one run or in several parts. [VERIFYING.md](../../VERIFYING.md) says what `VERIFIED` means,
where each trusted value comes from, and what each failure means.
