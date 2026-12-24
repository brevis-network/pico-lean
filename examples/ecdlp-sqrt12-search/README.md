# `ecdlp-sqrt12-search`

A usage example of pico-lean's privacy axis: the prover holds a large Lean development and
proves one agreed public statement; the verifier builds and trusts only the public modules, and
the rest of the development takes no part in verification.

The development is the `lean/ec-dlog-sqrt12` tree of [brevis-network/math](https://github.com/brevis-network/math)
at commit `30646b1` (a fork of `kzoacn/math` that ports the development to Lean v4.36.0, adds
a lakefile, and rewrites eight proofs equivalently so the guest can check them, one of them as
26 lemmas; its [pull request](https://github.com/brevis-network/math/pull/1) says what and why). The import closure of its main theorem has 547
modules.
The theorem proved here, `ecdlp_sqrt12_search`, states `ECSolve.Specification.SearchAt (Real.sqrt 12)`
from the module `ECSolve.Specification`. This example takes no position on whether that theorem
holds; it shows what pico-lean does with a development of this size.

## What the verifier sees

The public environment is Mathlib and `ECSolve.Specification`
(`--public-module Mathlib --public-module ECSolve.Specification`), about 743,000 leaves in all
(`env-roots/roots.json` records its root). That module imports 49
modules of the development, so the verifier builds 50 of its 547 modules and takes their
theorems as true. The statement itself uses declarations of only 4 of the 50
(`ECSolve.Specification`, `PrimaryInput`, `PrimaryVector`, `PrimaryDense`, about 1,000 lines:
the field presentation, the curve input and the encodings); the other 46 enter only through the
import chain of the statement's module, two imports in `ECSolve.PrimaryInput`, and trimming
them is a later change. The remaining 497 modules, with the 19,821 private declarations the
proof used at `d50aa7a` (the split of one of them into 26 lemmas adds a few), are kernel-checked inside the guest and take no part in verification: `lake` fetches
the whole repository for the verifier too, since the lakefile requires it, but `verify` builds
only `Challenge.lean` and the modules it imports, and trusts only those. `Challenge.lean` states
the theorem with `sorry`; `MyProof.lean` proves it by the development's
`Sqrt12.Theorem12.theorem_1_2_search`.

## Size

Measured at the development's commit `d50aa7a`, before `chart_t_coeff_one_eq` was split, on a
development build of the checker and with the cycle estimate before it was fitted to this
checker, with `prove --split auto --split-cycles 6000000000 --execute-only`: the plan has 163 leaves, about
939 G guest cycles in all, and predicts 117,419 chunks of 2^23 rows, the largest leaf 924 chunks
/ 7.4 G cycles. 58 of the leaves hold one declaration that alone exceeds the 6 G cycle budget.
The per-leaf figures are predictions from the native check; the largest predicted leaf,
`chart_t_coeff_one_eq` alone, run in the emulator came out at 2,700 chunks and above the
global-row limit of one proof. At `30646b1` that declaration is 26 private lemmas (its largest
unit in the export 227.7 MB before, 30.7 MB after), so no declaration is known to be over the
limit alone; the plan is measured again at that commit when a proof is made.

## Running it

No proof ships with this example yet. From this directory, after `lake exe cache get` and
`lake build` (on Linux `ulimit -n 65536` first; at `30646b1` the development built from source in
8 to 13 min on a 124-core host, about 40 min on a 32-thread machine at `d50aa7a`):

```sh
pico-lean prove EcdlpSqrt12Search/MyProof.lean --theorem ecdlp_sqrt12_search \
  --challenge EcdlpSqrt12Search/Challenge.lean \
  --public-module Mathlib --public-module ECSolve.Specification --out out
```

`prove` finds that the proof does not fit one run and makes it in several parts by itself,
leaves and one aggregator, as
[Proofs too large for one run](../../docs/large-proofs.md#proofs-too-large-for-one-run) says.
Without `--split-cycles` the rows limit sizes the leaves (the measurement above used a cap of
6 G predicted cycles, under the earlier estimate); `--gpu` proves on a build with `cuda`, and
`--execute-only` plans and counts the leaves without proving.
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

`VKEY_AGG` is the aggregator's id (`pico-lean vkey --program agg`, the third id of the README's
Install section); with both ids given, the verifier need not know whether the proof was made in
one run or in several parts. [VERIFYING.md](../../VERIFYING.md) says what `VERIFIED` means,
where each trusted value comes from, and what each failure means.
