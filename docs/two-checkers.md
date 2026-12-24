# Two checkers

`pico-lean` ships four guest programs. Two check a proof in one run, and `--checker` selects
one of them, on `prove`, `verify`, `statement` and `vkey`. The other two are the leaf and the
aggregator of a proof made in several parts ([Proofs too large for one run](large-proofs.md#proofs-too-large-for-one-run)),
which `vkey --program` names; the verifier of such a proof pins the aggregator's id. The table of
program ids and checker ids is in the README, under [Two checkers](../README.md#two-checkers).

A proof made in several parts commits the statement the single run commits for the same
theorem, with the split checker's `checker_id` in place of the default guest's: the leaf seals a
checked private theorem, and the single run does not, so the two are not the same check. They
differ by that
one rule, in both directions: a proof that needs an earlier private theorem's proof unfolded
passes in one run and is refused in every cut, and a check that fails only where such a proof
is unfolded passes in a cut and is refused in one run (see [Proofs too large for one run](large-proofs.md#proofs-too-large-for-one-run)).

The second guest first checks every private declaration, and every `Quot` record of the export,
with [con-ron](https://github.com/leanprover/con-ron), a Lean kernel checker written independently
of nanoda (its `con-ron-core` crate, a dependency pinned to commit `204009c`). Then it runs the
whole check of the default guest, unchanged: witness, policy, statement digest and nanoda. It
commits a statement only if both pass. So it accepts nothing the default guest refuses, and its
statement carries its own `checker_id`.

Prover and verifier choose the same checker, and the verifier pins that guest's id. A proof that
is for the other guest than the one `--vkey` names is refused with exit 3, for COMPRESS, Groth16
and PLONK, and the message names the guest the proof is for. If the proof is for the guest `--vkey`
names and `--checker` names the other one, the result is exit 1, and the message says that the
two arguments disagree.

**What it adds.** Every private declaration passes two independently written checkers, and
con-ron's verdict depends neither on the default guest's staging rule nor on nanoda.
`guest/statement/tests/upstream` holds twelve private inductive blocks that Lean's kernel
refuses. The default guest refuses all twelve; five of them it refuses by its staging rule alone,
because the vendored nanoda accepts them. con-ron refuses nine of the twelve for the block
itself, those five included, before the staging rule and nanoda run
(`guest/conron/tests/both.rs`). The exports of the other three carry no recursors for the block,
which con-ron requires, and it refuses them for that.

**What it costs.** About 2M cycles of fixed cost, 2M more when the export has `Quot` records, then
con-ron's check of each private declaration on top of nanoda's. That is 1.5 to 5 times the
default guest's cycles, the higher figures for proofs of a few million cycles (see
[Expected cost](../README.md#expected-cost)), and about 3 GiB more memory on a one-chunk CPU proof. The second
ELF has three times the code of the first.

**What it refuses.** Everything the default guest refuses, and every proof con-ron does not
accept. con-ron never unfolds the proof of a theorem, so a proof that checks only by reducing the
proof of a private theorem is refused; `decide` or `rfl` through recursion on a private
`Acc`-like proof is an example. Of the twenty proofs in `tests/fixtures/lean/Features`, all of
which Lean accepts, the default guest accepts all twenty and the second guest 18
(`tests/run_features.sh`): it refuses `unfold_private_theorem`, which is of that kind, and
`have_rfl_big`, on which con-ron overflows the guest's stack. No zkVM proof is made for a refused
Lean proof, and the dry run (`--execute-only`) shows the refusal before any proving.

**What con-ron's own theorem covers.** con-ron comes with a consistency theorem proved in Lean.
The theorem is about con-ron's own driver, which reads an NDJSON export, checks every record of
it and uses con-ron's embedded pin list. The second guest calls con-ron's check on the private
declarations and the `Quot` records only, with an empty pin list and its own reader of the binary
export, so the theorem does not cover the second guest. The second guest's guarantee is the
default guest's, with one more condition: con-ron at `204009c` accepted every private
declaration. [ARCHITECTURE.md](../ARCHITECTURE.md#the-second-guest) has the details.
