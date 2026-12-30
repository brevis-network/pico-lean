# Security and limitations

**Default COMPRESS mode.** Pico's STARK layers add no hiding: commitments are unsalted and
round polynomials unmasked. The COMPRESS proof does not contain the Lean proof and opens no raw
RISC-V cells, but there is no argument that nothing can be extracted from it. It reveals at least:

- **Scale.** Its public values carry the chunk count, final pc, memory high-water marks and a global
  row count: roughly how large and how hard to check the private proof is. Nothing pads this.
  For a proof made in several parts these values are the aggregator's, and the program id is
  the aggregator's too. Together they show that the proof was made in parts, and the memory
  mark gives the byte length of the aggregator's input. From it one can estimate how many
  private declarations the proof has and how often a leaf assumes one of another leaf, not how
  long they took to check.
- **Guess confirmation.** A deterministic commitment to the execution trace is public. Without a
  salt, anyone holding a candidate proof could re-run it and confirm it is the one used. Every
  `prove` mixes a fresh 32-byte salt into the guest input to prevent this (by design; not tested).
- **Proving time**, to whoever watches you prove.

**Groth16 and PLONK modes.** The intended hiding layer is the outer proof
([Groth16](wraps.md#optional-groth16-wrap) or [PLONK](wraps.md#optional-plonk-wrap)). Its public inputs are the
guest id and a digest of `committed.bin`: the chunk count and the other sizes COMPRESS reveals
are not among them, and the proof file has one size whatever was proved. Sharing the
intermediate STARK, witness or private logs defeats that separation. This PoC has no production
Groth16 setup and no independent privacy audit.

- *What hides.* For PLONK, gnark's blinding of every polynomial it commits to, with its
  statistical zero-knowledge option, and the operating system's random source: the distribution
  of `proof.plonk` depends on the public statement alone, up to a negligible statistical error.
  The argument is in
  [ARCHITECTURE.md](../ARCHITECTURE.md#why-the-plonk-proof-reveals-nothing-of-the-witness). It does
  not rest on BN254 or on the ceremony: someone who breaks either can forge a proof, but learns
  nothing from an old `proof.plonk`. It does rest on the `pico-gnark` that ran: the one built
  from the pinned Pico always passes the option, and pico-lean refuses a backend that does not
  report it, asking before it proves and again just before it runs gnark.
- *What does not hide.* That a proof exists, and how long it took. A verifier who knows when
  you were given the Challenge sees the delay until your answer, and the files' modification
  times: they bound your proving time and with it the size of your proof. If that matters,
  reset the times (`touch -t 200001010000 out/public out/public/*`) and answer after a fixed
  delay. The statement, the guest id and the `--public-module` list are public by design.
- *Soundness.* Both proofs are over BN254: about 100 bits, and not post-quantum. A Groth16
  proof is as sound as the setup behind its key. A PLONK proof is as sound as the Ignition
  ceremony (one honest participant among 176) and gnark's PLONK, and a verifier who accepts
  test keys (`--plonk-test-keys`) accepts proofs anyone can forge.

**What a verified proof means.** "Some Lean export, every private declaration of which is accepted
by **nanoda_lib at commit 7aa17cf** (plus the changes listed in `guest/vendor/PATCHES.md`), proves a theorem
whose statement equals your Challenge's, using only whitelisted axioms, over the public environment
whose root you computed." It does **not** mean the official Lean kernel accepted it. nanoda is an
independent implementation with open soundness issues upstream (e.g. [nanoda_lib#95](https://github.com/ammkrn/nanoda_lib/issues/95),
[nanoda_lib#100](https://github.com/ammkrn/nanoda_lib/issues/100) and
[nanoda_lib#101](https://github.com/ammkrn/nanoda_lib/issues/101); the guest rejects
the inductive shapes behind these three) and about eight accept-`False` bugs fixed in Oct–Nov 2026.
Any nanoda soundness bug is a bug of this tool, and its input is adversarial: a prover can
hand-write an export.

With `--checker both`, every private declaration is accepted by **con-ron at commit 204009c** as
well as by nanoda_lib. A wrong acceptance then needs both checkers to accept the same
declaration. It is still not the official Lean kernel's verdict; see
[Two checkers](two-checkers.md#two-checkers).

**Trusted code.** nanoda_lib@7aa17cf with the vendored patch; the guest program (`guest`)
and the `pico-lean-statement` crate (statement digest, Merkle tree, policy); with `--checker both`
also `guest/both` and con-ron-core@204009c with its driver and reader in `guest/conron`, which can
only add refusals; Pico's prover, verifier
and shipped whitelist; `pico-lean verify`; your own Lean v4.36.0 toolchain, its `leanexport`, and the
dependency revisions you build. Your project's `lakefile` and `lake-manifest.json` belong here too
(lake runs the lakefile on your machine, and the manifest picks the dependencies you trust), as does
the public-environment cache (`$PICO_LEAN_CACHE`, else `$XDG_CACHE_HOME/pico-lean` or
`~/.cache/pico-lean`, which must be writable by you alone; pico-lean refuses one owned by another
user or writable by everyone): never copy either from the prover.
`--refresh-env` rebuilds the cache entry.

**The public environment is trusted, not checked.** Its declarations are loaded without kernel
checking, and their axiom-cleanliness flags are computed from the same build output. A `.olean`
(including one downloaded with `lake exe cache get`) can contain declarations added without kernel
checking. Either trust the dependencies' builds, or replay them yourself with `leanchecker` or a
native nanoda run; `pico-lean` does not do this replay. It reads the compiled files Lake itself
uses for the pinned sources and no other file of the workspace, and refuses a dependency whose
repository carries compiled files or whose checkout has local changes; compiled files that reach
a build directory any other way (a download, a copied directory) are used as they are, unless
the package is named with `--from-source`, which compiles it from its sources. See
[The public-environment root](../VERIFYING.md#the-public-environment-root) for how to establish the
root.

**Other guest checks.** An export with any unsafe or partial declaration is rejected. Private
declarations cannot be axioms or `Quot`, and the kernel's special names (`Nat`, `Eq`, `Quot`, ...)
must come from the public environment.

Untrusted: everything the prover runs or sends besides the proof, including export metadata (the
Lean version/githash line is the prover's claim; the format the verifier expects comes from the
verifier's own export).

**Rejection means no proof.** When the guest rejects (type error, unknown axiom, wrong statement,
bad Merkle path) it panics and exits non-zero. Every proving mode fails. Only accept the selected
COMPRESS, Groth16 or PLONK proof. Pico's raw RISC-V proofs do not check the exit code.

**Other limits.**

- Lean v4.36.0 only (export format exactly 3.1.0); other toolchains are refused.
- Public theorems are used **without their proofs**: a public theorem is loaded as an axiom of
  its type. A private proof that depends on unfolding the proof of a public theorem (for example
  `decide`/`rfl` through well-founded recursion that must reduce an `Acc` proof) fails to check,
  although Lean's kernel accepts it. In a proof made in several parts (`--split`) a private
  theorem counts as an axiom of its type too, from the moment it is checked, so such a proof
  fails there even when the theorem is private; in one run it passes. If the theorem is one of
  yours, state it as a definition (`def`): a definition's value stays visible to the proofs
  after it. Lean's linter then suggests `theorem`; `set_option linter.defProp false` silences
  it. When this is why a split is refused, `prove` says so (`Why: ...`); a refusal in one run
  or in several parts names the declaration that failed in `out/private/refused-declaration.log`.
- Some honest proofs are rejected because of open nanoda bugs that make it panic on valid input:
  [nanoda_lib#102](https://github.com/ammkrn/nanoda_lib/issues/102) (projection `t.1` out of a
  single-constructor inductive family with indices),
  [nanoda_lib#87](https://github.com/ammkrn/nanoda_lib/issues/87) and
  [nanoda_lib#88](https://github.com/ammkrn/nanoda_lib/issues/88). Such a proof gets no COMPRESS proof; it is never wrongly accepted.
- With `--checker both`, a proof must also pass con-ron, which never unfolds the proof of a
  theorem, private ones included, and declines what it does not support. See
  [Two checkers](two-checkers.md#two-checkers).
- A private inductive type is rejected if its type or constructor types contain a `let` value
  or a β-redex argument that mentions the type's own block, or if a type of the block occurs
  inside an index of a type of the block. Lean's kernel accepts some such types (in the index
  case, when reduction removes the occurrence); we found none among 3,407 inductive types of
  Lean's core, Mathlib and EthLib in the import closure of
  `EthLib.Cryptography.Proofs.Secp256k1.Curve`. It is also rejected,
  as Lean's own kernel rejects it, if a constructor's type is not written out as its parameters
  and fields followed by the type itself (a definition, or a `let` in head position, standing
  for part of it), or if a type of the block occurs in a constructor's type without the block's
  parameters.
- Prover and verifier must use the same toolchain, dependency revisions and `--public-module` list;
  otherwise the public-environment roots differ and verification fails with exit 5. The same can
  happen where one side downloads a library's build and the other compiles the library from its
  sources ([The public-environment root](../VERIFYING.md#the-public-environment-root)).
- Prover and verifier must build `pico-lean` from the same commit: a proof made with another guest
  or another Pico revision is rejected with exit 3 or 4; for a verifier who pinned the program
  id of the prover's version it can fail with exit 5 on `checker_id`.
- Both sides must spell `--theorem` the same way: `foo.bar` and `«foo».bar` name the same theorem,
  but verification fails with exit 5.
- Definitions the challenge declares itself (not imported) are bound by the statement digest and
  must elaborate identically on both sides. Put anything non-trivial in a module both sides import
  (as `sum-list-reverse` does with `Defs.lean`): a definition written in two files can get different
  names on the two sides (a `private` helper does), and an honest proof is then refused.
- A proof is not bound to a verifier, a prover or a time: whoever holds `public/` can show it to
  anyone.
- The guest has about 1.9 GiB of memory, and one proof has a bound on its global rows: a
  proof over either is proved in several parts (see [Proofs too large for one run](large-proofs.md#proofs-too-large-for-one-run)). A single
  declaration over either cannot be proved at all.
- The guest has an 8 MiB stack: a proof whose terms nest very deeply overflows it and is refused,
  with either checker.
- Heavy computation must go through public lemmas. A direct kernel evaluation of a curve
  multiplication needs over 5 GiB under the guest's allocator, and a leaf has the same
  1.9 GiB as a single run. The precheck measures this: when the check of one declaration by
  itself moves the guest's allocator through more than the whole heap, `prove` stops at once,
  in every mode, says so with the two figures, and names the declaration in
  `out/private/refused-declaration.log` (or, while `prove` checks the proof in several parts, in
  `out/private/split/failure.log`). No cut helps there: the proof has to change
  ([When `prove` stops](../PROVING.md#6-when-prove-stops)). A
  declaration that stays under the heap by itself and still does not fit a leaf of its own,
  because of what the leaf loads beside it, is found later, by that leaf's check, which ends
  the run with the same file.
- Pin the exact Pico revision. COMPRESS verification checks the whitelist shipped with the
  verifier. Groth16 and PLONK verification use the whitelist bound into the circuit behind the
  trusted `--groth16-vk` or `--plonk-vk`. The verifier must independently select the key for the
  intended circuit.
