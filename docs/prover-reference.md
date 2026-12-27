# Prover

[PROVING.md](../PROVING.md) takes a theorem of your own through these steps one at a time; this
file is the reference.

Your proof lives in a lake project pinned to v4.36.0, next to the agreed challenge:

```
MyProject/
  lean-toolchain        # leanprover/lean4:v4.36.0
  lakefile.toml         # Challenge and MyProof are modules of a lean_lib
  Challenge.lean        # theorem Foo.my_add_comm (a b : Nat) : a + b = b + a := by sorry
  MyProof.lean          # the same theorem, proved; private helpers allowed
```

```sh
cd MyProject
pico-lean prove MyProof.lean --theorem Foo.my_add_comm --challenge Challenge.lean --out out
```

The lake project is the nearest ancestor of the file with a lakefile; `--project` names another
(`verify`, `statement` and `env-root` take it too).

Building the Challenge runs its code on your machine: Lean executes `#eval`, `initialize`, custom
`elab`/macros and the lakefile, which can read `MyProof.lean` or `out/private/`. Read a challenge
you did not write (and the local modules it imports) as code before building it. Never pass a
`--public-module` that is one of your private modules: its declarations would be hashed, unsalted,
into the public-environment root. Prove only with the embedded guest or an `--elf` whose
`pico-lean vkey` you checked. With `--checker both` every step below is the same, with the
second guest and its check in the precheck (see [Two checkers](two-checkers.md#two-checkers)).

Steps, in order:

1. Refuse to start if any Pico debug variable that dumps witness data is set
   (`MLE_REC_EMULATE_DUMP`, `DEBUG_MEMORY_EVENTS`, `DEBUG_LOCAL_MEMORY`, `LOG_SYSCALLS`,
   `MLE_RECORD_DIGEST`, `MLE_LEDGER`, `MLE_HEIGHTS`, `MLE_SPANS`, `BYTE_TRACE_DEBUG`, `RUST_LOG`,
   any name containing `DUMP`, …).
2. `lake build` the proof's module and the Challenge's module, then `leanexport` the theorem's
   closure from each. Each export reads the compiled modules Lake names for the file and its
   imports, and the toolchain's own library, and no other file. With `--from-source <package>`
   the package's build directory is removed first and Lake compiles what is needed of it from
   its sources. A git dependency whose repository carries compiled files, or whose checkout has
   local changes, is refused
   ([What the statement is computed from](../VERIFYING.md#what-the-statement-is-computed-from)).
3. Export the public environment (first run only; cached under `$PICO_LEAN_CACHE`, else
   `$XDG_CACHE_HOME/pico-lean`, else `~/.cache/pico-lean`; keyed by the `pico-lean` binary itself,
   toolchain, module list and the content of every compiled module the export reads, so a
   rebuilt `pico-lean` exports afresh, and so does a run after any of those files changed).
   `--refresh-env` exports again whatever is stored.
4. Split the closure for the guest and run the native precheck. It replays the check's memory
   requests through a model of the guest's allocator; if the guest would run out of heap, it
   stops before the guest runs, and the proof is checked in several parts instead (see
   [Proofs too large for one run](large-proofs.md#proofs-too-large-for-one-run); with `--split never` or
   `--checker both` nothing is proved, and `--ignore-heap-estimate` runs the guest anyway).
   One case is refused at once in every mode: a single declaration whose own check needs
   more than the whole heap, which no cut can help (see
   [Security and limitations](security-and-limitations.md#security-and-limitations); what to
   change is under [When `prove` stops](../PROVING.md#6-when-prove-stops)).
   Otherwise it prints the estimated guest heap, cycles and chunks, and a rough proving time.
   The heap limit gates one run, and so do the run's global rows. Whether one run holds them is
   settled before anything is proved: on the estimate where it decides, and where it does not,
   by running the guest once in the emulator, which counts them exactly (the three cases are
   in [Proofs too large for one run](large-proofs.md#proofs-too-large-for-one-run)). The
   cycle estimate is a guide and decides nothing by itself. It is made from what the native
   check asks of the allocator and its host-recorded kernel evaluation steps. In the current
   default-guest calibration, the runs took roughly 55% fewer to 35% more cycles than the
   estimate. Earlier runs took fewer where the kernel computes with
   numerals of a thousand bytes and more. `--execute-only`
   prints no proving time, and `--skip-precheck` no estimate. The precheck is stopped after 30
   minutes (`--precheck-timeout <SECONDS>` changes the limit); `prove` then fails and nothing is
   proved.
5. Draw a fresh 32-byte salt from the OS RNG and prove in Pico whitelist mode. By default,
   stop at COMPRESS and check the result with `verify_compress`. With `--groth16` or `--plonk`,
   continue through wrap and check the final gnark proof. Every mode checks the committed
   statement against the challenge before writing public files.

`--execute-only` stops after running the guest once, without proving; for a proof in several
parts, after every leaf's guest has run in the emulator. It writes
`out/public/committed.bin` and `statement.json`, and no `proof.bin`, so its `out/public/` cannot
be verified. With `--skip-precheck` it writes them even when the statement does not match the
challenge's (it prints `matches the challenge's: false`); otherwise a mismatch ends the run at
the precheck. Where the run was counted in the emulator, that run is the dry run: the
guest is not run a second time, and the line `global rows of this run: ...` gives the exact
count. A dry run that did not count says so, and why.

**Default output**

```
out/public/    proof.bin  bundle.bin  committed.bin  statement.json   <- send this directory
out/private/   exports, guest input, lake/precheck/prove logs          <- never send
```

`statement.json` is informational; `verify` ignores it.

**`pico-lean` does not delete a finished proof that it finds in `public/`: it moves it.**
`prove` starts on an empty `public/`, and it takes the directory over only after the checks of
step 1, which it makes before it builds anything of the project. In this order:

1. It checks its options, the project and its toolchain, and the files it was given: that the
   proof file and the Challenge are files of the project, that a file given as `--elf` is a
   program Pico loads, and that one given as `--export` begins as a Lean export does. It
   checks the guest, the cache directory, and for a wrap the key directory, the SRS, that a
   gnark backend is found, and with `PICO_GNARK_IMAGE` that no directory Docker is to mount
   has a colon in its path. A Groth16 wrap does not run its backend here: a backend that is
   found but does not run, an image that is not there or a Docker daemon that does not run
   is met at the gnark step, after the proof is made, and the proof is kept (below). It also
   requires that `public/` holds nothing but files an earlier run of this tool left there,
   and does not lead into `private/`. With `--from-source` it refuses an `--out` that lies
   in the project's `.lake`, as it is written or as it resolves: such a run has Lake remove
   the build directory of each package it names, with all that is in it, and an output
   directory there could go with it, with the proofs it keeps. A run that is refused here has
   changed nothing in `public/`, and no stored split. If `public/` holds a finished proof
   then, the last line of the refusal says that it is an earlier run's, and not this
   command's (`earlier proof: ... was not changed ...`). A command line that does not get as
   far as these checks, because the argument parser does not take it or the options of a
   wrap do not go together, changes nothing either and has no such line.
2. It takes `public/` over. A finished proof that `public/` holds is moved, with its files, to
   a directory of its own under `private/earlier/`, named for its kind and the time it is
   moved (UTC): `out/private/earlier/compress-20261226T101530Z` for a default proof,
   `groth16-...` or `plonk-...` for a wrap, with `-2`, `-3` after it where the name is taken.
   One line says so and names the directory (`earlier proof: ...`). A finished proof is one
   that `verify` can read: `proof.bin`, `bundle.bin` and `committed.bin` for a default proof,
   `proof.data` or `proof.plonk` and `committed.bin` for a wrap, none of them empty.
   `statement.json` goes with it if it is there. Other files of this tool, as a dry run leaves
   them or a copy that broke off, are removed.
3. It removes the split an earlier run stored in `--out`.
4. It builds the proof file and the Challenge with Lake, and holds the workspace to its
   manifest. What is refused about the workspace is refused here, after `public/` was taken
   over. Two of these refusals come before anything is built: a package named with
   `--from-source` that is none of the workspace's, and a `:` in the path of the project.
   The others come with or after a build, and need what it fetches and makes: a `:` in
   another path Lake joins into its list of library directories, a dependency with local
   changes or with compiled files in its repository, a package the manifest does not
   account for, a name of Lean's own library in a library directory, a module that no
   package declares, and a prebuilt archive in a run with `--from-source`. None of them is
   among the checks of step 1; the one check of step 1 that concerns `--from-source` is that
   of the output directory. A finished proof that `public/` held is under `private/earlier/`
   after a refusal of this step, and the last line of the error names it (`earlier proof:
   ...`). `aggregate` builds nothing of the Lean project and meets none of them.

A dry run (`--execute-only`) and a wrap do the same. `aggregate` takes `public/` over in the
same way, and keeps the stored split, which it works on. `pico-lean` never replaces or removes
a proof under `private/earlier/`: every proof that is moved there stays until you remove it
(what it removes there is its own unfinished copy, `new-` and sixteen hex digits, that a
killed run left). So the default proof, a Groth16 wrap and a PLONK wrap of one
statement can all be had from one `--out`, and so can two proofs made one after the other.
The directory grows by one small directory for every proof that is moved, about 260 KB for a
default proof, and is yours to clear. Each of them holds the public files of its proof, as
`public/` held them, and nothing private: copy it to hand it over, and `verify` takes it where
it is, as it takes `public/` (`pico-lean verify out/private/earlier/compress-20261226T101530Z
...`). A default proof gives no zero-knowledge guarantee there either: hand it over only where
you would hand over a default proof.
Nothing is put back: if the run that moved a proof ends with an error before it writes
`public/`, `public/` stays empty, so that no old proof looks like the result of the failed
run, and the error ends with where the earlier proof is.

`prove` writes
its own public files into a new directory and moves that into place as `public/` at the end.
So nothing that is put into `public/` while it works is in the result, or stands in its way:
building the Challenge runs its code on your machine, and that code could have written there.
What it finds in the place of `public/` at the end it moves under `private/`, and a warning
names it. It then checks that `public/` holds exactly the files above, with the bytes it wrote,
and nothing else. The check is made once: it does not see what a program still running writes
afterwards. If `prove` ends with an error, do not send the directory as it is. A proof made in
several parts is written and checked the same way, by `prove` and by `aggregate`. `aggregate`
starts on `public/` as `prove` does. What it checks first is the stored split, for a wrap
what `prove` checks of one in step 1, and the leaf proofs: that every leaf has one, and that
each is the proof the aggregator will claim. It does not ask for the leaf proofs where an
earlier run kept an aggregator's proof of what is asked now (below). Then it moves a
proof that `public/` holds to a directory of its own under `private/earlier/` and removes a
dry run's files.
It does not run while anything else is in `public/`.

**A finished proof is kept until it is released.** As soon as the proving is done, the proof is
saved under `private/release/`, before it is checked and before anything is written for the
verifier. If what follows fails (the gnark step of a wrap, a full disk, an output directory
that cannot be written), the error says that the proof is kept and where. The same command,
run again, then releases it without proving again: it goes through its steps as usual, and
where it would start proving it takes the kept proof instead, if that is a proof of exactly
what is asked now, the statement the Challenge gives now and the same guest program, and
verifies again. One line, `kept proof: ...`, says so. A kept proof of anything else, or one
that does not verify, is removed with a line that says why, and the proof is made again. For a
proof made in several parts, `aggregate` is the command that releases. A dry run neither uses
nor removes a kept proof. Under a wrap what is kept is gnark's input, which serves either wrap
(see [the two wrap sections](wraps.md)).

The guest's own stdout/stderr goes to `out/private/prove.log`, not the terminal. `private/` holds
your proof in clear: keep it or delete it, but never share it. Before you delete it, copy out of
`private/earlier/` what you still want: the proofs that later runs moved out of `public/`. `prove` makes it readable by its
owner alone, and `prove-leaf` and `aggregate` set that again, so a directory copied to another
machine is closed before anything is written into it. The salt of an unsplit run is not
written anywhere.
Errors from building, exporting or splitting your proof, the precheck and the guest can quote
private source or declarations; they go only to the logs in `private/`. Do not forward error output
or logs to the verifier.
