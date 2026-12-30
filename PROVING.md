# Proving your own theorem with pico-lean

This guide takes a Lean 4 theorem of your own to a proof that a verifier can check, one step at
a time. The verifier's side is in [VERIFYING.md](VERIFYING.md). Every option, cost and limit is
in the [README](README.md) and the files under [docs/](docs); this guide links to them where a
step needs more.

## What you need

| | Dry run and `verify` | Making the proof |
|---|---|---|
| Lean | v4.36.0, the only version accepted | the same |
| OS | Linux x86_64 or macOS on Apple silicon | the same; GPU proving on Linux x86_64 |
| Machine | a laptop: 1 GB of memory for a proof on Lean core, about 11 GB with Mathlib | about 72 GB of RAM or more, or an NVIDIA GPU (a 32 GB card is the one tested) |

A project on another Lean version has to move to v4.36.0 first: `lean-toolchain` set to
`leanprover/lean4:v4.36.0`, and its dependencies at the revisions that go with it (for Mathlib,
the tag `v4.36.0`).

Install Rust and Lean as the README says ([Prerequisites](README.md#prerequisites)), then
`pico-lean` from a clone of this repository ([Install](README.md#install)):

```sh
git clone https://github.com/brevis-network/pico-lean
cd pico-lean
cargo install --locked --path pico-lean
pico-lean vkey       # prints the program id the README gives
```

For proving on a GPU, build with the `cuda` feature instead (section 3). The README's
[Quick start](README.md#quick-start) is this guide on an example that ships with the
repository; run it once. Your own project can live anywhere on the machine.

## 1. Set up the project

Your proof lives in a lake project, next to the challenge: the statement you and the verifier
agree on. Four files in a directory of their own (`MyProject` below) are enough.

`lean-toolchain`:

```
leanprover/lean4:v4.36.0
```

`lakefile.toml`:

```toml
name = "myproject"
defaultTargets = ["MyProject"]

[[lean_lib]]
name = "MyProject"
roots = ["Challenge", "MyProof"]   # and every other module: a shared Defs, your helpers
```

`Challenge.lean`, the statement with its proof left as `sorry`:

```lean
namespace Foo

theorem my_add_comm (a b : Nat) : a + b = b + a := by
  sorry

end Foo
```

`MyProof.lean`, the same theorem, proved, with whatever helpers it needs:

```lean
namespace Foo

theorem swap_aux (a b : Nat) : a + b = b + a := Nat.add_comm a b

theorem my_add_comm (a b : Nat) : a + b = b + a :=
  swap_aux a b

end Foo
```

The rules:

- **The two files declare the same theorem**: the same full name (`Foo.my_add_comm`) and the
  same statement. The verifier checks your proof against their own copy of `Challenge.lean`.
- **The two files are built as the files you name.** Lake has to build each as a module of
  this project, under the module name its path from the project root gives: `roots` above
  makes them modules of the library. A library, an executable or a module of a dependency that
  carries the same name never stands in for either.
- **A definition the statement uses lives in one module that both files import**, and the
  verifier needs that module too; `examples/sum-list-reverse` does this with `Defs.lean`, listed
  in `roots` on both sides. A definition written out in each file can come out under different
  names on the two sides (a `private` helper is enough), and `prove` then stops on a statement
  that differs.
- **`MyProof.lean` and everything else your proof needs beyond the Challenge's imports stay on
  your machine.** They are checked inside the guest and never sent.
- **A challenge you did not write is code**: building it runs it on your machine. Read it first
  ([Prover](docs/prover-reference.md#prover)).

**With Mathlib.** Add it to `lakefile.toml` at the tag for this Lean version. `lake update`
then fetches its prebuilt files (about 8 GB of disk) instead of building it:

```toml
[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "v4.36.0"
```

```sh
ulimit -n 65536      # Linux, in the same shell: with the common default of 1024 the download fails
lake update
```

On Linux, an export that fails with "failed to read file" needs a higher `vm.max_map_count`
([Memory](docs/gpu-and-memory.md#memory)).

Build Mathlib as the verifier does. Compiled from its sources (`--from-source mathlib`), it can
give another public-environment root than the downloaded files, and a proof made against the
other is rejected: run `env-root` the way the verifier does and compare the two outputs before
you prove ([VERIFYING.md](VERIFYING.md#what-the-statement-is-computed-from)).

**With a development of your own.** When the proof is a repository of its own, leave it there
and `require` it, pinned to a commit (the development itself must be on v4.36.0):

```toml
[[require]]
name = "mydevelopment"
git = "https://github.com/me/my-development"
rev = "<commit>"
```

(`subDir = "<path>"` for a development in a subdirectory.) After `lake update`, `MyProof.lean`
imports its root module and proves the theorem by the development's own; `Challenge.lean` imports
only the module that states it, so that module and its imports are the public environment, and a
library the proof uses beyond them (Mathlib, say) is public only if both sides name it with
`--public-module`. A public module must be one the verifier can get and will trust without a
check: make the statement's module public, never a proof's. `examples/elliptic-logarithm-search`
is this layout (its `lakefile.lean` writes the `require` as
`require «…» from git "<url>" @ "<commit>"`).

The development is used as its sources at that commit, here and by the verifier, who requires
it at the same commit when the Challenge imports a module of it:

- its repository tracks no compiled file: nothing under `.lake`, no `.olean` and no `.ltar`.
  `prove` and `verify` refuse a dependency that does;
- its checkout under `.lake/packages` is left as Lake fetched it. An edit there, or a file its
  repository neither tracks nor ignores, is refused: commit the change in the development's
  repository, push it and pin the new commit (`lake update mydevelopment`);
- a verifier who does not take its compiled files on trust compiles it with
  `--from-source mydevelopment`, so it has to compile from its sources on their machine, and
  its lakefile must not ask for a prebuilt archive of its build (`needs = [":release"]` or the
  like), which such a run refuses
  ([VERIFYING.md](VERIFYING.md#what-the-statement-is-computed-from)).

The development may have a library, an executable or a module named like `Challenge.lean` or
`MyProof.lean`: the two files of your project are the ones built and exported. If either file
imports, directly or not, a module of the development that has the name of one of the two and
another content, Lake refuses the build: give your file a module name of its own, as
`MyProject/Challenge.lean` with `MyProject.Challenge` in `roots`.

The statement and the public environment are computed from the compiled modules Lake itself
uses for your files and their imports. A compiled file that is only left in a build directory
is not read, a module has to be declared by a package of the workspace to be imported, and no
library directory may hold a file or a directory named like a part of Lean's own library
(`Init`, `Std`, `Lean`, …).

**What is public.** Everything `Challenge.lean` imports is the public environment: the verifier
has it too, and the guest takes its declarations without checking them again. What your proof
uses beyond that is private and is checked in the guest, which costs cycles. A library module
your proof uses and the Challenge does not import can be made public with `--public-module M`,
passed by both sides. It is then loaded and no longer checked, which takes far fewer cycles.
The price: the verifier decides that list, must have the module, and trusts it without a
check; and the module is no longer private, so never name a module of your own proof
([How it works](README.md#how-it-works)).

## 2. Try it: the dry run

```sh
cd MyProject
pico-lean prove MyProof.lean --theorem Foo.my_add_comm --challenge Challenge.lean \
  --out out --execute-only
```

On a `pico-lean` built with the `cuda` feature, add `--gpu` here as well (section 3).

It builds the project, exports the theorem, checks it natively and runs the guest once. No
proof is made. Read four lines:

| Line | What it tells you |
|---|---|
| `estimate: guest heap … of 1909 MiB; about … cycles, … chunk(s)` | a prediction of the check's size, the heap against the guest's limit |
| `choice: …` | whether the proof will be made in one run or in several parts, and on which figures |
| `executed: … cycle(s) in … chunk(s)` | the guest ran your proof to the end. This chunk count is the main driver of proving time and memory |
| `executed: the guest committed a statement for …; matches the challenge's: true` | the guest accepted the proof, and the statement it committed is the Challenge's |

`global rows of this run: not counted (…)` is no fault: the estimate was far enough from the
limit of one proof that no count was needed. The first run for a project also prints
`exporting the public environment (…)` and caches it: half a minute for Lean core, a minute or
more with Mathlib. Run the dry run before every proof: it shows whether the guest accepts your
proof without the cost of proving it.

## 3. Make the proof

The same command without `--execute-only` (unless the dry run chose several parts: then the
plan it stored is proved with `prove-leaf` and `aggregate`, section 5):

```sh
pico-lean prove MyProof.lean --theorem Foo.my_add_comm --challenge Challenge.lean --out out
```

- **On a GPU**: build `pico-lean` with the `cuda` feature and add `--gpu`, on the dry run too
  ([GPU proving](docs/gpu-and-memory.md#gpu-proving)).
- **On a CPU**: `prove` prints the settings it chose and warns when the host has less memory
  than the run needs; `--concurrency` and `--chunk-size-log2 22` lower the peak
  ([Memory](docs/gpu-and-memory.md#memory)).
- Reference times and memory are in [Expected cost](README.md#expected-cost).

A run that succeeded ends with these lines, and writes two directories:

```
proved `Foo.my_add_comm`
vkey: 0x…                    <- the program id of this proof
public env root: 0x…
hand to the verifier: out/public (never out/private)
```

```
out/public/    proof.bin  bundle.bin  committed.bin  statement.json   <- send this directory
out/private/   exports, guest input, logs                              <- never send
```

`out/private` holds your proof in clear, and its logs and any error output can quote it: do not
forward them either. The project directory with its `.lake` is as private: Lake leaves the
compiled proof, `MyProof.olean`, under `.lake/build`. A proof made in several parts ends with
``proved `Foo.my_add_comm` in N leaf proof(s) and an aggregator proof`` instead, and its `vkey:`
line is the aggregator program's id (section 5).

A later run on the same `--out` puts its own files into `out/public`: another proof, a wrap,
and a dry run too. The proof that was there is not deleted: it is moved first, to a directory
of its own under `out/private/earlier/`, and a line names it. `pico-lean` does not remove it
from there: the directory grows by about 260 KB for every default proof that is moved, and is
yours to clear ([Prover](docs/prover-reference.md#prover)).

A run that fails after the proof was made, because the output directory could not be written
or the gnark step of a wrap failed, has not lost the proof. The error says that it is kept
under `out/private/release`, and the same command, run again, releases it in seconds instead
of proving again; for a proof made in several parts that command is `pico-lean aggregate out`
(section 5; [Prover](docs/prover-reference.md#prover)).

## 4. Hand it over

Send `out/public`: it is all the verifier needs from the proving. Everything else they need
is what the two of you agreed on before, and none of it is taken from the proof directory:
`Challenge.lean` and every project-local module it imports, the theorem's full name,
`lean-toolchain`, a lakefile and `lake-manifest.json` for the Challenge alone, the
`--public-module` list, the `pico-lean` commit, how the libraries are compiled (downloaded, or
with `--from-source`), and where you used them, `--checker both` and the kind of wrap. A
dependency the Challenge imports has to be one the verifier can fetch at the pinned revision.

**Do not send your own lakefile and manifest.** Yours name your private modules, and with
[a development of your own](#1-set-up-the-project) that repository and its commit too. The
verifier's project needs only what the Challenge needs: a lakefile whose `roots` are `Challenge`
and the local modules it imports, with a `[[require]]` for each package the Challenge imports
from or a `--public-module` is in
([the one in VERIFYING.md](VERIFYING.md#verify-a-proof-someone-sends-you)), and the manifest that
`lake update` writes beside it. The revisions in it have to be those of your project: compare the
two manifests, and verify your proof in that project before you send anything.

For a wrap the verifier also needs the verifying key from a source they trust
([wraps](docs/wraps.md)). VERIFYING.md has the reasons: the table in
[Verify a proof someone sends you](VERIFYING.md#verify-a-proof-someone-sends-you) for the
Challenge, the theorem's name, the revisions, the `--public-module` list and the commit, and
the text after it for `--checker both` and the wraps.

The verifier runs, in their own project with their own `Challenge.lean`:

```sh
pico-lean verify out/public --theorem Foo.my_add_comm --challenge Challenge.lean \
  --vkey "$(pico-lean vkey)" --vkey "$(pico-lean vkey --program agg)"
```

The two ids are those of a proof made in one run and of a proof made in several parts. The
verifier takes them from the README of a commit they trust, where their own build prints the
same; you can run the same command first. Both sides need the same `pico-lean` commit,
toolchain, dependency revisions and `--public-module` list ([VERIFYING.md](VERIFYING.md)).

## 5. A large proof

**The command does not change.** One run of the guest is limited: about 1.9 GiB of heap, and
Pico's bound on the global rows of one proof, which this guest reaches somewhere between 6 and
20 G cycles. Beyond that `prove` makes the proof in several parts by itself: leaf proofs, each
of a consecutive stretch of your private declarations, and one aggregator proof over them. The
result is one proof in `out/public`, verified in one step, under the aggregator's program id.

What you see: the `choice:` line says several parts; then a plan with one line per leaf (its
estimated cycles, chunks, heap and global rows); then each leaf's exact count from the
emulator; then the proofs. The dry run does all of this but the proofs, so it tells you the
number of leaves and their sizes beforehand. To see it on a small project, add `--split always`
to the dry run: it forces several parts, and says so in place of the `choice:` line. The last line
of a dry run in several parts is `checked in … leaf run(s) and an aggregator run, natively (…):
they accept a statement for …; matches the challenge's: true`, in place of the `executed:` lines
of section 2. After such a dry run do not run `prove` again: it removes the stored plan, and
would plan and count from the start. The message before that line says what proves the stored
plan: `pico-lean prove-leaf out`, then `pico-lean aggregate out` (both with `--gpu` on a `cuda`
build).

For a worked case, see [`examples/elliptic-logarithm-search`](examples/elliptic-logarithm-search/README.md):
a theorem over Mathlib whose proof has 13,951 private declarations, proved with one `prove`
command on one host with 8 GPUs. 13 leaves were planned, 75.0 G guest cycles in all; the
export, precheck and plan took about 11 min, and the leaves that the emulator counted over the
rows limit of one proof were cut in two by `prove` itself. Its README has the command and the
sizes.

**After an interruption**, once the plan is stored, which it is when the leaves' counts have
been printed, you go on with the two steps `prove` is made of (repeating `prove` on a directory
that holds leaf proofs is refused, because it would remove them). A run that stopped before that
has stored no plan: run `prove` again.

With `--gpu`, `prove` can start proving leaves while it still counts others. A leaf proof made in
that time is kept once the plan is stored, and is discarded if the run stops before then: the
line of such a leaf ends with `to be kept once the plan is stored`. For a development whose
leaves take long to count, use the dry run and then the two commands below, or `prove
--no-overlap`: both store the plan before the first leaf is proved.

A plan is the plan of the last `prove` on the directory: every `prove` removes the one an earlier
run stored, once it is past the checks it makes before it builds anything (its options, its
files, the guest, the keys of a wrap), and the two commands say which theorem and statement the
plan they work on is for. An aggregator proof that was made and could not be released is kept
like the proof of one run (section 3), and `pico-lean aggregate out` releases it.

```sh
pico-lean prove-leaf out     # every leaf that has no proof yet
pico-lean aggregate out      # the aggregator over the leaf proofs; writes out/public
```

On a `cuda` build both take `--gpu`, as `prove` does.

**Planning on one machine, proving on another.** Plan where the Lean project is, with the dry
run. Copy `out/private/split` to the machine with the cards, as `<dir>/private/split`, and run
the two commands above there on `<dir>` with `--gpu`: the proof comes out in `<dir>/public`.
That machine needs `pico-lean` of the same commit and no Lean; the copy is your private proof,
so it must be a machine you would keep `out/private` on. In the run above one `prove-leaf` for
all leaves used all eight cards. The plan counts each leaf for cards of 30 GiB or more unless
`PICO_GPU_MEM=24gb` is set for the planning run; a leaf counted for the other kind of card is
refused before it is proved, and `pico-lean prove-leaf out --leaf N --execute-only` on that
machine counts it again ([Proofs too large for one run](docs/large-proofs.md#proofs-too-large-for-one-run)).

`--checker both` has no proof in several parts: such a proof is made in one run or not at all.

## 6. When `prove` stops

Each of these ends `prove` with `error: …`, and none is decided on an estimate. None leaves a
proof of this run in `out/public`, with one exception that the error states itself: where the
last check of a finished run finds in `out/public`, beside the run's own files, something the
run did not write, those files are there, complete, and the error says so and what to do. A
run that is refused at its start, before it builds anything,
leaves `out/public` as it found it, with the proof of an earlier run if one was there; a run
that fails later has moved that proof to `out/private/earlier/` (section 3). The refusals of
the table that concern the workspace's packages, from "a module under the name … is imported"
to "--from-source: Lake was about to unpack a prebuilt archive", come after that move, and so
do a `:` in a path of the workspace and a package named with `--from-source` that the
workspace does not have. One refusal of a run with `--from-source` comes at the start, before
anything is moved: an `--out` in the project's `.lake` (the row after those). A refusal does
not name a declaration on the terminal: where the tool knows which
one is at fault, the message names a file under `out/private` that holds its name.

After the error, `prove` says what to do next, in up to three lines: `what to do: …`, one
sentence, where the error's own words do not say it already; `guide: …`, which names this
section; and `prompt: …`, where it has written a prompt for a coding agent (below). Where
`out/public` held a finished proof when the run started, a last line, `earlier proof: …`,
says that the proof is still there and is the earlier run's, or where this run moved it.
Errors that end the command before `prove` itself starts have no such line, and leave
`out/public` as it was: among them a command line that the argument parser does not take (as
`--groth16` without `--keys`, or `--split always` with `--checker`), options of a wrap that
do not go together, and a command that is refused because another `pico-lean` works on the
directory. Nor has a move of that proof that fails, which says in its own words where the
proof is.

| What you see | Why | What to do |
|---|---|---|
| `` `lake build …` failed `` | Lean itself does not accept the proof file (details in `out/private/lake.log`), or the Challenge or a module named with `--public-module` (details on the terminal); or a package of the workspace that is not built yet cannot be compiled on this machine. `pico-lean` does not let Lake fetch prebuilt builds of packages by itself: a package that is not built yet is compiled from its sources, and what you fetched or built beforehand is used as it is. Unless Lake says that nothing failed but the file itself, a line `note: for the case that what failed to compile is a package the project depends on …` follows the error (not in a run with `--from-source`, nor where you have set `LAKE_NO_CACHE` yourself) | run `lake build` in the project and fix what it reports. For a package that cannot be compiled here, get its build first, outside `pico-lean`: `lake exe cache get` where the project uses Mathlib's cache, or `lake clean <package>` and then the `lake build` command the error names (run by itself, Lake fetches a prebuilt build for a package without a build directory, if one is offered: the package's release, or a build from Lean's package index); then run again. `LAKE_NO_CACHE=false` in the environment has Lake fetch such builds by itself in the tool's runs too |
| `` `…` is a module of no library of this project ``, or ``Lake does not build `…` as the module `…` of this project`` | the Challenge or the proof file is in no `lean_lib` of the project, or Lake builds it elsewhere than as the module its path from the project root names: a library with a `srcDir`, a file of a dependency, a build directory other than `.lake/build`, or a lakefile that keeps Lake from restoring cached files to the build directory (`restoreAllArtifacts = false`) | name the file's module in the `roots` of a `lean_lib` of the project, as `MyProject.Challenge` for `MyProject/Challenge.lean`; where the error names two paths, remove the setting that makes them differ |
| ``a module under the name `…` is imported, …``, or ``the module `…` is imported, and Lake names no compiled file for it`` | the Challenge, the proof file or a module they import imports a module that no package of the workspace declares: Lake compiled against a compiled file that merely has the module's name, in a build directory. Such a file is not read | declare the module in a library of the package that has its source, or remove the import |
| ``… under the root name `…` of the toolchain's own library`` | a library directory of the workspace holds a file or a directory named like a part of Lean's own library (`Init`, `Std`, `Lean`, …), or a package builds a module under such a name: Lean reads the toolchain's modules of that name from there, and Lake has compiled against them whatever it compiled while the entry was there | remove it, and with it what was compiled while it was there, which Lake does not compile again by itself: `lake clean` removes the build directory of every package (fetch a downloaded cache again after it); where Lake's artifact cache is, or was, on for the workspace, those builds are in it as well, and `lake cache clean` removes them. That command empties Lake's whole cache on the machine, which other projects share: they compile again what they need. Then build again. Give a module of your own another root name |
| ``the dependency `…` carries compiled files in its repository``, or ``the project carries compiled files in its repository`` | the repository of a git dependency, or the one the project itself is in, tracks files under `.lake`, `.olean` files or `.ltar` files. Lake would take them for what the sources compile to, and compile nothing | require a revision of the dependency whose repository has none, and run `lake update`; for the project, take the files out of its repository (`git rm --cached <file>`) and delete them, wherever in the project they are. Where git does not answer for the project's repository at all (one of another owner, in a container for instance), its own message names the setting to change |
| ``the dependency `…` has local changes: …``, or ``the dependency `…` has local changes that git is told not to look for: …``, or ``the dependency `…` is checked out at `…`, and `lake-manifest.json` pins `…` `` | the checkout of a git dependency is not what its repository has at the commit the manifest pins: a file is edited, added or removed there, or a file is marked in git's index as one not to compare. Lake would build the checkout as it is. The last message is for a manifest that pins something else than a full commit id: Lake checks out what it stands for, and the two are not the same words | restore the checkout (`git status` there shows what differs; a mark is removed with `git update-index --no-assume-unchanged <file>` and with `git update-index --no-skip-worktree <file>`, one command each), or commit the change, push it and pin the new revision with `lake update` |
| ``the package `…` is not the one `lake-manifest.json` pins``, or ``the library directories of the workspace are not those of the packages `lake-manifest.json` pins``, or ``the library directory `…` is of no package that `lake-manifest.json` pins`` | Lake loads a package from somewhere the manifest does not say: `.lake/package-overrides.json` replaces an entry of the manifest, Lake loads a package the manifest has no entry for, a library directory Lake compiles against is in no package the manifest accounts for, or Lake compiles against another number of library directories than one for the project and one for each package found by the manifest; the last also where a package with a `/` in its name alone requires another, which the error then says | delete `.lake/package-overrides.json`; a package that is to come from a directory is required with `path` in the lakefile, so that the manifest says so; `lake update` where the manifest lacks an entry; a package with a `/` in its name is required under a name without one |
| ``the lakefile and `lake-manifest.json` name different sources for the dependency `…` (another …)``, or `` `lake-manifest.json` pins the dependency `…` to the commit `…`, and has `…` as the revision that was asked for `` | the two files differ: the lakefile requires the dependency from another URL than the manifest has, at another revision, or with `git` where the manifest has a `path` or the reverse; or the manifest pins another commit than the one it says was asked for. What is built is what the manifest pins ([what is compared, and what is not](VERIFYING.md#what-the-statement-is-computed-from)) | make the two say the same: put back in the lakefile, or in the manifest, what was agreed on; or run `lake update <the dependency>`, which has the manifest follow the lakefile, and read the `url` and the `rev` it then pins |
| ``--from-source: Lake was about to unpack a prebuilt archive …`` | in a run with `--from-source`, the build needs a prebuilt archive of a package: its lakefile asks for one by itself (`needs = [":release"]`, or the like), or one is left beside its build directory. Such a run unpacks no archive, so the build stops there and the run is refused | use a revision of the package whose lakefile asks for no prebuilt archive; or leave `--from-source` away, and take the compiled files Lake fetches for the workspace on trust |
| ``--from-source: the output directory `…` is in the project's `.lake` `` | in a run with `--from-source`, Lake removes the build directory of each package named, the project's own among them, with all that is in it; an output directory in `.lake` could go with it, and the proofs it keeps. Refused at the start: nothing is moved or removed | give an `--out` outside the project's `.lake` |
| `challenge: policy: declaration … not found` | the Challenge has no theorem of the name given as `--theorem` | give the theorem's full name |
| ``lean-toolchain pins `…`, but pico-lean supports only `leanprover/lean4:v4.36.0` `` | only Lean v4.36.0 is accepted | move the project to v4.36.0 |
| `native precheck accepted the proof, but for a different statement than the challenge's` | the two files do not state the same theorem, or a definition the statement uses differs between them | make the statements identical; put shared definitions in one module both import |
| `the private export cannot be split for the guest; details in out/private/prune.log` | the log says why. `sorryAx …`: the proof uses `sorry` | finish the proof |
| `native precheck rejected the proof (exit status: 1); details in out/private/precheck.log` | a rule of the checker, which the log gives. `private axiom`: `native_decide`, or an `axiom` of yours. `target not found`: the proof file has no theorem of that name. `inductive block not in Lean's staged form`: an inductive type in a shape the checker does not take | `target not found`: prove the theorem in the proof file under its full name. The others: prompt 3 |
| `native precheck rejected the proof (exit status: 101)`, then `The declaration whose check did not pass is named in out/private/refused-declaration.log` | the checker does not accept that declaration, although Lean does: [Other limits](docs/security-and-limitations.md#security-and-limitations) lists the known cases | prompt 3, or make its module public |
| the same, then `Why: …`, in a proof made in several parts | a proof unfolds the proof of an earlier private theorem, which a leaf seals once it is checked | state that theorem as a `def` (prompt 1) |
| `the guest would run out of heap on one declaration alone: …`; the name is in `out/private/refused-declaration.log`, or in `out/private/split/failure.log` for a proof in several parts | the check of one declaration needs more than the guest's whole heap; no cut helps | make it cheaper or several declarations (prompt 2), or make its module public |
| `one private declaration alone needs more than the … MiB of guest heap a leaf has`, or `… alone takes … units of global rows in the emulator …, and one proof has 2076672`; details in `out/private/split/failure.log` | one declaration is over a leaf's heap, or over the global rows of one proof, by itself | the same (prompt 2) |
| from `prove-leaf --execute-only`: `leaf N of M is over the limit of global rows of one proof: … the proof has to be planned again`, then `hint: this leaf is one declaration …` | the leaf's count is over the limit, and it has one declaration, so no cut helps | plan again with `--split always --execute-only`: that run names the declaration in `out/private/split/failure.log` and writes prompt 2 |
| with `--split never` or `--checker both`: `one run does not hold this proof: …`, or `the guest would run out of heap: …` | one run cannot hold the proof | without `--split never`, and without `--checker both`, the proof is made in several parts |
| `one run does not hold this proof: the run's chunks hold too many cross-chunk events for one proof: …`, after the proving | `prove` took one run without a count, on its estimate or, with `--skip-precheck`, without one, and the run's global rows passed the limit of one proof while it was proved | prove it in several parts: the command with `--split always`, and without `--skip-precheck`, `--elf` and `--checker`, which a proof in several parts does not take (section 5) |
| `native precheck timed out after 1800 s and was stopped` | the native check takes longer than the limit | `--precheck-timeout <SECONDS>` |
| `` `…/private/split` holds the proof of … leaf(s) from an earlier run `` | `prove` was repeated on a directory with leaf proofs | `pico-lean prove-leaf`, then `aggregate` (section 5) |
| `another pico-lean is working on this output directory` | one `prove` or `aggregate` at a time works on a directory | wait for it, or give another `--out` |
| `the guest rejected the input or proving failed: …` | the guest's own run, or Pico's prover, stopped on something the native check does not see. The error names `out/private/prove.log` where the run wrote into it, and says so where the log is empty | read the log; where it is empty and the run had `--skip-precheck`, run without that option: if the guest refused the proof, the native check stops at the same, and its log has the reason |
| an error with `a card ran out of memory: …` in it | a card had less free memory than the proof takes: another process holds the card, in part or whole, or the card is too small. The run needs the memory of every card it proves on ([GPU proving](docs/gpu-and-memory.md#gpu-proving)) | leave the cards another process holds out of `CUDA_VISIBLE_DEVICES` (`nvidia-smi` shows them), or prove on a card with more memory, and run the command again; after a `prove` that kept leaf proofs, `pico-lean prove-leaf` and then `pico-lean aggregate` go on from them (section 5) |
| an error with `GPU proving failed: GPU proving failed: …` or `GPU proving failed: the pipeline produced no root proof` in it, or with `cudaErrorDevicesUnavailable`, and no word of memory | Pico's proving stopped on the cards, while it set them up or later, or another process holds one for itself (`cudaErrorDevicesUnavailable`). The run's log, `out/private/prove.log` or in `out/private/split`, has what Pico said | the same: cards that no other process holds, and the command again, or the two commands after a `prove` that kept leaf proofs; if it fails there too, read the log |
| an error with `GPU proving failed: …` in it once | Pico did not start proving, for the reason that follows: no usable card, a card that is too small, more history slots than the host's memory takes, or a setting in the environment | change what the reason names; for the host's memory, set `PICO_HOST_MEM=low` |
| an error with `the guest's commits cannot be proved: …` in it | only with `--elf`: that guest commits a digest in part, or twice | end the guest through `pico-sdk`'s halt, which commits each digest once and whole |
| an error, then `The proof itself was made, and is kept in out/private/release (private)` | the proof was made, and what came after it failed: the gnark step of a wrap, or the writing of `out/public` | remove the cause the first line names, then run the same command again: it releases the kept proof in seconds, without proving again (after a `prove` in several parts: `pico-lean aggregate out`) |

**Any other refusal** ends with the `guide:` line alone. Most are about the command, the
machine or the output directory rather than the proof: a missing toolchain, files in
`out/public` that are not a proof's, a stored split that `prove-leaf` or `aggregate` cannot go
on with, or none because a later `prove` removed it (section 5). Where there is something to do, the error's own words say it. An option
that does not go with the run or with this build of `pico-lean` is refused in its own words,
with no `what to do:` or `guide:` line after them.

**Without changing your Lean code**: a declaration that is too large or that the checker
rejects stops mattering once its module is public (`--public-module`, section 1), at that
option's price.

**With a coding agent.** Where one of the three prompts below applies, `prove` writes it to
`out/private/agent-prompt.txt`, filled in for your project, and says so in its `prompt:` line.
`pico-lean prompt out` prints that file, for a pipe or the clipboard. The file is private, like
everything in `out/private`: it names the declaration the check stopped at, where the tool
knows it, so what `pico-lean prompt` prints is for your own agent and nobody else. `prove`
itself prints no private declaration's name. The next `prove` on the same `--out` removes the
file, and `out/private/refused-declaration.log` with it, so that neither outlives the refusal
it belongs to.

Each prompt is for an agent working in your project. All three leave the Challenge and the
theorem's statement alone and end with a dry run. To use one by hand, put in what the tool
fills in: `<Dir>`, the directory `prove` was run in; `<ProofFile>`, `<Name>`, `<Challenge>`
and `<OUT>`, the proof file, the theorem, the Challenge and the `--out` of your command;
`<Options>`, its other options that a dry run needs, such as `--public-module` or, on a `cuda`
build, `--gpu` (nothing, if it has none); `<Refusal>`, the lines `prove` ended with, from
`error:` on; `<LogFile>`, the file under `out/private` that the error names; `<Declaration>`,
a line with the name that file holds, where it holds one (leave the line out otherwise).

Prompt 1, for `Why: …`:

```text
This Lean 4 project (toolchain v4.36.0) is proved with pico-lean, which refused it while
proving in several parts. Its rule there: once a private theorem is checked, later declarations
see only its statement, never its proof term. A proof that has to unfold the proof of an
earlier private theorem is refused, although Lean accepts it. The cause is a computation that
goes through the proof itself: for example `decide` evaluating a recursor applied to that
theorem.
Work in the directory <Dir>: the paths below start there. What pico-lean printed:
<Refusal>
<Declaration>
1. Find the earlier theorem whose proof the declaration that failed unfolds. <LogFile> names
   the declaration, where it is not named above. A name such as `foo._proof_1` or
   `foo.match_1` is a part that Lean made of `foo`: the declaration in your source is `foo`.
2. Prefer the smallest change: state that earlier theorem as a `def` with the same name, type
   and body (`set_option linter.defProp false` silences the linter). A definition's value stays
   visible to later proofs.
3. Otherwise rewrite the failing proof so that it uses the earlier theorem through its
   statement only (rewriting, `apply`, simp lemmas), not by computation.
4. Do not change <Challenge> or the statement of the target theorem. Add no axiom, no
   `sorry`, no `native_decide`.
5. After each change run `lake build`, then
   `pico-lean prove <ProofFile> --theorem <Name> --challenge <Challenge> --out <OUT> <Options> --split always --execute-only`.
   Stop when it prints `matches the challenge's: true`. If it stops with another error, read
   that error: `pico-lean prompt <OUT>` prints the prompt for it, when it has one.
Report each declaration you changed and why.
```

Prompt 2, for one declaration that is too large:

```text
This Lean 4 project (toolchain v4.36.0) is proved with pico-lean, which checks it inside a
zkVM. One declaration is too expensive to check there by itself: more than about 1.9 GiB of
heap, or more work than one proof holds. pico-lean cuts a proof between top-level declarations,
never inside one, so the declaration has to become cheaper or become several declarations.
Work in the directory <Dir>: the paths below start there. What pico-lean printed:
<Refusal>
<Declaration>
1. Rewrite the proof of that declaration only: keep its name and its statement, and leave
   every other declaration as it is. <LogFile> names it, where it is not named above. A name
   such as `foo._proof_1` or `foo.match_1` is a part that Lean made of `foo`: the declaration
   to rewrite is `foo`.
2. Find what makes its proof term large or makes the kernel compute: `decide`, `rfl`, `simp`
   or `norm_num` evaluating large terms or numerals; `omega` or `linarith` over unfolded
   constants; the value of a `let` or `set` carried through the proof; long `calc` or `have`
   chains kept in one term; large case splits.
3. Make it cheaper, in this order of preference: (a) use lemmas of a library the Challenge
   imports instead of computing; (b) `generalize` unfolded constants before `omega` or
   `linarith`, and make a `let` or `set` binder opaque where the proof never looks inside it
   (`obtain`, or `set … with h; clear_value`); (c) move each large `have`, and each large
   algebraic step, into a top-level lemma of its own, which may be `private`, and use it by
   name; (d) one lemma per case of a large case analysis; (e) prove the general statement
   once and instantiate it.
4. Do not change <Challenge> or the statement of the target theorem. Add no axiom, no
   `sorry`, no `native_decide`: `#print axioms` of the declaration may list only `propext`,
   `Classical.choice` and `Quot.sound`.
5. After each change run `lake build`, then
   `pico-lean prove <ProofFile> --theorem <Name> --challenge <Challenge> --out <OUT> <Options> --execute-only`.
   Stop when it prints `matches the challenge's: true`. If it stops with another error, read
   that error: `pico-lean prompt <OUT>` prints the prompt for it, when it has one.
Report what you split or replaced.
```

Prompt 3, for what the checker does not accept:

```text
This Lean 4 project (toolchain v4.36.0) is proved with pico-lean, whose checker accepts less
than Lean does in the part of a proof that is not in the Challenge's imports. Make that part
conform without changing what is proved. The rules:
- Axioms: only `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, no `native_decide`
  (use `decide`, or a proof), no `axiom` of your own.
- A theorem of a library the Challenge imports is available through its statement only, never
  its proof term.
- An inductive type may not have a `let` or an applied lambda in its type or constructor types
  that mentions the type itself, and may not occur inside an index of itself.
- A definition both the Challenge and the proof need lives in one module that both import.
Work in the directory <Dir>: the paths below start there. What pico-lean printed:
<Refusal>
<Declaration>
1. Read <LogFile> for what was refused, and the check's own log where the lines above name
   one: it has the checker's words. Where no declaration is named, here or there, only the
   rule is known: find in <ProofFile> and the modules it imports from this project what
   breaks that rule. A name such as `foo._proof_1` or `foo.match_1` is a part that Lean made
   of `foo`: the declaration in your source is `foo`.
2. Fix that by the rules, with the smallest change.
3. Do not change <Challenge> or the statement of the target theorem.
4. After each change run `lake build`, then
   `pico-lean prove <ProofFile> --theorem <Name> --challenge <Challenge> --out <OUT> <Options> --execute-only`.
   Repeat until it prints `matches the challenge's: true`. If it stops with another error, read
   that error: `pico-lean prompt <OUT>` prints the prompt for it, when it has one.
Report each declaration you changed, the rule it broke, and what you did.
```

## 7. What the proof reveals

The default proof ends at COMPRESS, which gives no zero-knowledge guarantee. It does not
contain your Lean proof, and it shows its scale: the chunk count and other sizes, and whether
it was made in several parts. `--groth16` or `--plonk` wraps it in an outer proof whose public
inputs are the program id and a digest of the statement alone. What you hand over beside
`out/public` can tell more than the proof does: your own lakefile and manifest name your private
modules and repositories ([Hand it over](#4-hand-it-over)). Read
[Security and limitations](docs/security-and-limitations.md#security-and-limitations) before relying on either.
