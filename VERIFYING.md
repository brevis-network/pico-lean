# Verifying a pico-lean proof

> Test-only proof of concept. Do not use it where a forged or leaking proof costs anything.

For the verifier: you stated a theorem, and someone hands you a proof directory (`public/`) for it.
This page covers the default proof, called COMPRESS (Pico's succinct proof, which is not
zero-knowledge), from the command line. You need no prover, no GPU and no Pico install.
[README.md](README.md) describes the tool, [PROVING.md](PROVING.md) the prover's side.

## What `VERIFIED` means

`pico-lean verify` prints `VERIFIED` and exits 0 only when all of these hold:

1. `bundle.bin` names the guest program id you passed as `--vkey`. The guest is the checker
   program that runs inside Pico;
2. `proof.bin` is a valid Pico proof that this program ran to completion and committed the bytes in
   `committed.bin`;
3. those bytes equal, byte for byte, the statement your own machine computes from your
   `Challenge.lean`, your `--theorem` and the public environment your own Lean exports. The public environment is made of the modules your Challenge imports and
   any you add with `--public-module`; a proof uses them without proving them.

Together: someone holds a Lean proof of the theorem as your Challenge states it. The checker
inside the guest (nanoda_lib, not the official Lean kernel) accepted every private declaration of
it. It uses no axiom besides `propext`, `Classical.choice` and `Quot.sound`. It builds on the
public environment you computed, which is trusted and not re-checked.

`VERIFIED` does not establish these:

- **That the checker is right.** A soundness bug in nanoda_lib or in Pico makes `VERIFIED` wrong.
- **Who made it, or when.** Nothing in a proof says who made it or when: the person who sent it
  may have had someone else prove it, and anyone can present it to anyone, at any time.
- **Secrecy of the proof.** COMPRESS is not zero-knowledge.

The limits of each part are in
[Security and limitations](docs/security-and-limitations.md#security-and-limitations).

## What you need

| | |
|---|---|
| OS | Linux x86_64 or macOS on Apple silicon |
| Tools | `git`, `curl` and a C compiler reachable as `cc` |
| For a Groth16 or PLONK proof | also Go 1.24 or later on `PATH`, and the network on the first such run: `verify` then builds the gnark backend, `pico-gnark`, from the Pico source Cargo fetched for the install, with Go, the C compiler and Cargo (about a minute; it downloads Go modules and crates), and keeps it in the cache directory. A `pico-gnark` on `PATH`, or `PICO_GNARK_BIN` or `PICO_GNARK_IMAGE`, is used instead ([Optional Groth16 wrap](docs/wraps.md#optional-groth16-wrap)). And the verifying key, from a source you trust and never from the proof directory. The default proof needs none of this |
| Rust | [rustup](https://rustup.rs); it fetches the nightly that the repository's `rust-toolchain` file names |
| Lean | [elan](https://github.com/leanprover/elan) with `leanprover/lean4:v4.36.0`, exactly: no other version is accepted |
| Disk | About 6.8 GB to install. Once `pico-lean` is installed, only the Lean toolchain (3.3 GB) and the binary are still needed for the default proof. The first verification of a project also writes its public environment to a cache: 14 MB for Lean core, after 350 MB of temporary files |
| Memory | 1.1 GB at peak to verify a Challenge that imports only Lean core. The build needs more: its largest compiler process reaches 3.2 GB, and Cargo runs one per core |
| Time | Install: about 2 minutes on 32 cores, most of it the build, which is about 11 CPU-minutes. First verification of a project that imports only Lean core: under a minute. Later ones: under 2 s |
| Network | To install (about 1.4 GB) and to fetch a project's lake dependencies, if it has any. Verifying the default proof needs none |

## Install

Install Rust and Lean (skip an installer you already have), clone the repository and build:

```sh
curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y --default-toolchain none
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y --default-toolchain none
source "$HOME/.cargo/env"; source "$HOME/.elan/env"
elan toolchain install leanprover/lean4:v4.36.0
git clone https://github.com/brevis-network/pico-lean
cd pico-lean
cargo install --locked --path pico-lean
```

`cargo install` downloads the Rust toolchain on first use, builds `pico-lean` with the Pico
verifier linked in, and puts it in `~/.cargo/bin`.

Then fix the guest program id you will pin. The first command below takes it from the README's
Install section. The last prints the id of the default guest embedded in your build, which is the
same value:

```sh
VKEY=$(grep -oE '^0x[0-9a-f]{64}$' README.md | head -1)
echo "$VKEY"
pico-lean vkey
```

A proof that is too large for one run is made in several parts, and names another program, the
aggregator (see [A proof made in several parts](#a-proof-made-in-several-parts)). Fix its id as
well: the third id of the README's Install section, which `pico-lean vkey --program agg` prints
for your build:

```sh
VKEY_AGG=$(grep -oE '^0x[0-9a-f]{64}$' README.md | sed -n 3p)
echo "$VKEY_AGG"
pico-lean vkey --program agg
```

## Verify a shipped example

[`examples/proofs.tsv`](examples/proofs.tsv) lists the examples that ship a proof in
`proof/public/`, about 260 KB each, with the theorem, the files and a digest of the inputs of each.
From the root of the checkout, with `VKEY` set as in [Install](#install):

```sh
cd examples/quick
pico-lean verify proof/public --challenge Challenge.lean --theorem Quick.eq_chain \
  --vkey "$VKEY"
```

It prints the theorem's type as the checker sees it, pretty-printed from your own copy of
`Challenge.lean`, then the committed statement as JSON, the program id of the proof, and the
verdict:

```
theorem Quick.eq_chain : forall {α : Sort u} (a b c : α), Eq a b → Eq c b → Eq a c
{
  …
  "target": "Quick.eq_chain",
  …
}
program id of the proof: 0x24fc336e33654cbf17c518ac6618b9d215d26b3522bd1dd56ffc425061affc04
VERIFIED: `Quick.eq_chain` has a proof accepted by the pinned checker
```

Every run also prints the size of the public environment, `public environment: 1 root
module(s), … leaves`: the modules your Challenge imports directly (here `Init` alone) and each
`--public-module`, and the declarations of their whole import closure, which the proof takes
as true. The first run exports that environment before it, with the line `exporting the public
environment (1 root module(s)); cached afterwards in …`. The second example:

```sh
cd ../sum-list-reverse
pico-lean verify proof/public --challenge Challenge.lean --theorem Bar.sumList_reverse \
  --vkey "$VKEY"
```

Its last line is ``VERIFIED: `Bar.sumList_reverse` has a proof accepted by the pinned checker``.
Change what is proved or checked and it fails, for example: another `--vkey` (exit 3), a flipped
byte in `proof.bin` (exit 4), an edited statement in `Challenge.lean` or another public environment
(exit 5); see [Failures](#failures).

### What a shipped example cannot show

- **Freshness.** Nothing in it says when it was made: anyone can present that directory to anyone,
  at any time.
- **Privacy.** The proof file `MyProof.lean` sits next to it in the repository.
- **Independent pins.** The Challenge, the program id and the proof all come from the same checkout.

It shows that your install works and what the procedure and its output look like.

## The EthLib example

`ethlib-nonce-reuse` builds on EthLib and Mathlib and ships no proof. Its theorem
`nonceReuse_gives_key_cost` states that one procedure of at most 7 scalar-field operations returns
the private key from the values of any two ECDSA signatures on secp256k1, made as SEC 1 specifies,
that share a nonce and sign different hashes; the procedure model and its cost are defined in
`NonceReuseCost/Defs.lean`. Its [README](examples/ethlib-nonce-reuse/README.md) says what it pins
and what is public.

This section is optional, and the one place on this page that proves: to see what a Mathlib-sized
public environment costs the verifier, you make a proof yourself and verify it, so you need the
prover's side too ([PROVING.md](PROVING.md); for the full `prove`, a host with the memory the
README's [Expected cost](README.md#expected-cost) names; the dry run with `--execute-only` runs
anywhere).
`lake exe cache get` fetches EthLib and Mathlib, about 9 GB of disk and a few minutes over the
network; it opens thousands of files at once, hence the `ulimit` line. `VKEY` is the program id
README states, as in [Install](#install); the block sets it again for a new shell:

```sh
cd ../ethlib-nonce-reuse
ulimit -n 65536
lake exe cache get
VKEY=$(grep -oE '^0x[0-9a-f]{64}$' ../../README.md | head -1)
pico-lean prove NonceReuseCost/MyProof.lean --theorem nonceReuse_gives_key_cost \
  --challenge NonceReuseCost/Challenge.lean --out out --execute-only
pico-lean prove NonceReuseCost/MyProof.lean --theorem nonceReuse_gives_key_cost \
  --challenge NonceReuseCost/Challenge.lean --out out
pico-lean verify out/public --challenge NonceReuseCost/Challenge.lean \
  --theorem nonceReuse_gives_key_cost --vkey "$VKEY"
```

The dry run exports the public environment and checks that the guest commits the Challenge's
statement, without proving. The environment has about 305,000 leaves, so that first export takes a
few minutes and about 5 GB of memory; it is cached, and later verifications take about 6 to
10 s. The type `verify` prints fills a dozen lines, from
`theorem nonceReuse_gives_key_cost : Exists` down to the JSON.

## Verify a proof someone sends you

Agree on these with the prover before any proving. Each is something the result depends on: a
difference can make verification fail.

| Agree on | Why it matters |
|---|---|
| `Challenge.lean` and every project-local module it imports (such as `Defs.lean` in `sum-list-reverse`) | They are the statement, and every theorem in the local modules is taken as true without checking |
| The theorem's full name (`--theorem`) | You name the theorem, never the prover. Both sides must spell it the same way |
| The dependency revisions: `lean-toolchain`, the lakefile and `lake-manifest.json` | With the Challenge's imports they define the public environment, and everything in it is taken as true. Choose them yourself, or check every URL and revision in them: a manifest can point a library at a fork that holds a false theorem. A dependency is its sources at the pinned commit: one whose repository carries compiled files, or whose checkout has been changed, is refused ([What the statement is computed from](#what-the-statement-is-computed-from)) |
| How the libraries are compiled: downloaded (`lake exe cache get` for Mathlib), or from their sources | The two can give different roots for the same sources, and a proof made against the one is then rejected against the other, with exit 5 on `public_env_root` ([The public-environment root](#the-public-environment-root)) |
| The `--public-module` list (usually empty) | Each module on it joins the public environment wholesale. You decide the list; add only modules you have locally and trust |
| The guest program id (`--vkey`) | It names the program that checked the proof. Take it from a source you trust, never from the prover or from an ELF the prover sent |
| The `pico-lean` commit | Both sides build from the same commit. A prover on another one may run another guest or another Pico revision; the proof is then rejected after all the proving is done, with exit 3 or 4; if you pinned the program id of the prover's version, it can fail with exit 5 on `checker_id` |

Write the Challenge and its local modules yourself, or read them as you would a contract: a
definition the statement uses can change what it says, and a theorem in a local module is accepted
as it stands, so allow only definitions there or check each theorem. The same holds for the
modules of a required development that the Challenge imports: when the Challenge only names a
statement defined there (`theorem t : Dev.statement := sorry`), the content of what is proved
is in that development, at the revision `lake-manifest.json` pins. Read the module that
defines the statement and every definition it uses, at that revision, as you would local
modules; every theorem of the development's modules that the Challenge imports is taken as
true. Building these files runs
their code on your machine (`#eval`, `initialize`, macros, the lakefile), so read a Challenge you
did not write before building it.

Your project is a lake project of your own. The prover's proof file is never in it:

```
YourProject/
  lean-toolchain    # leanprover/lean4:v4.36.0
  lakefile.toml     # below; with dependencies, also their lake-manifest.json
  Challenge.lean    # the statement, its proof `sorry`
```

```toml
name = "challenge"

[[lean_lib]]
name = "Challenge"
roots = ["Challenge"]    # add each local module the Challenge imports
```

`verify` builds the file you give as `--challenge`, which Lake has to build as a module of
your project, under the module name its path from the project root gives: `roots` makes it one
here. A library, an executable or a module of a dependency that carries the same name never
stands in for it.

A development that the prover wrote and your Challenge imports (the module that states the
theorem, and what it imports) is a dependency like any other: `require` it from its repository
at a commit, read what your Challenge imports of it, and compile it yourself with
`--from-source` ([What the statement is computed from](#what-the-statement-is-computed-from)).

If the project depends on Mathlib, run `lake exe cache get` in it first (on Linux after
`ulimit -n 65536`, as in [The EthLib example](#the-ethlib-example)): `verify` builds the
Challenge's module and what it imports with its output in a log, so without the cache it builds
Mathlib from source, silently and for a long time, and can then arrive at another root than a
prover who downloaded it. When the proof comes back, set `VKEY` and `VKEY_AGG` again as in
[Install](#install) if this is a new shell, and verify, with the path of the directory you
received and the full name of your theorem in place of the two below:

```sh
cd YourProject
pico-lean verify path/to/received/public --challenge Challenge.lean \
  --theorem Foo.my_add_comm --vkey "$VKEY" --vkey "$VKEY_AGG"
```

Give both program ids: you need not know whether the proof was made in one run or in several
parts. Add `--public-module M` for each module on the agreed list: another list can give another
root, and then an honest proof is rejected with exit 5, on `public_env_root`.

Everything it prints before the JSON is the theorem's type, from your own files. That print leaves
out implicit arguments and does not expand definitions: what was proved is what your
`Challenge.lean` and its local modules say, together with the modules of the agreed
dependencies that define what they name. For a Challenge that only names a statement of a
required development the print is one name, such as `theorem t : Dev.statement`, and the
statement itself is in that development's modules at the agreed revision: those are what to
read. `verify` reads `proof.bin`, `bundle.bin` and
`committed.bin` from the directory; `statement.json` is informational and never read. For a
Groth16 proof see [Optional Groth16 wrap](docs/wraps.md#optional-groth16-wrap), and for a
PLONK proof [Optional PLONK wrap](docs/wraps.md#optional-plonk-wrap).

### A proof made in several parts

One run of the guest is limited, so the prover's `pico-lean` makes a large proof in several
parts, and decides that by itself: leaves that each check a part of the private proof, and one
aggregator that ties them together. What you receive is still one directory, and you verify it
with the same command.

Two things differ, and `verify` handles both from the two ids you gave:

- The proof names the aggregator program, not the single-run guest. `verify` accepts a proof
  only under an id you gave, and prints the one it was accepted under (`program id of the
  proof:`). The order of the ids does not matter.
- The statement carries the `checker_id` of the checker that works in parts, in place of the
  single run's; every other field is the same. `verify` holds the proof to the statement of
  its own kind, built from your Challenge either way.

The same holds for a Groth16 or a PLONK proof: give both ids there too.

The aggregator's id stands for the whole of the check: it names the aggregator program and,
through a constant of that program, the one leaf program whose proofs it claims
(ARCHITECTURE.md, [What the aggregator's program id stands for](ARCHITECTURE.md#what-the-aggregators-program-id-stands-for)).
Never give the leaf's id (`pico-lean vkey --program leaf`): a leaf's proof is about a part of
the private proof, not about your theorem. If you want to accept only proofs made in one run,
give `$VKEY` alone; a proof made in several parts is then rejected with exit 3.

The two kinds differ by one rule: in a proof made in several parts a private theorem cannot
be unfolded by the proofs after it
([Proofs too large for one run](docs/large-proofs.md#proofs-too-large-for-one-run)). So a proof that needs
that unfolding passes in one run and is refused in several parts, and a check that fails only
where such a proof is unfolded passes in several parts and is refused in one run. Neither makes
a false statement accepted: what passes with the theorem sealed holds for any proof of it.

A proof made with `--checker both` is for the second guest program, in which con-ron and nanoda
must both accept ([Two checkers](docs/two-checkers.md#two-checkers)). Verify it with
`--checker both` and with that guest's program id as `--vkey`: the second id of the README's
Install section, which `pico-lean vkey --checker both` prints. Without `--checker both`,
`verify` expects a proof of the default guest and refuses one of the second guest. The second
guest proves in one run only: there is no aggregator id to give with it.

### What the statement is computed from

`verify`, `statement`, `env-root` and `prove` compute the statement digest and the root of the
public environment from three things: your own files (the Challenge, the modules of your
project it imports, the lakefile and the manifest), the sources of the dependencies at the
commits `lake-manifest.json` pins, and the Lean toolchain. This is what the tool reads, what
it refuses, and what it takes on trust.

**What is read.** After building your Challenge, the tool asks Lake which compiled file it
used for each module the Challenge imports, directly or not, and for each `--public-module`.
The exports read those files and the toolchain's own library, and no other: a compiled file
that is merely in a build directory under a module's name, left there by an earlier build or
put there by a dependency, is not read.

**What is refused.**

- **A module that no package declares.** A module that is imported and that Lake names no
  file for is refused.
- **A dependency whose repository carries compiled files**: a git dependency that tracks a
  file under `.lake`, an `.olean` file or a `.ltar` file (Lake's archive of a module's
  compiled files). Lake would use such files in place of what the dependency's sources compile
  to. The same holds for the repository your project itself is in, for the files under the
  project's directory.
- **A git dependency with local changes**: a tracked file edited, added or removed in its
  checkout under `.lake/packages`, a file there that git neither tracks nor ignores, or a file
  marked in git's index as one not to compare. Restore the checkout, or commit the change, push
  it and pin the new revision. A checkout at another commit than the pinned one is not refused:
  Lake checks the pinned commit out again before it builds, and the result is about the pinned
  sources. What Lake writes into a package's `.lake` directory, where git does not track it, is
  no change, and neither is a `.DS_Store`. A file that the dependency's `.gitignore`, or your own
  git settings, have git ignore is not seen.
- **A lakefile and a manifest that disagree on a dependency.** What is built is what
  `lake-manifest.json` pins, whatever the lakefile says: for a git dependency the commit `rev` of
  the repository `url`. The manifest also repeats the revision that was asked for, as
  `inputRev`. The tool refuses, naming the dependency, in these cases:
  - Lake finds that the two files differ: for a dependency that the lakefile requires with `git`,
    another URL or another revision than the manifest repeats, or `git` in one of the two files
    where the other has `path`;
  - an entry of the manifest repeats a full commit id, and pins another commit.

  Find out which of the two was agreed on; `lake update <dependency>` has the manifest follow the
  lakefile. **This does not replace reading the manifest.** Where a tag or a branch was asked for,
  nothing tells whether the pinned commit is the one it stands for. Nor is anything compared with
  the lakefile for a package required by its name in the package index
  (`scope = "leanprover-community"`), for the packages that a dependency brings in, for the
  directory of a `path` dependency, or for a package's directory in its repository (`subDir`).
  So read `url` and `rev` of every entry.
- **A package that the manifest does not account for**: Lake's file of overrides
  (`.lake/package-overrides.json`), which replaces entries of the manifest, a package Lake
  loads that the manifest has no entry for, and any library directory Lake compiles the
  workspace against that is not in your project, not in a `path` dependency of the manifest
  and not in the checkout of a git dependency of the manifest. A git dependency of the
  manifest is held to its repository if the project or a package Lake has loaded requires
  it, or if one of the library directories Lake compiles against begins with its checkout:
  so also one whose lakefile puts its build directory outside its checkout. Lake has one
  library directory for each package it loads; another number than that of the packages
  found is refused. An entry of the manifest for which neither holds, with or without a
  checkout, is passed over: no package Lake has loaded requires it, and Lake compiles
  against nothing in its checkout. Lake cannot be asked what a package with a `/` in its
  name requires: a workspace in which such a package alone requires another is refused,
  and the refusal names the package.
- **A `:` in a path that Lake joins into its list of library directories**: in the path of
  your project, in the directory of the packages, in the name of a package or the directory
  of a `path` dependency, or in the build or library directory a package's lakefile names. A
  `:` parts the entries of that list, so neither Lean nor the tool can read it.
- **A file or directory named like a part of Lean's own library** (`Init`, `Std`, `Lean`, …) in
  a library directory of the workspace, and a module of a package under such a name: Lean
  would read the toolchain's modules from there. After this refusal, remove the entry **and**
  what was compiled while it was there: `lake clean`, then build again. Where Lake's artifact
  cache is, or was, on for the workspace, the modules are in that cache too and Lake takes
  them back from it: `lake cache clean` removes them. That command empties Lake's whole cache
  on your machine, which your other projects share; they compile again what they need. Lake
  does not compile those modules again by itself, and the tool cannot tell later that they
  were compiled against the entry.

**What is trusted.**

- **The code a dependency runs when it is built**: its lakefile, and the code of its files
  that runs when they are compiled. It can do anything on your machine.
- **What is already built**: the compiled files in the build directories of your project and
  of the dependencies under `.lake/packages`, however they came there: what
  `lake exe cache get` downloaded for Mathlib, what an earlier build compiled or fetched, what
  came with a copy of a directory. Lake takes a compiled file with a matching record of its
  build for what its source compiles to, and nothing compares the two. `--from-source`
  compiles a package anew.
- **What Lake still takes by itself** for a package that is not named with `--from-source`:
  an archive that the package's lakefile asks for by name (a library that needs the package's
  release), and a module that Lake finds in its artifact cache. Lake reads that cache for a
  package unless it is turned off for that package, and what counts first is the package's
  own lakefile (`enableArtifactCache`), then `LAKE_ARTIFACT_CACHE`, then your project's
  lakefile; it writes to the cache only where it is turned on. So `LAKE_ARTIFACT_CACHE=false`
  turns the cache off for every package but one whose own lakefile turns it on. The tool
  leaves the cache as it is: `LAKE_NO_CACHE`, which the tool sets, is about downloading
  prebuilt builds and does not turn this cache off. Only a run with `--from-source` turns it
  off and also gives Lake an empty cache directory, for the package whose lakefile turns it
  on.
- **What a dependency links to**: a file that a dependency's repository tracks as a link to
  a place outside the repository is read from that place, which no commit pins.
- **Your project's directory as you left it**: its build directory and the compiled lakefiles
  Lake keeps under `.lake/config`. In a project directory that you received from someone
  else, delete `.lake` before the first run.
- **A `path` dependency as it is**: its directory is yours, with the compiled files in it.
  Its repository is not looked at for tracked compiled files, as your project's and a git
  dependency's are. With `copy = true` in the manifest, Lake builds the copy under
  `.lake/packages` that it made when the manifest was last updated, and that copy is what is
  taken.
- **The toolchain as installed.** Lake compiles with the Lean of that toolchain whatever the
  environment says of another (`LAKE_OVERRIDE_LEAN`, `LEAN_SYSROOT`, `LEAN`), and the exports
  read its library.

**The tool does not let Lake fetch prebuilt builds by itself.** Left to itself, Lake downloads
a prebuilt build for a package that is not built yet and that asks for its release
(`preferReleaseBuild`) or that Lean's package index serves a build of, and says nothing about
it. The tool runs its Lake with `LAKE_NO_CACHE=true`, so a package that is not built yet is
compiled from its sources, and what you fetched or built beforehand is used as it is. If a
package cannot be compiled on your machine, the build fails, and a line beginning `note:`
after the error says what to do in that case: get the package's build first, outside the
tool (`lake exe cache get` where the project uses Mathlib's cache, or `lake clean <package>`
and then the `lake build` command the error names: run by itself, Lake fetches a prebuilt
build for a package without a build directory, if one is offered, which is the package's
release or a build from Lean's package index), and run again. That build is then yours to
trust, as the first two entries above say. The line follows a failed build unless, by Lake's
own words, nothing failed but your file itself; it does not know the cause. It is not printed
where the tool is not what keeps Lake from fetching: in a run with `--from-source`, and where
you have set `LAKE_NO_CACHE` yourself, to `true` as to `false`. `LAKE_NO_CACHE=false` in the
environment turns the tool's setting off; a variable that is there without one of the words
Lake reads as yes or no counts as not set.

**`--from-source <package>`** (repeatable; on `verify`, `statement`, `env-root` and `prove`)
compiles a package from its sources in the run. It removes the package's build directory with
all that is in it (keep no file of your own there, and no proof directory: `prove` refuses an
`--out` in the project's `.lake` in such a run), has
Lake read the lakefiles of the workspace from their sources again, and runs Lake so that it
fetches no prebuilt archive of a package by itself and takes nothing from its artifact cache.
A package can also ask for its prebuilt archive by name in its lakefile, which no setting of
Lake's switches off: a run with `--from-source` unpacks no archive, and where the build needs
one, the run is refused (``--from-source: Lake was about to unpack a prebuilt archive …``).
For the same reason a package whose own build runs `tar` cannot be built in such a run. The
workspace is configured afresh for the run: options that an earlier `lake -K… build` gave the
lakefiles are not kept, in the run or after it (configure again with `lake -R -K… build`). Give the
option for every package whose compiled files you would not accept from its author, and
first of all for a development of the prover's that your Challenge imports:

```sh
pico-lean verify path/to/received/public --challenge Challenge.lean \
  --theorem Foo.my_add_comm --vkey "$VKEY" --vkey "$VKEY_AGG" --from-source theirdevelopment
```

The name is the one the package's lakefile gives it, which is its `name` in
`lake-manifest.json` (without the `«»` the manifest puts around a name with a hyphen). It
costs the compilation of the modules your Challenge needs of the package, once: the next run
finds them built. It leaves the other packages as they are, so Mathlib's downloaded files stay
unless you name `mathlib` as well, which compiles the part of Mathlib the Challenge imports.
Your own project's name is accepted too and compiles the project's modules again; it does not
make a project directory that someone else built safe to use, for which `.lake` has to go.

Naming a library that has a downloaded build can change the root: with `--from-source mathlib`,
a Challenge that imports all of Mathlib has another root than with the files
`lake exe cache get` unpacks ([The public-environment root](#the-public-environment-root)), and
a proof made against those is rejected with exit 5 on `public_env_root`. What the option
compiled stays, and later runs without it use those files; to have the downloaded ones again,
remove the project's `.lake` and run `lake exe cache get`. Agree with the prover on how the
libraries are compiled, and compare `env-root` outputs before the proving, each side giving
`env-root` the option if it is to be used.

## Where each trusted value comes from

| Value | Where it comes from |
|---|---|
| Guest program id | The README's Install section, at a commit of this repository you trust. `pico-lean vkey` prints the id of the default guest embedded in your build, the committed `guest/elf/pico-lean-guest.elf`. To check that this ELF is what the source compiles to, rebuild it on Linux x86_64 ([Do I need to install Pico?](docs/rebuilding-the-guests.md#do-i-need-to-install-pico)); a build on macOS gives another id |
| Lean toolchain | `leanprover/lean4:v4.36.0` as elan downloads it from Lean's release server. `verify` requires the project's `lean-toolchain` to pin exactly this |
| Library revisions | Your project's `lake-manifest.json`, and the compiled files Lake builds or downloads for those revisions (`lake exe cache get` for Mathlib). A downloaded cache is trusted as is. `--from-source <package>` compiles a package from its sources instead ([What the statement is computed from](#what-the-statement-is-computed-from)) |
| `pico-lean` | Your own build of a commit you trust. `--locked` holds every crate to `Cargo.lock`; Pico is pinned by git revision in `pico-lean/Cargo.toml`. A proof from a build of another commit fails when the guest or the Pico revision differs: with exit 3 or 4 under the ids of your own build. Under the id of the other build's guest it can fail with exit 5 on `checker_id` |
| Public-environment cache | Written by your own first run, under `$PICO_LEAN_CACHE`, else `$XDG_CACHE_HOME/pico-lean`, else `~/.cache/pico-lean`; later runs read the environment from it. Never copy it from anyone. `pico-lean` refuses a cache directory that another user owns or that everyone can write |

What rests on each of them is in ARCHITECTURE.md's
[Trust assumptions](ARCHITECTURE.md#trust-assumptions).

### The public-environment root

`verify` takes the root from your own project: your Challenge's imports, your `--public-module`
list, your toolchain and the dependency revisions in your `lake-manifest.json`. No option accepts
a root from the prover or from anywhere else. `pico-lean env-root` prints the same value (add
`--public-module M` for each module on the agreed list):

```sh
cd YourProject
pico-lean env-root --refresh-env Challenge.lean
```

The root is computed once and then read from the cache (step 3 of
[Prover](docs/prover-reference.md#prover)). The cache's key covers the content of every compiled
file the export of the environment reads, so a file that has changed, by a rebuild, by
`lake exe cache get` or by `--from-source`, is never given the environment that was exported
from what it was before. Your Challenge's own file is not among them, unless a
`--public-module` is it or imports it: an edit of the Challenge, and another Challenge with
the same imports, are served from the cache.
`--refresh-env`, on `env-root` and on `verify` alike, exports again whatever the cache holds and
replaces the stored entry: pass it to compute a root in this run and not read it back, as when
you compare roots, and when a message says that the cache file is corrupt.

[`env-roots/roots.json`](env-roots/roots.json) records the roots of each example, and of Lean
core alone, and `check.py` recomputes them: from the root of the `pico-lean` checkout,
`python3 env-roots/check.py` for all of them, or named: `quick lean-core-std lean-core-lean
sum-list-reverse` for the entries on Lean core, `ethlib-nonce-reuse` for the one with part of
Mathlib, `elliptic-logarithm-search ecdlp-sqrt12-search` for the two with all of it, the slow
ones. A recorded root is something to compare your own result with, never a substitute for
computing it from your own Challenge.
With one `pico-lean` build, the same compiled files always give the same root. The same sources
do not always give the same compiled files: at Mathlib v4.36.0 on Linux x86_64, Mathlib compiled
from its sources holds more of the helper declarations that Lean generates for proofs than the
files `lake exe cache get` unpacks, and a Challenge that imports all of Mathlib has another root
with the one than with the other ([Determinism](ARCHITECTURE.md#determinism)). When you set a
challenge, publish your `env-root` and `statement` output next to it, and say how you built the
libraries, so that both sides see they agree before anyone proves.
[ARCHITECTURE.md](ARCHITECTURE.md#the-public-environment-root) says what a root depends on and
what recomputing it establishes.

## Failures

`verify` reads `committed.bin`, then works on both sides at once: it checks the proof while it
builds your Challenge, exports it and loads the public environment, and it waits for both. So
building the Challenge runs its code on your machine whatever the proof is worth, and a
damaged proof is reported only when that build has ended. The verdicts come in a fixed order:
the proof's first (exits 3 and 4), then a failure on your Lean side (exit 1), then the
comparison of the statements (exit 5). Only exit 0 is an acceptance.

| Exit | Output starts with | Meaning | What to do |
|---|---|---|---|
| 1 | `cannot verify:` or `error:` | Nothing was decided. A file in `public/` is missing (a Groth16 directory holds `proof.data`, a PLONK directory `proof.plonk`, not `proof.bin`), is not a regular file or is over 256 MiB; `--vkey` is not 32 bytes of hex; `--vkey` and `--checker` name different guests and the proof is for the former; your Lean project did not build or export (the tool does not let Lake fetch prebuilt builds by itself: a package that is not built yet is compiled from its sources, and what you fetched or built beforehand is used as it is; for the case that a package cannot be compiled on your machine, a line `note: …` after the error says how to get its build first, and `LAKE_NO_CACHE=false` turns this off); Lake does not build the `--challenge` file as a module of your project; a module is imported that no package declares, a library directory holds a name of Lean's own library, a dependency's repository or your project's own carries compiled files, a dependency's checkout has local changes, the lakefile and `lake-manifest.json` disagree on a dependency, Lake loads a package that the manifest does not account for (an override of the manifest among them), or a path that Lake joins into its list of library directories has a `:` in it ([What the statement is computed from](#what-the-statement-is-computed-from)); a package named with `--from-source` is not one of the workspace, or the build of such a run needs a prebuilt archive; `--theorem` is not in your Challenge (`declaration … not found`); the `--groth16` and `--plonk` flags given do not belong together; for Groth16 or PLONK, the backend could not run or does not take its key (unreadable, or another proof system's); or the `--plonk-vk` file is not the published key and neither `--plonk-test-keys` nor `--plonk-unpublished-key` accepts it ([The verifier's key](docs/wraps.md#optional-plonk-wrap)) | Fix what the message names and run again |
| 2 | `error:`, then a usage line, or `[possible values: nanoda, both]` for `--checker` | A required argument is missing or unknown, or `--checker` has an unknown value | Fix the command line |
| 3 | `REJECTED: the proof is for guest program …` | `bundle.bin` names another guest program than any `--vkey` you gave; for Groth16 or PLONK, an id you gave is one of this build's three (either guest's, or the aggregator's), and the proof verifies under another of the three | Check the id you pinned. If it is right, the proof was made by another program: reject it |
| 4 | `REJECTED: the proof is invalid:` | `proof.bin`, `bundle.bin` and `committed.bin` do not make a valid proof: a damaged or altered file, or a prover built from another Pico revision. For Groth16 or PLONK, also a proof that verifies under none of the ids you gave (the message names each id tried), unless that is exit 3. This is also the answer where none of the ids you gave is one of those three, for example the leaf program's | Have the directory sent again; check that both sides built the same commit |
| 5 | `REJECTED: the proof is valid but proves a different statement:`, or `REJECTED: the proof is valid, but it was checked by another version of the checker than this pico-lean's:` | A real proof of something else, or, with the second line, a proof of your statement that a guest of another `pico-lean` version checked. The lines that follow name each field that differs | See below |

Fields named at exit 5:

- `target`: the proof is for another theorem name.
- `statement_digest`: your Challenge states something else than the prover's did. This covers the
  theorem's type and every definition it uses, including those in local modules. Binder names do
  not count.
- `public_env_root`: the public environments differ. Compare with the prover: toolchain,
  `lake-manifest.json`, the Challenge's imports and the local modules among them, the
  `--public-module` list, the `pico-lean` commit, and how the libraries were compiled: downloaded
  or from their sources (`--from-source`), and on which platform.
- `axiom_whitelist_digest`: the prover gave the guest another list of admitted axioms than the
  three above. Reject it.
- `checker_id`, `lean_export_format`, or `committed bytes` with `undecodable`: the guest behind
  your `--vkey` and your `pico-lean` build are not of the same version. Where `checker_id` is
  the only field that differs, the first line says so, and the proof is of your theorem, your
  statement and your public environment: verify it with the `pico-lean` version it was made
  with.
