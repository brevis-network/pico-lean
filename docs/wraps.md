# Outer proofs: Groth16 and PLONK

## Optional Groth16 wrap

Only `--groth16`, `--plonk` and `plonk-srs` run [gnark](https://github.com/brevis-network/pico/tree/c474143606632010862870375b699f4cd9fb3bb6/gnark), from the pinned Pico revision.
The default commands require no Go installation, Docker daemon, image or Groth16 keys. A CPU build can run the whole flow.
The CLI selects one Pico v3.3 entry point before proving. The default calls
`Prover::prove_to` with `Phase::Compress`. With `--groth16`, `Prover::prove_evm` takes the
same guest input and produces the wrap bundle in one run. No separate COMPRESS proof or
on-chain transaction is needed.

By default `--groth16` needs only Go 1.24 or later, a C compiler and the Rust toolchain
(rustup). pico-lean then uses `pico-gnark` from `PATH` or, failing that, builds it once from the
Pico source Cargo fetched for it (the `gnark/` directory and its field library of the pinned Pico
revision, the same revision as the linked prover). A `pico-gnark` on `PATH` is trusted and used
as is, whatever revision it was built from. The first `--groth16` run takes about a minute longer
and may download Go modules and crates. The build is cached under the pico-lean cache dir
(`$PICO_LEAN_CACHE`, else `$XDG_CACHE_HOME/pico-lean` or `~/.cache/pico-lean`) in `gnark/`, one
directory per source hash, with its log. A Pico bump builds again. pico-lean refuses to build from
a source directory owned by another user or writable by everyone.

To choose the backend yourself, set exactly one of these. Docker is never chosen otherwise.

- `PICO_GNARK_BIN`: a built `pico-gnark`. Build it from a Pico checkout at the pinned revision:

  ```sh
  git clone https://github.com/brevis-network/pico pico-gnark-src && cd pico-gnark-src
  git checkout c474143606632010862870375b699f4cd9fb3bb6
  cargo build --release --locked -p field-ffi
  (cd gnark && CGO_LDFLAGS="-L$(pwd)/../target/release" go build -o ../target/release/pico-gnark ./sdk/main)
  export PICO_GNARK_BIN="$(pwd)/target/release/pico-gnark"
  ```

  pico-lean finds a `libfield_ffi` placed next to the binary. Otherwise keep it on the loader path.
- `PICO_GNARK_IMAGE`: a trusted image built from that checkout's
  [`gnark/Dockerfile`](https://github.com/brevis-network/pico/blob/c474143606632010862870375b699f4cd9fb3bb6/gnark/Dockerfile),
  for example with `docker build -f gnark/Dockerfile -t pico-gnark .` from the root of the Pico
  checkout cloned above (`pico-gnark-src`, at the pinned revision) and then
  `PICO_GNARK_IMAGE=pico-gnark`. pico-lean never pulls: build or `docker pull` the image yourself
  first (pin a registry image by digest). The container
  runs without networking and mounts work files plus, for proving, the key directory. Two
  exceptions: `plonk-srs` has the network, to download the Ignition SRS, and a PLONK `--setup`
  also mounts the SRS directory, read-only.

The backend handles private witness data. Use a dedicated key directory. No mode downloads keys
or runs setup implicitly.

With the second guest, pass `--checker both` to `prove` and `verify` as for COMPRESS, and pin
`pico-lean vkey --checker both`. The keys belong to the circuit, not to the guest: one key
directory serves both guests.

For a local test in `examples/quick`, use a new key directory outside `public/`.
The setup writes `pk`, `vk`, `ccs`, `manifest.json` and the Solidity verifier. Omit
`--setup` on subsequent proofs to reuse these files for the same circuit and whitelist.
On reuse, the CLI checks the manifest's `vk_root` against Pico's shipped whitelist before
proving. gnark also checks the circuit digest. A matching guest id alone is insufficient
when moving between Pico revisions.

```sh
VK=$(pico-lean vkey)
KEYS="$PWD/out-test-keys"
pico-lean prove MyProof.lean --challenge Challenge.lean --theorem Quick.eq_chain \
  --out out --groth16 --keys "$KEYS" --setup
pico-lean verify out/public --challenge Challenge.lean --theorem Quick.eq_chain \
  --vkey "$VK" --groth16 --groth16-vk "$KEYS/vk"
```

**Local setup is for tests only.** A party that controls setup can forge proofs. For a real
deployment the verifier must independently obtain the trusted Groth16 verifying key for
the agreed circuit and whitelist from a reviewed multi-party setup. This project supplies
no production keys. Keep `--vkey` (the guest program id) pinned independently as well.

Send only `public/`, containing `proof.data`, `committed.bin` and the informational
`statement.json`. Pico writes the wrap's input, the wrap circuit and its witness, into
`private/release/`; gnark runs on a copy of it in a temporary directory under `private/`, and
its proving log stays there. The witness is the proof the wrap hides. It is kept until the
wrapped proof is in `public/` and removed then. If the gnark step fails it stays, and the same
command, run again, wraps it without proving again (a `--setup` that failed before it wrote a
key leaves no key directory behind, so the command can be repeated as it is). The kept input
serves either wrap: a run whose PLONK prover was killed for want of memory can be run again
with `--groth16` and Groth16 keys. The verifier constructs its own gnark inputs from the pinned guest
id and committed bytes, verifies the proof, then checks those bytes against its own Lean
statement. No mode falls back to another.

**Each wrap takes the place of what `public/` holds.** A wrap is a run of `prove`, or of
`aggregate`, like any other: its three files become `public/`. A proof that is there when the
run starts is not deleted. Once the run's first checks have passed, it is moved to a
directory of its own under `out/private/earlier/`, named for its kind and the time it is
moved: `compress-20261226T101530Z` for the default proof, `groth16-...` or `plonk-...` for a
wrap. One line says so and names the directory. So the default proof, a Groth16 wrap and a
PLONK wrap of one statement come from one `--out`, made one after the other: the last one is
in `public/`, the others under `private/earlier/`, each in a directory that holds the public
files of its run. `pico-lean` neither replaces nor removes them: delete the ones you no longer
need. Copy such a directory to hand it over; `verify` takes it where it is:

```sh
pico-lean verify out/private/earlier/compress-20261226T101530Z --challenge Challenge.lean \
  --theorem Quick.eq_chain --vkey "$VK"
```

The default proof gives no zero-knowledge guarantee there either: send it only where you
would send a default proof. A run that is refused at its start moves nothing: for its keys,
its SRS, a gnark backend that is not found, or with `PICO_GNARK_IMAGE` a directory that Docker
does not mount for the colon in its path. A Groth16 wrap runs its backend for the first time
at the gnark step. A backend that is found but does not run, an image that is not there or a
Docker daemon that does not run fails it there, after the earlier proof is moved and the new
one is made, and the wrap's input is kept as described above. A PLONK wrap asks its backend
at the start as well ([below](#optional-plonk-wrap)), and is refused there if the backend
does not run.

**Each wrap proves again.** `prove --groth16` and `prove --plonk` run the guest and prove it
through Pico's wrap; they do not start from a default proof that `public/` holds.
`aggregate --groth16` and `aggregate --plonk` prove the aggregator again, over the stored leaf
proofs: no leaf is proved again. Only the gnark step is ever repeated alone: after one that
failed, from the input that was kept (above).

The slow test uses separate prover and verifier projects. It creates disposable keys by
default or reuses the key directory passed as its first argument. To test Docker from the
repository root with the local image built above, unset `PICO_GNARK_BIN` and run

```sh
PICO_GNARK_IMAGE=pico-gnark tests/run_groth16.sh
```

The test checks valid and tampered proofs. In Docker mode it also checks that the CLI
exits with code 1 if the image is missing, even for a valid proof. Set `PL` to the path
of the `pico-lean` binary if it is outside `PATH`.

## Optional PLONK wrap

`--plonk` runs the same wrap circuit through gnark's PLONK (KZG, BN254) instead of Groth16.
The gnark backend is chosen as for the [Groth16 wrap](#optional-groth16-wrap), and the staging
and the verifier's inputs are the same; `--groth16` and `--plonk` exclude each other, on both
sides. Before it proves or verifies, pico-lean asks the backend whether it has the PLONK wrap
with its zero-knowledge option (`pico-gnark -cmd capabilities`) and stops if it does not: a
`pico-gnark` found on `PATH`, or one you set, may be older than the pinned Pico.

What differs from the Groth16 wrap is where the keys come from:

- **No setup of its own.** A Groth16 key needs a trusted setup for this one circuit, and this
  project has none. A PLONK key is computed from the circuit and a public structured reference
  string, here that of the AZTEC Ignition ceremony (2019, 176 participants). The setup samples
  nothing, so it gives everyone the same keys, and a verifier can recompute the verifying key
  instead of trusting whoever sends it.
- **Soundness rests on the ceremony** having had one honest participant, and on BN254 as with
  Groth16: about 100 bits, not post-quantum.

Both wraps are meant to hide your proof; what that rests on for PLONK is in
[Security and limitations](security-and-limitations.md#security-and-limitations).

**The SRS**, once per machine:

```sh
pico-lean plonk-srs "$HOME/pico-plonk-srs"
```

It downloads the first seven files of the ceremony's sealed transcript (2.3 GB), refuses anything
but the pinned files, and writes an SRS of 2.1 GB; the downloads under `transcripts/` can be
deleted afterwards. What that establishes, and what it does not, is in
[Pico's gnark README](https://github.com/brevis-network/pico/tree/c474143606632010862870375b699f4cd9fb3bb6/gnark#the-ignition-srs). Keep the directory writable by you alone:
pico-lean refuses one owned by another user or writable by everyone.

**Prove and verify**, in `examples/quick`:

```sh
VK=$(pico-lean vkey)
KEYS="$PWD/out-plonk-keys"
pico-lean prove MyProof.lean --challenge Challenge.lean --theorem Quick.eq_chain \
  --out out --plonk --keys "$KEYS" --setup --srs "$HOME/pico-plonk-srs"
pico-lean verify out/public --challenge Challenge.lean --theorem Quick.eq_chain \
  --vkey "$VK" --plonk --plonk-vk "$KEYS/vk"
```

`--setup` writes `pk`, `vk`, `ccs` and `manifest.json` into a new `--keys` directory; omit it
(and `--srs`) afterwards. The wrap circuit is the same for every program under one Pico
whitelist, so one key directory serves every theorem. On reuse the CLI checks, before proving,
that the manifest is a PLONK one for Pico's shipped whitelist; gnark then holds the circuit, the
key files and their SRS to the manifest.

Send only `public/`: `proof.plonk`, `committed.bin` and the informational `statement.json`.

`--plonk` wraps a proof made in one run, of either guest: with `--checker both` the commands are
the same, with that guest's `--vkey` and `--checker both` on both sides, and one key directory
serves both guests. A proof that takes several parts is wrapped as well, with either wrap: gnark
wraps the aggregator's proof, under the same keys, and `aggregate` takes `--groth16` or
`--plonk` with `--keys` as `prove` does. (`--checker both` has no leaf program: its wrap is of
one run.) The wrap circuit is the same for every program and pins the whitelist root, and the
two public inputs of a wrapped split are the aggregator's program id and the digest of the
bytes it committed, so the keys of one setup serve both kinds of proof.

`verify --groth16` and `verify --plonk` take every `--vkey` given, as `verify` does for a
COMPRESS proof: the wrapped proof is checked under each id in turn, and accepted under the one
it verifies under. Give the single-run guest's id and the aggregator's, and you need not know
whether the proof was made in one run or in several parts.

**Keys of another Pico revision.** A key directory is for one whitelist root, and the root
changes with the pinned Pico revision. With keys set up under another revision, `prove` stops
before anything is proved (`... keys target a different Pico whitelist. Use --keys for this
Pico revision`): set the keys up again with this build (`--setup` into a new `--keys`
directory, for PLONK from the same SRS directory), and give the verifier the new `vk`. A proof
wrapped under the old keys does not verify under the new `vk`, nor the other way round.

**The verifier's key.** `--plonk-vk` must come from outside the proof directory. Since the
setup is deterministic, the verifier can make it: run one `--plonk --setup` proof (of `quick`,
say) from their own SRS directory and use the `vk` it writes. For the pinned Pico's whitelist
and the Ignition SRS, the three key files have these SHA-256, which `manifest.json` records
(with `circuit_sha256` `01902e66194c3263ad536a28ea71b232c1259b9bd234691e44676ae23efea451`):

```
vk   a4b6057c0893effb143962869da3941dcf0d1c4a781d66a1fb7b3b1037728bdc
pk   517113b2b1324909937764511f81dae02dbccd2f645ae55b8a4b625071e768f7
ccs  0e70045852094f8418e347bae2fcbb84d879ef81fb46bf86d8fc1c98e650a67c
```

`verify --plonk` holds the `--plonk-vk` file to the first of them. A key made from the same SRS
for another circuit passes for a PLONK key, and a proof under it says nothing about the guest;
only the hash tells the two apart. A file with another hash is refused (exit 1), unless you give
one of two options. `--plonk-unpublished-key` accepts such a key, for instance one for a
whitelist of your own, and every run with a key that is not the published one then says so, and
that the verdict rests on whoever vouches for it. `--plonk-test-keys` is for test keys (below); it
switches the comparison off whatever the key is, and every run warns that anyone can forge proofs
for a test key.

`pk` and `ccs` of a key directory taken from someone else are compared with the values above by
hand, or the directory is made again. Keep `--vkey` (the guest program id) pinned independently
as well.

**Test keys.** `pico-lean plonk-srs DIR --unsafe-test` makes an SRS whose secret is public,
without network. Keys set up from it are marked `test_only` in their manifest, anyone can forge
proofs for them, and `verify` does not take their verifying key (exit 1) unless it is given
`--plonk-test-keys`, which it then says on every run. `tests/run_plonk.sh` is the slow test on
such keys (it needs about 5 GB under `TMPDIR` and 82 GiB of RAM); pass it an existing key
directory to exercise reuse. Like the Groth16 test it runs with the Docker backend when
`PICO_GNARK_IMAGE` is set, and then also checks that a missing image is exit 1.

**Cost**, beside the Pico proof through wrap, on a 192-core EPYC 9R14 (the first two rows at 96
threads, the others at 64):

| | Groth16 | PLONK |
|---|---|---|
| gnark's prover alone | 9 s, 12 GiB | 85 s, 55 to 69 GiB |
| the whole gnark run | 1 min | 2 min 17 s |
| keys on disk | 2.3 GB | 2.8 GB |
| SRS, once | none | Ignition: about 10 min, 16 GiB. Test SRS: 1.5 min, 15 GiB |
| setup, once | 6 min, 14 GiB (with one trial proof) | 3 min, 32 GiB |
| proof | 937 bytes | 610 bytes |
| verify (gnark) | milliseconds | milliseconds |

gnark's PLONK prover runs after the Pico proof, in a process of its own, and is usually the
peak of the run: on a CPU proof of `quick` the two processes held 67 to 82 GiB together at
that point (gnark 55 to 69 GiB, the most in a run that also made the keys, and pico-lean
13 GiB), and a GPU proof needs far less of the host until then. `prove` warns when the host has
less than 82 GiB of RAM.

The circuit has 32,300,279 PLONK constraints, 96.3% of the 2^25 domain the SRS is built for.
A wrap circuit that grows by 3.9% needs a 2^26 domain, an SRS for it, and about twice the
time and memory.
