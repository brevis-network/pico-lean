# Do I need to install Pico?

No, not to prove or verify: the Pico SDK is linked into `pico-lean`, and the guest ELFs are embedded.

You need Pico's CLI and guest toolchain only to rebuild the guest ELFs from source, for example to
confirm that the committed ELFs and their program ids match the source. There are four, in
`guest/elf/`: `pico-lean-guest.elf`, which checks a proof in one run, `pico-lean-guest-both.elf`,
the guest of `--checker both`, and the two programs of a proof made in several parts,
`pico-lean-leaf.elf` and `pico-lean-agg.elf`. They need the CLI from the Pico revision `guest/Cargo.toml` names and
its guest toolchain `pico-4e34c34`.

`cargo pico install` deletes every other Pico guest toolchain under `~/.pico/toolchains`,
whatever `RUSTUP_HOME` is. If you use other Pico versions, back that directory up first.

```sh
cargo install --locked --git https://github.com/brevis-network/pico --rev 4354494d08828fe2103bfbc769b1c9424496d213 pico-cli
cargo pico install

guest/build-elfs.sh --check        # rebuilds the four ELFs; fails if one differs from the committed file,
                                   # then runs the tests of the ELFs (a few minutes)
pico-lean vkey                     # the id of the default guest
pico-lean vkey --checker both      # of the second guest
pico-lean vkey --program leaf      # and of the other two (`--program agg`)
```

The script builds the leaf first, writes its program id into the aggregator's source
(`guest/agg/src/leaf_id.rs`; the aggregator accepts proofs of that program only), then builds the
aggregator, the single-run guest and the second guest. It asks `pico-lean vkey --elf` for the id,
so install `pico-lean` first. With `--check` it also fails if that id or `guest/Cargo.lock` is not
the committed one. In both modes it ends with `cargo test --release -p pico-lean-elf-tests`. With
`--elf`, `vkey` says on stderr which of the two embedded single-run guests the file is, if either.

The guests depend on `pico-sdk` by git revision, so the ELFs do not depend on where the checkout
lives or on the Cargo home; the second guest takes `con-ron-core` by git revision in the same way.
The committed ELFs reproduce byte for byte on Linux x86_64; a build on macOS gives different
ELFs and program ids, so check reproducibility on Linux. To use rebuilt ELFs, run the
script without `--check` and reinstall `pico-lean`.
