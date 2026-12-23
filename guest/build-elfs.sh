#!/usr/bin/env bash
# Build the four guest ELFs from source into guest/elf/, in the order the programs need: the
# leaf first, then the aggregator, whose source holds the leaf's program id
# (agg/src/leaf_id.rs), then the single-run guest and the second guest (`--checker both`). Then
# run the tests of the ELFs just built (guest/elf-tests): a rebuild is not done until they pass.
#
#   guest/build-elfs.sh           build; agg/src/leaf_id.rs is written from the leaf ELF
#   guest/build-elfs.sh --check   build, and fail if an ELF, the leaf id or the lock file
#                                 differs from what is committed (HEAD)
#
# Needs the Pico CLI and the guest toolchain of the pinned revision (README, "Do I need to
# install Pico?"), and a command that prints the program id of an ELF: `pico-lean vkey --elf`,
# or the one named in PICO_LEAN_VKEY. The ELFs reproduce byte for byte on Linux x86_64.
set -euo pipefail
cd "$(dirname "$0")"

check=false
case "${1:-}" in
  "") ;;
  --check) check=true ;;
  *) echo "usage: $0 [--check]" >&2; exit 2 ;;
esac
read -r -a vkey <<<"${PICO_LEAN_VKEY:-pico-lean vkey --elf}"

# The leaf.
cargo pico build --path leaf --output-directory ../elf --elf-name pico-lean-leaf.elf

# Its program id, into the aggregator's source: eight words, each eight hex digits of the id.
id=$("${vkey[@]}" elf/pico-lean-leaf.elf)
if [[ ! $id =~ ^0x[0-9a-f]{64}$ ]]; then
  echo "unexpected program id for the leaf: '$id'" >&2
  exit 1
fi
words=$(echo "${id#0x}" | fold -w 8 | sed 's/^/0x/' | paste -sd ' ' - | sed 's/ /, /g')
cat >agg/src/leaf_id.rs <<EOF
/// The program id of the leaf (\`guest/elf/pico-lean-leaf.elf\`): the eight words of the id
/// \`pico-lean vkey\` prints for it, in order, each word eight hex digits. \`guest/build-elfs.sh\`
/// writes this file from the leaf ELF before it builds the aggregator, and a test holds it to
/// the committed leaf ELF.
pub const LEAF_ID: [u32; 8] = [
    $words,
];
EOF

# The aggregator, then the single-run guest and the second guest.
cargo pico build --path agg --output-directory ../elf --elf-name pico-lean-agg.elf
cargo pico build --path . --output-directory elf --elf-name pico-lean-guest.elf
cargo pico build --path both --output-directory ../elf --elf-name pico-lean-guest-both.elf

for elf in pico-lean-guest.elf pico-lean-guest-both.elf pico-lean-leaf.elf pico-lean-agg.elf; do
  echo "$("${vkey[@]}" "elf/$elf")  $elf  sha256 $(sha256sum "elf/$elf" | cut -d' ' -f1)"
done

if $check; then
  # Against the commit, not the index: a staged file is not a committed one.
  if ! git diff --exit-code --stat HEAD -- elf agg/src/leaf_id.rs Cargo.lock; then
    echo "the build differs from what is committed (see above)" >&2
    exit 1
  fi
  if [[ -n $(git status --porcelain -- elf/pico-lean-guest.elf elf/pico-lean-guest-both.elf elf/pico-lean-leaf.elf elf/pico-lean-agg.elf agg/src/leaf_id.rs Cargo.lock) ]]; then
    echo "an ELF, the leaf id or the lock file is not committed" >&2
    exit 1
  fi
  echo "the four ELFs, the leaf id and the lock file are the committed ones"
fi

# The tests of the single-run, leaf and aggregator ELFs (the second guest has its own, in
# guest/conron). Two of them are the condition for an aggregator id to be used: each
# ELF commits and halts only through the SDK's halt (so a run that commits its output has also
# committed a digest of its claims), and the digest the aggregator ELF commits in the emulator
# is the fold of the leaf ELF's own runs (so that digest holds the claims).
(cd .. && cargo test --release -p pico-lean-elf-tests)
echo "the tests of the three ELFs pass"
