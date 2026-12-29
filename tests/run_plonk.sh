#!/usr/bin/env bash
# Slow CLI test of the PLONK wrap. With no argument, make the unsafe test SRS and disposable
# keys from it: that needs about 5 GB under TMPDIR and 82 GiB of RAM. Pass a key directory to
# exercise reuse; its manifest says whether the keys are test keys. The gnark backend is chosen
# as by pico-lean (see the README). With GROTH16_VK set to a Groth16 verifying key, also check
# that the PLONK verifier does not take it. PL_CHECKER=both runs it with the second guest (the
# same keys serve both guests). With the default guest it also proves `quick` in several parts
# and wraps the aggregator's proof under the same keys: two leaf proofs and three aggregator
# proofs more.
set -euo pipefail
umask 077
PL=${PL:-pico-lean}
quick=$(cd "$(dirname "$0")/../examples/quick" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/pico-lean-plonk.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
keys=${1:-"$tmp/keys"}
key_args=(--keys "$keys")

expect() {
    local want=$1 got=0
    shift
    "$@" > "$tmp/result" 2>&1 || got=$?
    if [[ $got != "$want" ]]; then
        cat "$tmp/result" >&2
        echo "expected exit $want, got $got for $*" >&2
        exit 1
    fi
}
# The last command's output must give this reason, not merely the expected exit code.
because() {
    grep -Fq -- "$1" "$tmp/result" || { cat "$tmp/result" >&2; echo "expected the reason: $1" >&2; exit 1; }
}

if [[ $# == 0 ]]; then
    # The test SRS for the wrap circuit's domain, by the same gnark the prover will run.
    "$PL" plonk-srs "$tmp/srs" --unsafe-test > "$tmp/srs.log" 2>&1 || { cat "$tmp/srs.log" >&2; exit 1; }
    key_args+=(--setup --srs "$tmp/srs")
fi

# The prover and verifier use separate projects. No private module in the verifier's.
mkdir "$tmp/prover" "$tmp/verifier"
cp "$quick"/{lean-toolchain,lakefile.toml,Challenge.lean,MyProof.lean} "$tmp/prover/"
cp "$quick"/{lean-toolchain,lakefile.toml,Challenge.lean} "$tmp/verifier/"
checker=${PL_CHECKER:-nanoda}
other=both; [[ $checker == both ]] && other=nanoda
ck=(--checker "$checker")
vk=$("$PL" vkey "${ck[@]}")
other_vk=$("$PL" vkey --checker "$other")
pub="$tmp/out/public"
mkdir -p "$pub"
touch "$pub/proof.bin" "$pub/bundle.bin" "$pub/proof.data"
prove=("$PL" prove "$tmp/prover/MyProof.lean" --theorem Quick.eq_chain
    --challenge "$tmp/prover/Challenge.lean" "${ck[@]}")
"${prove[@]}" --out "$tmp/out" --plonk "${key_args[@]}"
[[ $(LC_ALL=C ls -A1 "$pub") == $'committed.bin\nproof.plonk\nstatement.json' ]]
# What public/ held is not in the wrap's public/. It was no finished proof, three empty files:
# it is removed like a dry run's files, and nothing of it is kept.
[[ ! -e "$tmp/out/private/earlier" ]]
cp "$keys/vk" "$tmp/trusted-vk"
verify=("$PL" verify "$pub" --theorem Quick.eq_chain --challenge "$tmp/verifier/Challenge.lean")
verify_own=("${verify[@]}" "${ck[@]}")
verify_other=("${verify[@]}" --checker "$other")
verify=("${verify_own[@]}")
trust=(--plonk --plonk-vk "$tmp/trusted-vk")
inputs=(--vkey "$vk")

# Keys from the test SRS verify only for a verifier that says it accepts test keys. Without
# that it cannot verify (exit 1): the refusal is about its own key, not about the proof.
if grep -q '"test_only": true' "$keys/manifest.json"; then
    expect 1 "${verify[@]}" "${inputs[@]}" "${trust[@]}"
    because 'is not the verifying key published for this build'
    because '--plonk-test-keys'
    # Nor does the word for a key that is not the published one admit a test key.
    expect 1 "${verify[@]}" "${inputs[@]}" "${trust[@]}" --plonk-unpublished-key
    because 'the verdict rests on whoever vouches'
    because 'made from the unsafe test SRS'
    trust+=(--plonk-test-keys)
fi

# Check the published file alone. No prover-supplied JSON or key should decide acceptance.
echo '{}' > "$pub/inputs.json"
echo '{}' > "$pub/statement.json"
expect 0 "${verify[@]}" "${inputs[@]}" "${trust[@]}"
if [[ -n ${PICO_GNARK_IMAGE:-} ]]; then
    # The same valid proof with a missing local image must fail as a backend error.
    expect 1 env PICO_GNARK_IMAGE="sha256:$(printf '%064d' 0)" \
        "${verify[@]}" "${inputs[@]}" "${trust[@]}"
    because 'exit status: 125'
fi
# Without --plonk the directory is checked as a COMPRESS proof, and holds none.
expect 1 "${verify[@]}" "${inputs[@]}"
because 'proof.bin'
expect 4 "${verify[@]}" "${trust[@]}" --vkey "$(printf '11%.0s' {1..32})"
# The proof verified as the other guest: with that guest's id it verifies under another program's
# id, which the message names (exit 3); with its own id, --vkey and --checker disagree (exit 1).
expect 3 "${verify_other[@]}" "${trust[@]}" --vkey "$other_vk"
because "the proof verifies under the id of this build's \`--checker $checker\` guest"
expect 1 "${verify_other[@]}" "${inputs[@]}" "${trust[@]}"
because '--vkey and --checker disagree'
# The proof file is not trusted to name its program: it is checked under each id given, and
# accepted under its own.
expect 0 "${verify[@]}" "${inputs[@]}" --vkey "$other_vk" "${trust[@]}"
because "program id of the proof: $vk"

if [[ $checker == nanoda ]]; then
    # A proof made in several parts is wrapped as one run's is: gnark wraps the aggregator's
    # proof, under the same keys. Its program id is the aggregator's, and its statement carries
    # the split checker's id.
    agg_vk=$("$PL" vkey --program agg)
    statement=("$PL" statement "$tmp/verifier/Challenge.lean" --theorem Quick.eq_chain)
    one_id=$("${statement[@]}" | grep '"checker_id"')
    split_id=$("${statement[@]}" --split | grep '"checker_id"')
    [[ -n $one_id && -n $split_id && $one_id != "$split_id" ]]
    split="$tmp/split"
    spub="$split/public"
    # In two leaves, so that the wrapped proof is of an aggregator that claims several.
    "$PL" prove "$tmp/prover/MyProof.lean" --theorem Quick.eq_chain \
        --challenge "$tmp/prover/Challenge.lean" --out "$split" --split always \
        --split-cycles 100000 --plonk --keys "$keys" 2> "$tmp/split.log" \
        || { cat "$tmp/split.log" >&2; exit 1; }
    grep -q 'proving 2 leaf proof(s), then the aggregator.s over them, which gnark wraps' \
        "$tmp/split.log" || { cat "$tmp/split.log" >&2; exit 1; }
    [[ $(LC_ALL=C ls -A1 "$spub") == $'committed.bin\nproof.plonk\nstatement.json' ]]
    grep -Fq "\"vkey\": \"$agg_vk\"" "$spub/statement.json"
    verify_split=("$PL" verify "$spub" --theorem Quick.eq_chain
        --challenge "$tmp/verifier/Challenge.lean")
    # A verifier gives both program ids and need not know how the proof was made: in either
    # order, and with one given twice, each proof is accepted as what it is.
    for ids in "$vk $agg_vk" "$agg_vk $vk" "$agg_vk $vk $agg_vk"; do
        both=()
        for id in $ids; do both+=(--vkey "$id"); done
        expect 0 "${verify_split[@]}" "${both[@]}" "${trust[@]}"
        because "program id of the proof: $agg_vk"
        because "$split_id"
        expect 0 "${verify[@]}" "${both[@]}" "${trust[@]}"
        because "program id of the proof: $vk"
        because "$one_id"
    done
    # Given only the other kind's id, each is refused, and the program it is of is named.
    expect 3 "${verify_split[@]}" --vkey "$vk" "${trust[@]}"
    because "the proof verifies under the id of this build's aggregator"
    expect 3 "${verify[@]}" --vkey "$agg_vk" "${trust[@]}"
    because "the proof verifies under the id of this build's \`--checker nanoda\` guest"
    # The committed bytes of one kind beside the proof of the other: refused under every id.
    for pair in "$spub $pub" "$pub $spub"; do
        read -r proof_of committed_of <<< "$pair"
        rm -rf "$tmp/mixed"; mkdir "$tmp/mixed"
        cp "$proof_of/proof.plonk" "$committed_of/committed.bin" "$tmp/mixed/"
        expect 4 "$PL" verify "$tmp/mixed" --theorem Quick.eq_chain \
            --challenge "$tmp/verifier/Challenge.lean" --vkey "$vk" --vkey "$agg_vk" "${trust[@]}"
        because 'it verifies under none of the 2 program ids given'
        because "under $vk"
        because "under $agg_vk"
    done
    # `aggregate` makes the proof again from the stored leaf proofs, wrapped when asked: the
    # files of the run before are replaced, never mixed with this run's. The proof they held
    # is moved to a directory of its own under private/earlier/, and verifies from there.
    earlier="$split/private/earlier"
    # The kinds of the proofs kept there, by the names of their directories.
    kinds() { LC_ALL=C ls -A1 "$earlier" | sed -E 's/-[0-9]{8}T[0-9]{6}Z(-[0-9]+)?$//' | tr '\n' ' '; }
    verify_earlier() { # kind, then what `verify` is given besides
        local dir; dir=$(echo "$earlier/$1"-*); shift
        expect 0 "$PL" verify "$dir" --theorem Quick.eq_chain \
            --challenge "$tmp/verifier/Challenge.lean" --vkey "$agg_vk" "$@"
    }
    "$PL" aggregate "$split"
    [[ $(LC_ALL=C ls -A1 "$spub") == $'bundle.bin\ncommitted.bin\nproof.bin\nstatement.json' ]]
    expect 0 "${verify_split[@]}" --vkey "$vk" --vkey "$agg_vk"
    because "program id of the proof: $agg_vk"
    [[ $(kinds) == "plonk " ]]
    verify_earlier plonk "${trust[@]}"
    "$PL" aggregate "$split" --plonk --keys "$keys"
    [[ $(LC_ALL=C ls -A1 "$spub") == $'committed.bin\nproof.plonk\nstatement.json' ]]
    expect 0 "${verify_split[@]}" --vkey "$agg_vk" "${trust[@]}"
    # The default proof and the first wrap are both there, each in a directory of its own.
    [[ $(kinds) == "compress plonk " ]]
    verify_earlier compress
    verify_earlier plonk "${trust[@]}"
    # What this tool did not write refuses `aggregate` before it changes anything: the file
    # and the proof stay.
    touch "$spub/notes.txt"
    expect 1 "$PL" aggregate "$split" --plonk --keys "$keys"
    because 'holds files that are not a proof'
    [[ $(LC_ALL=C ls -A1 "$spub") == $'committed.bin\nnotes.txt\nproof.plonk\nstatement.json' ]]
    rm "$spub/notes.txt"
fi

# Another statement under the same theorem name: the verifier's own Challenge decides.
mkdir "$tmp/other"
cp "$quick"/{lean-toolchain,lakefile.toml} "$tmp/other/"
sed 's/: a = c := by/: c = a := by/' "$quick/Challenge.lean" > "$tmp/other/Challenge.lean"
if cmp -s "$quick/Challenge.lean" "$tmp/other/Challenge.lean"; then
    echo "the other Challenge is the same file" >&2
    exit 1
fi
expect 5 "$PL" verify "$pub" --theorem Quick.eq_chain --challenge "$tmp/other/Challenge.lean" \
    "${ck[@]}" "${inputs[@]}" "${trust[@]}"
# A theorem the verifier's Challenge does not state.
expect 1 "$PL" verify "$pub" --theorem Quick.other --challenge "$tmp/verifier/Challenge.lean" \
    "${ck[@]}" "${inputs[@]}" "${trust[@]}"
because 'not found'

# Neither proof system takes the other's files: a PLONK proof is not a Groth16 proof (exit 4),
# and a Groth16 verifying key is not a key the PLONK verifier can read (exit 1).
cp "$pub/proof.plonk" "$pub/proof.data"
expect 4 "${verify[@]}" "${inputs[@]}" --groth16 --groth16-vk "$tmp/trusted-vk"
rm "$pub/proof.data"
if [[ -n ${GROTH16_VK:-} ]]; then
    expect 1 "${verify[@]}" "${inputs[@]}" --plonk --plonk-vk "$GROTH16_VK" --plonk-test-keys
    because 'failed to read the verifying key'
fi
# Both keys with one mode flag is a mix, not a request for the default COMPRESS check.
expect 1 "${verify[@]}" "${inputs[@]}" --groth16 --groth16-vk "$tmp/trusted-vk" --plonk-vk "$tmp/trusted-vk"
because 'give either --groth16'

cp "$tmp/trusted-vk" "$pub/vk"
expect 1 "${verify[@]}" "${inputs[@]}" --plonk --plonk-vk "$pub/vk" --plonk-test-keys
because 'outside the proof directory'
rm "$pub/vk"
cp "$pub/committed.bin" "$tmp/original"
printf x >> "$pub/committed.bin"
expect 4 "${verify[@]}" "${inputs[@]}" "${trust[@]}"
mv "$tmp/original" "$pub/committed.bin"
cp "$pub/proof.plonk" "$tmp/original"
printf x >> "$pub/proof.plonk"
expect 4 "${verify[@]}" "${inputs[@]}" "${trust[@]}"
# One bit of the last commitment.
python3 - "$tmp/original" "$pub/proof.plonk" <<'PY'
import sys
data = bytearray(open(sys.argv[1], "rb").read())
data[-1] ^= 1
open(sys.argv[2], "wb").write(data)
PY
expect 4 "${verify[@]}" "${inputs[@]}" "${trust[@]}"
mv "$tmp/original" "$pub/proof.plonk"
expect 0 "${verify[@]}" "${inputs[@]}" "${trust[@]}"

# A pico-gnark from before the PLONK wrap is named and refused: by the verifier, and by the
# prover before it builds or proves anything.
old="$tmp/old-gnark"
printf '#!/bin/sh\necho "failed to koalabear: unknown command: capabilities"\nexit 1\n' > "$old"
chmod +x "$old"
expect 1 env -u PICO_GNARK_IMAGE PICO_GNARK_BIN="$old" "${verify[@]}" "${inputs[@]}" "${trust[@]}"
because 'cannot make the PLONK wrap'
expect 1 env -u PICO_GNARK_IMAGE PICO_GNARK_BIN="$old" \
    "${prove[@]}" --out "$tmp/out-old" --plonk --keys "$keys"
because 'cannot make the PLONK wrap'
[[ ! -e $tmp/out-old/private/export.ndjson && -z $(ls -A "$tmp/out-old/public") ]]
if [[ -n ${PICO_GNARK_IMAGE:-} ]]; then
    # Docker cannot mount a path with a colon: such an --out is refused before the build, not
    # after the proof.
    expect 1 "${prove[@]}" --out "$tmp/out:1" --plonk --keys "$keys"
    because '--out cannot be mounted'
    [[ ! -e "$tmp/out:1/private/export.ndjson" ]]
fi
echo 'PLONK CLI checks passed'
