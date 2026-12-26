#!/usr/bin/env bash
# Slow CLI test. With no argument, make disposable local keys. Pass a setup directory
# to exercise reuse. The gnark backend is chosen as by pico-lean (see the README).
# PL_CHECKER=both runs it with the second guest (the same keys serve both guests). With the
# default guest it also proves `quick` in several parts and wraps the aggregator's proof under
# the same keys: two leaf proofs and three aggregator proofs more.
set -euo pipefail
umask 077
PL=${PL:-pico-lean}
quick=$(cd "$(dirname "$0")/../examples/quick" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/pico-lean-groth16.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
keys=${1:-"$tmp/keys"}
key_args=(--keys "$keys")
if [[ $# == 0 ]]; then key_args+=(--setup); fi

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
touch "$pub/proof.bin" "$pub/bundle.bin"
"$PL" prove "$tmp/prover/MyProof.lean" --theorem Quick.eq_chain \
    --challenge "$tmp/prover/Challenge.lean" \
    --out "$tmp/out" --groth16 "${key_args[@]}" "${ck[@]}"
[[ $(LC_ALL=C ls -A1 "$pub") == $'committed.bin\nproof.data\nstatement.json' ]]
# What public/ held is not in the wrap's public/. It was no finished proof, two empty files:
# it is removed like a dry run's files, and nothing of it is kept.
[[ ! -e "$tmp/out/private/earlier" ]]
cp "$keys/vk" "$tmp/trusted-vk"
verify=("$PL" verify "$pub" --theorem Quick.eq_chain --challenge "$tmp/verifier/Challenge.lean")
verify_own=("${verify[@]}" "${ck[@]}")
verify_other=("${verify[@]}" --checker "$other")
verify=("${verify_own[@]}")
trust=(--groth16 --groth16-vk "$tmp/trusted-vk")
inputs=(--vkey "$vk")

# The last command's output must give this reason, not merely the expected exit code.
because() {
    grep -Fq -- "$1" "$tmp/result" || { cat "$tmp/result" >&2; echo "expected the reason: $1" >&2; exit 1; }
}

# Check the published file alone. No prover-supplied JSON or key should decide acceptance.
echo '{}' > "$pub/inputs.json"
echo '{}' > "$pub/statement.json"
expect 0 "${verify[@]}" "${inputs[@]}" "${trust[@]}"
if [[ -n ${PICO_GNARK_IMAGE:-} ]]; then
    # The same valid proof with a missing local image must fail as a backend error.
    expect 1 env PICO_GNARK_IMAGE="sha256:$(printf '%064d' 0)" \
        "${verify[@]}" "${inputs[@]}" "${trust[@]}"
    grep -Fq '(exit code 125)' "$tmp/result" || { cat "$tmp/result" >&2; exit 1; }
fi
expect 1 "${verify[@]}" "${inputs[@]}"
expect 4 "${verify[@]}" "${trust[@]}" --vkey "$(printf '11%.0s' {1..32})"
# The proof verified as the other guest: with that guest's id it verifies under another program's
# id, which the message names (exit 3); with its own id, --vkey and --checker disagree (exit 1).
expect 3 "${verify_other[@]}" "${trust[@]}" --vkey "$other_vk"
grep -Fq "the proof verifies under the id of this build's \`--checker $checker\` guest" "$tmp/result" \
    || { cat "$tmp/result" >&2; exit 1; }
expect 1 "${verify_other[@]}" "${inputs[@]}" "${trust[@]}"
grep -Fq -- '--vkey and --checker disagree' "$tmp/result" || { cat "$tmp/result" >&2; exit 1; }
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
        --split-cycles 100000 --groth16 --keys "$keys" 2> "$tmp/split.log" \
        || { cat "$tmp/split.log" >&2; exit 1; }
    grep -q 'proving 2 leaf proof(s), then the aggregator.s over them, which gnark wraps' \
        "$tmp/split.log" || { cat "$tmp/split.log" >&2; exit 1; }
    [[ $(LC_ALL=C ls -A1 "$spub") == $'committed.bin\nproof.data\nstatement.json' ]]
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
        cp "$proof_of/proof.data" "$committed_of/committed.bin" "$tmp/mixed/"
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
    "$PL" aggregate "$split" 2> "$tmp/agg.log"
    grep -Fq "earlier proof: \`$spub\` held a Groth16 proof (proof.data, committed.bin, statement.json)" \
        "$tmp/agg.log" || { cat "$tmp/agg.log" >&2; exit 1; }
    [[ $(LC_ALL=C ls -A1 "$spub") == $'bundle.bin\ncommitted.bin\nproof.bin\nstatement.json' ]]
    expect 0 "${verify_split[@]}" --vkey "$vk" --vkey "$agg_vk"
    because "program id of the proof: $agg_vk"
    [[ $(kinds) == "groth16 " ]]
    verify_earlier groth16 "${trust[@]}"
    "$PL" aggregate "$split" --groth16 --keys "$keys"
    [[ $(LC_ALL=C ls -A1 "$spub") == $'committed.bin\nproof.data\nstatement.json' ]]
    expect 0 "${verify_split[@]}" --vkey "$agg_vk" "${trust[@]}"
    # The default proof and the first wrap are both there, each in a directory of its own.
    [[ $(kinds) == "compress groth16 " ]]
    [[ $(LC_ALL=C ls -A1 "$earlier"/compress-*) == $'bundle.bin\ncommitted.bin\nproof.bin\nstatement.json' ]]
    verify_earlier compress
    verify_earlier groth16 "${trust[@]}"
    # What this tool did not write refuses `aggregate` before it changes anything: the file
    # and the proof stay.
    touch "$spub/notes.txt"
    expect 1 "$PL" aggregate "$split" --groth16 --keys "$keys"
    because 'holds files that are not a proof'
    [[ $(LC_ALL=C ls -A1 "$spub") == $'committed.bin\nnotes.txt\nproof.data\nstatement.json' ]]
    rm "$spub/notes.txt"
    # So does a wrap whose keys are not there.
    expect 1 "$PL" aggregate "$split" --groth16 --keys "$tmp/no-such-keys"
    because 'missing pk in --keys'
    expect 0 "${verify_split[@]}" --vkey "$agg_vk" "${trust[@]}"
fi

cp "$tmp/trusted-vk" "$pub/vk"
expect 1 "${verify[@]}" "${inputs[@]}" --groth16 --groth16-vk "$pub/vk"
cp "$pub/committed.bin" "$tmp/original"
printf x >> "$pub/committed.bin"
expect 4 "${verify[@]}" "${inputs[@]}" "${trust[@]}"
mv "$tmp/original" "$pub/committed.bin"
printf x >> "$pub/proof.data"
expect 4 "${verify[@]}" "${inputs[@]}" "${trust[@]}"
if [[ -n ${PICO_GNARK_IMAGE:-} ]]; then
    # Docker cannot mount a path with a colon: such an --out is refused before the build, not
    # after the proof.
    expect 1 "$PL" prove "$tmp/prover/MyProof.lean" --theorem Quick.eq_chain \
        --challenge "$tmp/prover/Challenge.lean" \
        --out "$tmp/out:1" --groth16 --keys "$keys" "${ck[@]}"
    grep -Fq -- '--out cannot be mounted' "$tmp/result" || { cat "$tmp/result" >&2; exit 1; }
    [[ ! -e "$tmp/out:1/private/export.ndjson" ]]
fi
echo 'Groth16 CLI checks passed'
