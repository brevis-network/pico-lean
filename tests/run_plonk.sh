#!/usr/bin/env bash
# Slow CLI test of the PLONK wrap. With no argument, make the unsafe test SRS and disposable
# keys from it: that needs about 5 GB under TMPDIR and 82 GiB of RAM. Pass a key directory to
# exercise reuse; its manifest says whether the keys are test keys. The gnark backend is chosen
# as by pico-lean (see the README). With GROTH16_VK set to a Groth16 verifying key, also check
# that the PLONK verifier does not take it. PL_CHECKER=both runs it with the second guest (the
# same keys serve both guests).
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
    because 'unsafe test SRS'
    because '--plonk-test-keys'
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
# The proof file names no program, so it is checked under exactly one id.
expect 1 "${verify[@]}" "${inputs[@]}" --vkey "$other_vk" "${trust[@]}"
because '--plonk takes exactly one --vkey'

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
# A proof that takes several parts is not wrapped: refused before any proof is made, as
# --groth16 is.
expect 1 "$PL" prove "$tmp/prover/MyProof.lean" --theorem Quick.eq_chain \
    --challenge "$tmp/prover/Challenge.lean" --out "$tmp/out-split" --split always \
    --plonk --keys "$keys"
because '--plonk cannot wrap a proof made in several parts'
[[ -z $(ls -A "$tmp/out-split/public") ]]
if [[ -n ${PICO_GNARK_IMAGE:-} ]]; then
    # Docker cannot mount a path with a colon: such an --out is refused before the build, not
    # after the proof.
    expect 1 "${prove[@]}" --out "$tmp/out:1" --plonk --keys "$keys"
    because '--out cannot be mounted'
    [[ ! -e "$tmp/out:1/private/export.ndjson" ]]
fi
echo 'PLONK CLI checks passed'
