#!/usr/bin/env bash
# Slow CLI test. With no argument, make disposable local keys. Pass a setup directory
# to exercise reuse. The gnark backend is chosen as by pico-lean (see the README).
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
vc=$(printf '42%.0s' {1..32})
vk=$("$PL" vkey)
pub="$tmp/out/public"
mkdir -p "$pub"
touch "$pub/proof.bin" "$pub/bundle.bin"
"$PL" prove "$tmp/prover/MyProof.lean" --theorem Quick.eq_chain \
    --challenge "$tmp/prover/Challenge.lean" --verifier-challenge "$vc" \
    --out "$tmp/out" --groth16 "${key_args[@]}"
[[ $(LC_ALL=C ls -A1 "$pub") == $'committed.bin\nproof.data\nstatement.json' ]]
cp "$keys/vk" "$tmp/trusted-vk"
verify=("$PL" verify "$pub" --theorem Quick.eq_chain --challenge "$tmp/verifier/Challenge.lean")
trust=(--groth16 --groth16-vk "$tmp/trusted-vk")
inputs=(--vkey "$vk" --verifier-challenge "$vc")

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
expect 4 "${verify[@]}" "${trust[@]}" --vkey "$(printf '11%.0s' {1..32})" --verifier-challenge "$vc"
expect 5 "${verify[@]}" "${trust[@]}" --vkey "$vk" --no-verifier-challenge
cp "$tmp/trusted-vk" "$pub/vk"
expect 1 "${verify[@]}" "${inputs[@]}" --groth16 --groth16-vk "$pub/vk"
cp "$pub/committed.bin" "$tmp/original"
printf x >> "$pub/committed.bin"
expect 4 "${verify[@]}" "${inputs[@]}" "${trust[@]}"
mv "$tmp/original" "$pub/committed.bin"
printf x >> "$pub/proof.data"
expect 4 "${verify[@]}" "${inputs[@]}" "${trust[@]}"
echo 'Groth16 CLI checks passed'
