#!/usr/bin/env bash
# Regenerate the shipped example proofs: prove each example listed in proofs.tsv and replace
# examples/<example>/proof/public with the result.
#
# A shipped proof goes stale in two ways, and `cargo test` fails on both:
#   - the guest program id changes (ARCHITECTURE.md, "Changing the guest"): every proof is bound
#     to the id it was made under. Run this with a `pico-lean` that embeds the new guest;
#   - an example's inputs change: its Challenge or another .lean file beside it (the proof file
#     excepted), its lakefile, lean-toolchain or lake-manifest.json. proofs.tsv records a digest
#     of them for each proof.
#
#   examples/regen-proofs.sh [example...]     # default: every example in proofs.tsv
#
# Environment:
#   PL                the pico-lean binary [default: pico-lean on PATH]
#   PL_PROVE_ARGS     extra arguments for `prove`: "--concurrency 2" on a CPU host, "--gpu" with a
#                     CUDA build (set CUDA_VISIBLE_DEVICES and LD_LIBRARY_PATH as the README's
#                     "GPU proving" says; both are passed on)
#   PL_LAKE_PACKAGES  a directory to keep lake dependencies in, shared by the examples that pin the
#                     same ones (the EthLib examples do): about 9 GB once instead of per example
#   PL_RECHECK        if set, prove nothing: verify each shipped proof against the example as it is
#                     now and, if it verifies, record the example's inputs again. For an edit that
#                     leaves the statement and the public environment as they were, such as a comment
#
# The binary's embedded guest must be the one whose id the README states. Proofs are made one at a
# time. Each is verified, from its public/ directory alone, before it replaces the old one; a
# failure leaves the old proof in place. For an example with lake dependencies the script first
# runs `lake exe cache get` (Mathlib's prebuilt files). Time and memory: the README's "Expected
# cost" and "Memory".
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
LIST=$HERE/proofs.tsv

PL=${PL:-pico-lean}
if ! command -v "$PL" >/dev/null; then
    echo "error: cannot run \`$PL\`; install pico-lean or set PL to the binary" >&2
    exit 1
fi
# The commands below run inside each example's directory: a relative path would not survive that.
case $PL in */*) PL=$(cd "$(dirname "$PL")" && pwd)/$(basename "$PL") ;; esac
if [[ -n ${PL_LAKE_PACKAGES:-} ]]; then
    mkdir -p "$PL_LAKE_PACKAGES"
    PL_LAKE_PACKAGES=$(cd "$PL_LAKE_PACKAGES" && pwd)
fi
read -ra PROVE_ARGS <<<"${PL_PROVE_ARGS:-}"

for name in "$@"; do
    if ! cut -f1 "$LIST" | grep -xF -- "$name" >/dev/null; then
        echo "error: proofs.tsv lists no example \`$name\`" >&2
        exit 1
    fi
done

VKEY=$("$PL" vkey)
README_VKEY=$(grep -oE '^0x[0-9a-f]{64}$' "$HERE/../README.md" | head -1)
if [[ $VKEY != "$README_VKEY" ]]; then
    echo "error: $PL embeds the guest $VKEY, but README.md states $README_VKEY." >&2
    echo "Install pico-lean from this checkout, and state the new id in README.md, first." >&2
    exit 1
fi

sha256() { if command -v sha256sum >/dev/null; then sha256sum "$@"; else shasum -a 256 "$@"; fi; }

# The digest proofs.tsv records for an example: SHA-256 over the `sha256sum` lines, in byte order
# of the paths, of lean-toolchain, lakefile.toml, a lake-manifest.json that lists packages, and
# every .lean file of the example except the proof file. The unit test computes the same.
inputs_digest() { # example proof-file
    (cd "$HERE/$1" && {
        echo lean-toolchain
        if [[ -f lakefile.toml ]]; then echo lakefile.toml; fi
        if grep -q '"url"' lake-manifest.json 2>/dev/null; then echo lake-manifest.json; fi
        find . -name .lake -prune -o -type f -name '*.lean' -print | sed 's|^\./||' | grep -vxF -- "$2"
    } | LC_ALL=C sort -u | while IFS= read -r f; do sha256 "$f"; done | sha256 | cut -d' ' -f1)
}

record_inputs() { # example digest
    local tmp
    tmp=$(mktemp "$LIST.XXXXXX")
    awk -F'\t' -v OFS='\t' -v ex="$1" -v d="$2" '$1 == ex { $6 = d } { print }' "$LIST" >"$tmp"
    chmod 644 "$tmp"
    mv "$tmp" "$LIST"
}

while IFS=$'\t' read -r -u 3 example theorem challenge proof vc _; do
    [[ -z $example || $example == \#* ]] && continue
    if [[ $# -gt 0 ]] && ! printf '%s\n' "$@" | grep -xF -- "$example" >/dev/null; then continue; fi
    dest=$HERE/$example/proof/public
    if grep -q '"url"' "$HERE/$example/lake-manifest.json" 2>/dev/null; then
        echo "== $example: fetching lake dependencies ($(date -u +%FT%TZ))"
        if [[ -n ${PL_LAKE_PACKAGES:-} && ! -e $HERE/$example/.lake/packages ]]; then
            mkdir -p "$HERE/$example/.lake"
            ln -sfn "$PL_LAKE_PACKAGES" "$HERE/$example/.lake/packages"
        fi
        # `cache get` opens thousands of files at once.
        (cd "$HERE/$example" && { ulimit -n 65536 2>/dev/null || true; } && lake exe cache get)
    fi
    if [[ -n ${PL_RECHECK:-} ]]; then
        echo "== $example: verifying the shipped proof of $theorem ($(date -u +%FT%TZ))"
        (cd "$HERE/$example" && "$PL" verify "$dest" --theorem "$theorem" \
            --challenge "$challenge" --verifier-challenge "$vc" --vkey "$VKEY") | tail -1
        record_inputs "$example" "$(inputs_digest "$example" "$proof")"
        continue
    fi
    work=$(mktemp -d "${TMPDIR:-/tmp}/pico-lean-regen.XXXXXXXX")
    echo "== $example: proving $theorem ($(date -u +%FT%TZ))"
    (cd "$HERE/$example" && "$PL" prove "$proof" --theorem "$theorem" --challenge "$challenge" \
        --verifier-challenge "$vc" --out "$work/out" ${PROVE_ARGS[@]+"${PROVE_ARGS[@]}"})
    (cd "$HERE/$example" && "$PL" verify "$work/out/public" --theorem "$theorem" \
        --challenge "$challenge" --verifier-challenge "$vc" --vkey "$VKEY") >"$work/verify.out"
    tail -1 "$work/verify.out"
    rm -rf "$dest"
    mkdir -p "$dest"
    cp "$work/out/public/"{proof.bin,bundle.bin,committed.bin,statement.json} "$dest/"
    rm -rf "$work"
    record_inputs "$example" "$(inputs_digest "$example" "$proof")"
    echo "== $example: wrote examples/$example/proof/public ($(date -u +%FT%TZ))"
done 3<"$LIST"

echo "guest program id of these proofs: $VKEY"
