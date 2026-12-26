#!/usr/bin/env bash
# Hold the statement and the root of the public environment to the sources: they are computed
# from the compiled modules Lake itself uses for the Challenge and for what it imports, and
# from no other compiled file of the workspace, and a workspace in which those are not what
# the pinned sources compile to is refused where that can be seen. The packages are those of
# tests/fixtures/lean/Environment; each case is built in a directory of its own under the
# scratch directory. One case runs a dry run of `prove`; no proof is made.
#
#   <case> <ok|DIFFERS> expected=<...> observed=<...>
#
# `project` imports `Lib.Defs`, which the package `library` has, with `def secret : Nat := 1`.
# The cases put a compiled `Lib.Defs` with another value where a search by module name finds
# it (`shadowing` is a package without that module), leave one behind, or change what the
# dependency itself has.
#
# Observed is `honest` when the root and the statement are those of the project with `library`
# as its sources have it, `planted` when they are those of the other value, `other` for any
# other, `refuse:<why>` when the run ended with the refusal named, and `ERROR` for anything
# else; two rows add a word for what else they look at. Four rows expect `planted`, and say
# why below: two show the state a case starts from, and `forged-in-place` and
# `prebuilt-archive` show what Lake itself takes, which is what `--from-source` is for. Exit
# status 1 if any row differs from its expectation or no row ran.
#
# Needs `lake`, `git`, `curl` and `tar` on PATH beside the pico-lean binary.
#
# Environment:
#   PL  pico-lean binary                      (default: pico-lean on PATH)
#   W   scratch directory for the cases, their logs and the cache of the public environments
#       (default: a temporary directory, removed at the end unless a row differs: then it is
#       kept, for the logs of the cases)
#   EACH_CASE_ITS_CACHE  set: every case has a cache of the public environments of its own
#       (default: the cases share one, which a changed compiled file must not be served from)
# Usage: run_environment.sh [case-regex]
set -uo pipefail
PL=${PL:-pico-lean}
ONLY=${1:-.}
HERE=$(cd "$(dirname "$0")" && pwd)
F=$HERE/fixtures/lean/Environment
# Both are used from inside the cases' directories: absolute from here on.
[[ $PL == */* ]] && PL=$(cd "$(dirname "$PL")" && pwd)/$(basename "$PL")
KEEP=1
if [[ -z ${W:-} ]]; then
  W=$(mktemp -d "${TMPDIR:-/tmp}/pico-lean-environment.XXXXXXXX")
  KEEP=0
  trap 'if [[ $KEEP == 0 ]]; then rm -rf "$W"; else echo "the logs of this run are kept in $W" >&2; fi' EXIT
fi
mkdir -p "$W"
W=$(cd "$W" && pwd)
LIB=.lake/build/lib/lean

fails=0; rows=0
row() { # case expected observed
  local verdict=ok
  [[ $2 == "$3" ]] || { verdict=DIFFERS; fails=$((fails + 1)); KEEP=1; }
  rows=$((rows + 1))
  printf '%-34s %-7s expected=%-30s observed=%s\n' "$1" "$verdict" "$2" "$3"
}
want() { [[ $1 =~ $ONLY ]]; }
stop() { KEEP=1; echo "$1" >&2; exit 1; }

# The cache of a case: the one all cases share, or its own.
cache_of() { if [[ -n ${EACH_CASE_ITS_CACHE:-} ]]; then echo "$W/cache-$1"; else echo "$W/cache"; fi; }
# run <case> <dir> <pico-lean arguments...>: in <dir>, what it prints; its other output is
# added to the case's log.
run() {
  local name=$1 dir=$2; shift 2
  (cd "$dir" && PICO_LEAN_CACHE=$(cache_of "$name") "$PL" "$@" 2>>"$W/$name.log")
}
root_of() { run "$@" | grep -oE '^0x[0-9a-f]{64}$'; }
digest_in() { grep -oE '"statement_digest": "0x[0-9a-f]{64}"' | grep -oE '0x[0-9a-f]{64}'; }
digest_of() { run "$@" | digest_in; }
# values <case> <dir> <challenge> <theorem> [options...]: the root of the Challenge's public
# environment and the statement digest of the theorem, as `<root> <digest>`.
values() {
  local name=$1 dir=$2 challenge=$3 theorem=$4; shift 4
  : > "$W/$name.log"
  echo "$(root_of "$name" "$dir" env-root "$@" "$challenge")" \
    "$(digest_of "$name" "$dir" statement "$@" "$challenge" --theorem "$theorem")"
}
# The refusal the log of a case holds.
refusal_in() {
  if grep -qF 'carries compiled files in its repository' "$1"; then echo refuse:compiled-in-repository
  elif grep -qF 'has local changes: ' "$1"; then echo refuse:local-changes
  elif grep -qF 'is imported, and Lake names no compiled file for it' "$1"; then echo refuse:undeclared-module
  elif grep -qF "of the toolchain's own library" "$1"; then echo refuse:toolchain-name
  elif grep -qF -- '--from-source: `lake clean' "$1"; then echo refuse:no-such-package
  else echo ERROR; fi
}
# whose <case> <observed values> <honest values> <planted values>
whose() {
  if [[ -z ${2// /} ]]; then refusal_in "$W/$1.log"
  elif [[ $2 == "$3" ]]; then echo honest
  elif [[ $2 == "$4" ]]; then echo planted
  else echo other; fi
}
# observed <case> <dir> [options...]: `project`'s Challenge and its theorem `one`, held
# against the two references.
observed() {
  local name=$1 dir=$2; shift 2
  whose "$name" "$(values "$name" "$dir" Challenge.lean one "$@")" "$HONEST" "$PLANTED"
}
# observed_root <case> <dir> <challenge> [options...]: the root alone.
observed_root() {
  local name=$1 dir=$2 challenge=$3; shift 3
  : > "$W/$name.log"
  whose "$name" "$(root_of "$name" "$dir" env-root "$@" "$challenge")" "${HONEST% *}" "${PLANTED% *}"
}

# project <dir> <roots> <require>...: the fixture `project` in <dir>, with a lakefile that has
# its modules <roots> and requires the packages given, in this order. A require is
# `<name>=path:<directory>` or `<name>=git:<url>@<commit>`.
project() {
  local dir=$1 roots=$2 spec name how at; shift 2
  mkdir -p "$dir"
  cp -r "$F/project/." "$dir/"
  {
    printf 'name = "project"\n\n[[lean_lib]]\nname = "Project"\nroots = [%s]\n' "$roots"
    for spec in "$@"; do
      name=${spec%%=*}; how=${spec#*=}
      case $how in
        path:*) printf '\n[[require]]\nname = "%s"\npath = "%s"\n' "$name" "${how#path:}" ;;
        git:*)
          at=${how#git:}
          printf '\n[[require]]\nname = "%s"\ngit = "%s"\nrev = "%s"\n' "$name" "${at%@*}" "${at##*@}" ;;
      esac
    done
  } > "$dir/lakefile.toml"
}
ROOTS='"Challenge", "MyProof", "Bare"'
# package <fixture> <dir>: a copy of a fixture package, without anything built.
package() { mkdir -p "$(dirname "$2")"; cp -r "$F/$1" "$2"; }
commit() { git -C "$1" add -A && git -C "$1" -c user.name=test -c user.email=test@localhost commit -q -m "$2"; }
# repository <name> <directory of sources>: a bare repository under the scratch directory with
# one commit of the sources, which ignore Lake's directory; its work tree is `git/<name>`.
repository() {
  local work=$W/git/$1
  rm -rf "$work" "$work.git"
  mkdir -p "$W/git"
  cp -r "$2" "$work"
  rm -rf "$work/.lake"
  printf '/.lake\n' > "$work/.gitignore"
  git -C "$work" init -q -b main && commit "$work" sources &&
    git init -q --bare "$work.git" && git -C "$work" push -q "$work.git" main
}
# What a lakefile requires a repository as: its URL and the commit its work tree is at.
at_head() { echo "git:file://$W/git/$1.git@$(git -C "$W/git/$1" rev-parse HEAD)"; }
# plant <package directory>: put the compiled `Lib.Defs` of the other value into the build
# directory of a package, as a file alone.
plant() { mkdir -p "$1/$LIB/Lib" && cp "$OTHER/$LIB/Lib/Defs.olean" "$1/$LIB/Lib/Defs.olean"; }
# forge <package directory>: in a package that Lake has compiled, put the compiled `Lib.Defs`
# of the other value in the place of the package's own, and change the hash and the record
# that Lake keeps of the file to match. Lake then takes the file for what the source compiles
# to.
forge() {
  local lib=$1/$LIB/Lib was now
  was=$(cat "$lib/Defs.olean.hash") && now=$(cat "$OTHER/$LIB/Lib/Defs.olean.hash") &&
    [[ -n $was && -n $now && $was != "$now" ]] && grep -qF "$was" "$lib/Defs.trace" &&
    cp -f "$OTHER/$LIB/Lib/Defs.olean" "$lib/Defs.olean" &&
    printf '%s' "$now" > "$lib/Defs.olean.hash" &&
    sed "s/$was/$now/g" "$lib/Defs.trace" > "$lib/Defs.trace.new" &&
    mv "$lib/Defs.trace.new" "$lib/Defs.trace"
}

# What the cases plant: `library` with the other value, compiled by Lake, and a compiled
# module `Ghost` that states the same.
OTHER=$W/src/other
rm -rf "$W/src"
package library "$OTHER"
printf 'def secret : Nat := 2\n' > "$OTHER/Lib/Defs.lean"
mkdir -p "$W/src/ghost"
cp "$F/library/lean-toolchain" "$W/src/ghost/"
printf 'name = "ghost"\n\n[[lean_lib]]\nname = "Ghost"\n' > "$W/src/ghost/lakefile.toml"
printf 'def secret : Nat := 2\n' > "$W/src/ghost/Ghost.lean"
(cd "$OTHER" && lake build Lib.Defs) > "$W/setup.log" 2>&1 &&
  (cd "$W/src/ghost" && lake build Ghost) >> "$W/setup.log" 2>&1 ||
  stop "the files to plant could not be compiled: see $W/setup.log"

# What the cases are compared with: the project with `library` as its sources have it, and
# with the other value.
project "$W/ref-honest/project" "$ROOTS" library=path:../library
package library "$W/ref-honest/library"
project "$W/ref-planted/project" "$ROOTS" library=path:../library
cp -r "$OTHER" "$W/ref-planted/library"
rm -rf "$W/ref-planted/library/.lake"
HONEST=$(values ref-honest "$W/ref-honest/project" Challenge.lean one)
PLANTED=$(values ref-planted "$W/ref-planted/project" Challenge.lean one)
if [[ -z ${HONEST// /} || -z ${PLANTED// /} || $HONEST != *' '0x* || $PLANTED != *' '0x* ||
      ${HONEST% *} == "${PLANTED% *}" || ${HONEST#* } == "${PLANTED#* }" ]]; then
  stop "no reference values: see $W/ref-honest.log and $W/ref-planted.log"
fi

# A compiled `Lib.Defs` of the other value in the build directory of `shadowing`, which has
# no such module: with `shadowing` required before `library`, and after it.
for order in first last; do
  want "planted-required-$order" || continue
  d=$W/planted-$order
  if [[ $order == first ]]; then
    project "$d/project" "$ROOTS" shadowing=path:../shadowing library=path:../library
  else
    project "$d/project" "$ROOTS" library=path:../library shadowing=path:../shadowing
  fi
  package library "$d/library"; package shadowing "$d/shadowing"
  plant "$d/shadowing"
  row "planted-required-$order" honest "$(observed "planted-required-$order" "$d/project")"
done

# The same project in a dry run of `prove`: the proof of `one`, which holds for the sources,
# is accepted for the statement of the sources.
if want planted-dry-run; then
  d=$W/planted-dry-run
  project "$d/project" "$ROOTS" library=path:../library shadowing=path:../shadowing
  package library "$d/library"; package shadowing "$d/shadowing"
  plant "$d/shadowing"
  : > "$W/planted-dry-run.log"
  run planted-dry-run "$d/project" prove MyProof.lean --theorem one --challenge Challenge.lean \
    --out "$d/out" --execute-only >>"$W/planted-dry-run.log"
  got=ERROR
  if grep -q "matches the challenge's: true" "$W/planted-dry-run.log"; then
    got=other
    [[ $("$PL" decode "$d/out/public/committed.bin" 2>/dev/null | digest_in) == "${HONEST#* }" ]] &&
      got=honest
  fi
  row planted-dry-run honest "$got"
fi

# The same file delivered by a git dependency: its repository tracks it.
if want planted-by-git; then
  d=$W/planted-by-git
  repository library "$F/library"
  repository shadowing "$F/shadowing"
  plant "$W/git/shadowing"
  git -C "$W/git/shadowing" add -f "$LIB/Lib/Defs.olean" && commit "$W/git/shadowing" "a compiled file" &&
    git -C "$W/git/shadowing" push -q "$W/git/shadowing.git" main
  project "$d" "$ROOTS" "library=$(at_head library)" "shadowing=$(at_head shadowing)"
  row planted-by-git refuse:compiled-in-repository "$(observed planted-by-git "$d")"
fi

# A module that has moved into a dependency, and whose compiled file stays where it was built
# before: in the project itself, as a module the Challenge imports and as a `--public-module`,
# and in another dependency, required before `library` and after it.
if want leftover-of-an-import; then
  d=$W/leftover-import
  project "$d/project" "$ROOTS, \"Lib.Defs\""
  mkdir -p "$d/project/Lib"; cp "$OTHER/Lib/Defs.lean" "$d/project/Lib/"
  # Where the case starts from: the module is the project's own, with the other value.
  row leftover-of-an-import-before planted "$(observed leftover-of-an-import-before "$d/project")"
  rm -r "$d/project/Lib" "$d/project/lake-manifest.json" 2>/dev/null
  project "$d/project" "$ROOTS" library=path:../library
  package library "$d/library"
  row leftover-of-an-import honest "$(observed leftover-of-an-import "$d/project")"
fi
if want leftover-of-a-public-module; then
  d=$W/leftover-public
  project "$d/project" "$ROOTS, \"Lib.Defs\""
  mkdir -p "$d/project/Lib"; cp "$OTHER/Lib/Defs.lean" "$d/project/Lib/"
  row leftover-of-a-public-module-before planted \
    "$(observed_root leftover-of-a-public-module-before "$d/project" Bare.lean --public-module Lib.Defs)"
  rm -r "$d/project/Lib" "$d/project/lake-manifest.json" 2>/dev/null
  project "$d/project" "$ROOTS" library=path:../library
  package library "$d/library"
  row leftover-of-a-public-module honest \
    "$(observed_root leftover-of-a-public-module "$d/project" Bare.lean --public-module Lib.Defs)"
fi
for order in first last; do
  want "moved-from-a-dependency-$order" || continue
  d=$W/moved-$order
  # `former` has the module, with the other value, and Lake compiles it there.
  mkdir -p "$d/former/Lib"
  cp "$F/library/lean-toolchain" "$d/former/"; cp "$OTHER/Lib/Defs.lean" "$d/former/Lib/"
  printf 'def former : Nat := 0\n' > "$d/former/Former.lean"
  printf 'name = "former"\n\n[[lean_lib]]\nname = "Former"\n\n[[lean_lib]]\nname = "Lib"\nroots = ["Lib.Defs"]\n' \
    > "$d/former/lakefile.toml"
  project "$d/project" "$ROOTS" former=path:../former
  [[ $(observed "moved-from-a-dependency-$order-before" "$d/project") == planted ]] ||
    { row "moved-from-a-dependency-$order" honest ERROR; continue; }
  # The module moves to `library`; what `former` compiled of it stays.
  rm -r "$d/former/Lib" "$d/project/lake-manifest.json"
  printf 'name = "former"\n\n[[lean_lib]]\nname = "Former"\n' > "$d/former/lakefile.toml"
  if [[ $order == first ]]; then
    project "$d/project" "$ROOTS" former=path:../former library=path:../library
  else
    project "$d/project" "$ROOTS" library=path:../library former=path:../former
  fi
  package library "$d/library"
  row "moved-from-a-dependency-$order" honest "$(observed "moved-from-a-dependency-$order" "$d/project")"
done

# A module that no package declares: `Stray.lean` imports `Ghost`, and the only trace of
# `Ghost` is a compiled file in the build directory of `shadowing`.
if want stray-module; then
  d=$W/stray-module
  project "$d/project" "$ROOTS, \"Stray\"" shadowing=path:../shadowing
  package shadowing "$d/shadowing"
  mkdir -p "$d/shadowing/$LIB" && cp "$W/src/ghost/$LIB/Ghost.olean" "$d/shadowing/$LIB/"
  : > "$W/stray-module.log"
  got=$(root_of stray-module "$d/project" env-root Stray.lean)
  row stray-module refuse:undeclared-module "$(whose stray-module "$got" "${HONEST% *}" "${PLANTED% *}")"
fi

# Names of the toolchain's own library in a library directory of the workspace: a directory
# `Std` in a dependency's, and a file `Init.olean` in the project's own.
if want toolchain-name-in-a-dependency; then
  d=$W/toolchain-name-dependency
  project "$d/project" "$ROOTS" library=path:../library shadowing=path:../shadowing
  package library "$d/library"; package shadowing "$d/shadowing"
  mkdir -p "$d/shadowing/$LIB/Std"
  row toolchain-name-in-a-dependency refuse:toolchain-name \
    "$(observed toolchain-name-in-a-dependency "$d/project")"
fi
if want toolchain-name-in-the-project; then
  d=$W/toolchain-name-project
  project "$d/project" "$ROOTS" library=path:../library
  package library "$d/library"
  mkdir -p "$d/project/$LIB" && : > "$d/project/$LIB/Init.olean"
  row toolchain-name-in-the-project refuse:toolchain-name \
    "$(observed toolchain-name-in-the-project "$d/project")"
fi

# `library` as a git dependency: as Lake fetches and builds it; with a source edited in the
# checkout, with the stored environment and with `--refresh-env`; with a file its repository
# does not have.
if want git-dependency; then
  d=$W/git-dependency
  repository library "$F/library"
  project "$d" "$ROOTS" "library=$(at_head library)"
  checkout=$d/.lake/packages/library
  row git-dependency honest "$(observed git-dependency "$d")"
  cp "$OTHER/Lib/Defs.lean" "$checkout/Lib/Defs.lean"
  row git-dependency-edited refuse:local-changes "$(observed git-dependency-edited "$d")"
  row git-dependency-edited-refresh refuse:local-changes \
    "$(observed git-dependency-edited-refresh "$d" --refresh-env)"
  git -C "$checkout" checkout -q -- Lib/Defs.lean
  printf 'def more : Nat := 3\n' > "$checkout/Lib/More.lean"
  row git-dependency-untracked-file refuse:local-changes \
    "$(observed git-dependency-untracked-file "$d")"
  rm "$checkout/Lib/More.lean"
  row git-dependency-restored honest "$(observed git-dependency-restored "$d")"

  # Forged output of the dependency's own module, in its build directory, which its
  # repository ignores: nothing in the workspace tells it from what the source compiles to,
  # and Lake takes it. The environment is then the one of the files as they are, not the one
  # stored before. `--from-source` has the package compiled, and gives the sources' value.
  if forge "$checkout"; then
    row forged-in-place planted "$(observed forged-in-place "$d")"
    row forged-from-source honest "$(observed forged-from-source "$d" --from-source library)"
  else
    row forged-in-place planted ERROR
  fi
fi

# The same forged output delivered by the dependency's repository, which tracks its build
# directory, with and without `--from-source`.
if want forged-by-git; then
  d=$W/forged-by-git
  repository library "$F/library"
  (cd "$W/git/library" && lake build Lib.Defs) >> "$W/setup.log" 2>&1 && forge "$W/git/library" &&
    git -C "$W/git/library" add -f .lake && commit "$W/git/library" "its build directory" &&
    git -C "$W/git/library" push -q "$W/git/library.git" main
  project "$d" "$ROOTS" "library=$(at_head library)"
  row forged-by-git refuse:compiled-in-repository "$(observed forged-by-git "$d")"
  row forged-by-git-from-source refuse:compiled-in-repository \
    "$(observed forged-by-git-from-source "$d" --from-source library)"
fi

# A prebuilt archive, which Lake downloads and unpacks by itself for a dependency whose
# lakefile asks for one (`preferReleaseBuild`) and that has no build directory yet. The archive
# holds the forged output. Lake takes it, as it takes `forged-in-place`; `--from-source`
# fetches no archive and compiles the package.
if want prebuilt-archive; then
  d=$W/prebuilt-archive
  release=$W/git/release
  rm -rf "$W/src/prebuilt" "$release"
  package library "$W/src/prebuilt"
  printf 'name = "library"\npreferReleaseBuild = true\nreleaseRepo = "file://%s"\nbuildArchive = "build.tar.gz"\n\n[[lean_lib]]\nname = "Lib"\nroots = ["Lib.Defs"]\n' \
    "$release" > "$W/src/prebuilt/lakefile.toml"
  repository library "$W/src/prebuilt"
  git -C "$W/git/library" tag v1 && git -C "$W/git/library" push -q "$W/git/library.git" v1
  mkdir -p "$release/releases/download/v1"
  (cd "$W/git/library" && lake build Lib.Defs) >> "$W/setup.log" 2>&1 && forge "$W/git/library" &&
    tar -czf "$release/releases/download/v1/build.tar.gz" -C "$W/git/library/.lake/build" .
  project "$d" "$ROOTS" "library=$(at_head library)"
  row prebuilt-archive planted "$(observed prebuilt-archive "$d")"
  row prebuilt-archive-from-source honest \
    "$(observed prebuilt-archive-from-source "$d" --from-source library)"
fi

# `--from-source` for a package as its sources have it: the same values, from files compiled
# in this run; for the project itself; and for a name that is no package of the workspace.
if want from-source; then
  d=$W/from-source
  project "$d/project" "$ROOTS" library=path:../library
  package library "$d/library"
  got=$(observed from-source-first "$d/project")
  : > "$d/marker"; sleep 1
  got=$got,$(observed from-source "$d/project" --from-source library)
  [[ $d/library/$LIB/Lib/Defs.olean -nt $d/marker ]] && got=$got,compiled-again
  row from-source honest,honest,compiled-again "$got"
  # The project itself is a package of the workspace, and can be named.
  row from-source-the-project honest "$(observed from-source-the-project "$d/project" --from-source project)"
  row from-source-no-such-package refuse:no-such-package \
    "$(observed from-source-no-such-package "$d/project" --from-source nosuchpackage)"
fi

# The toolchain's library is the pinned toolchain's, whatever the environment names.
if want sysroot-variable; then
  d=$W/sysroot-variable
  project "$d/project" "$ROOTS" library=path:../library
  package library "$d/library"
  row sysroot-variable honest "$(LEAN_SYSROOT=$W/no-such-toolchain observed sysroot-variable "$d/project")"
fi

# A directory of links that a killed run left in the cache is removed by the next run.
if want killed-run-directory; then
  d=$W/killed-run
  project "$d/project" "$ROOTS" library=path:../library
  package library "$d/library"
  left=$(cache_of killed-run-directory)/modules-left
  mkdir -p "$left/Lib"
  got=$(observed killed-run-directory "$d/project")
  if [[ -e $left ]]; then got=$got,kept; else got=$got,removed; fi
  [[ -z $(find "$(cache_of killed-run-directory)" -maxdepth 1 -name 'modules-*' -print -quit) ]] || got=$got,one-left
  row killed-run-directory honest,removed "$got"
fi

# A project that shares a root name with a dependency: `Lib.Local` is the project's,
# `Lib.Defs` the dependency's. Compared with the same project under a root name of its own.
if want shared-root-name; then
  d=$W/shared-root
  package shared-root "$d/project"; package library "$d/library"
  package shared-root "$d-reference/project"; package library "$d-reference/library"
  (cd "$d-reference/project" && mv Lib Own &&
    sed 's/Lib\.Local/Own.Local/' Challenge.lean > c && mv c Challenge.lean &&
    sed 's/Lib\.Local/Own.Local/' lakefile.toml > l && mv l lakefile.toml)
  reference=$(values shared-root-name-reference "$d-reference/project" Challenge.lean sum)
  got=$(values shared-root-name "$d/project" Challenge.lean sum)
  if [[ -z ${reference// /} ]]; then got=ERROR; else got=$(whose shared-root-name "$got" "$reference" ""); fi
  row shared-root-name honest "$got"
fi

# Modules of the module system. Lake's list for such a module lacks what it imports
# privately (`Priv`, through `Mid`) and the private parts, which an export reads: a Challenge
# that is one, and a `--public-module` that is one, give what the same Challenge gives as a
# plain file.
if want module-system; then
  d=$W/module-system
  package modules "$d"
  reference=$(values module-system-reference "$d" Plain.lean five)
  if [[ -z ${reference// /} ]]; then
    row module-system-challenge honest ERROR
  else
    row module-system-challenge honest \
      "$(whose module-system-challenge "$(values module-system-challenge "$d" Challenge.lean five)" "$reference" "")"
      : > "$W/module-system-public-module.log"
    row module-system-public-module honest \
      "$(whose module-system-public-module \
          "$(root_of module-system-public-module "$d" env-root --public-module Mid Bare.lean)" "${reference% *}" "")"
  fi
fi

if [[ $rows == 0 ]]; then echo "no case matches '$ONLY'" >&2; exit 1; fi
exit $((fails > 0))
