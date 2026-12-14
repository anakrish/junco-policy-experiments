#!/usr/bin/env bash
# Fetch the pinned TLDR and Dogwood sources into vanilla-rego/compare/.deps/.
#
#   fetch_deps.sh [tldr] [dogwood]     (default: both)
#
# Each pinned set lives in a commit-named directory, e.g.
# .deps/tldr-aff2a8cb7287/{tldr,regorus-optional-vstd}, so different pins never
# share checkouts. Existing checkouts are forced to the pin; ignored target/ is
# kept. Junco, Regorus and dogwood-language are Cargo git dependencies.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
deps=$here/.deps

# Keep in sync with PINS in playback.py and the adapters' Cargo.toml paths.
tldr_rev=aff2a8cb728d27f624b3087543a8d6e6d499a63b
regorus_rev=a952f1ddd0a24a7729867cd2bcbc927a4873c833
dogwood_rev=263d9f1fedaa99261d19a07aece1d5d267863d99

fetch() {
    local dir=$1 url=$2 rev=$3
    if [ ! -d "$dir/.git" ]; then
        rm -rf "$dir"
        git init --quiet "$dir"
        git -C "$dir" remote add origin "$url"
    elif [ "$(git -C "$dir" remote get-url origin)" != "$url" ]; then
        git -C "$dir" remote set-url origin "$url"
    fi
    if ! git -C "$dir" cat-file -e "$rev^{commit}" 2>/dev/null; then
        git -C "$dir" fetch --quiet --depth 1 origin "$rev"
    fi
    git -C "$dir" -c advice.detachedHead=false checkout --quiet --force --detach "$rev"
    git -C "$dir" reset --quiet --hard "$rev"
    git -C "$dir" clean --quiet -fd
    local head status
    head=$(git -C "$dir" rev-parse HEAD)
    status=$(git -C "$dir" status --porcelain)
    if [ "$head" != "$rev" ] || [ -n "$status" ]; then
        echo "error: $dir is at $head (status: ${status:-clean}), expected clean $rev" >&2
        exit 1
    fi
    echo "${dir#"$here"/} $rev"
}

locked() {
    local set=$1
    shift
    mkdir -p "$deps/$set"
    exec {lock}>"$deps/$set.lock"
    flock "$lock"
    "$@"
    exec {lock}>&-
}

fetch_tldr() {
    local set=$deps/tldr-${tldr_rev:0:12}
    # tldr's Cargo.toml depends on ../regorus-optional-vstd.
    fetch "$set/tldr" https://github.com/anakrish/tldr.git "$tldr_rev"
    fetch "$set/regorus-optional-vstd" https://github.com/anakrish/regorus.git "$regorus_rev"
}

fetch_dogwood() {
    fetch "$deps/dogwood-${dogwood_rev:0:12}/dogwood-local-engine" \
        https://github.com/dogwood-policy/dogwood-local-engine.git "$dogwood_rev"
}

engines=("$@")
[ ${#engines[@]} -eq 0 ] && engines=(tldr dogwood)
for engine in "${engines[@]}"; do
    case $engine in
        tldr) locked "tldr-${tldr_rev:0:12}" fetch_tldr ;;
        dogwood) locked "dogwood-${dogwood_rev:0:12}" fetch_dogwood ;;
        junco|rego) ;;
        *) echo "error: unknown engine $engine" >&2; exit 2 ;;
    esac
done
