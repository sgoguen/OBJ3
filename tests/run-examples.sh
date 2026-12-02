#!/bin/bash
# Run every OBJ3 example with one OBJ3 binary and save the transcripts.
#
#   tests/run-examples.sh bin/obj3-sbcl out/sbcl
#
# Each example is run from its own directory as "in <file>" followed by
# "q", with the greeting turned off.  Output goes to <outdir>/<path>.out
# and the exit status / time to <outdir>/<path>.status.
set -u
here=$(cd "$(dirname "$0")/.." && pwd)
bin=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
out=$2
timeout_secs=${OBJ3_TIMEOUT:-300}
mkdir -p "$out"
out=$(cd "$out" && pwd)

cd "$here/source/examples"
find . -name '*.obj' | sed 's|^\./||' | sort | while read -r ex; do
    dir=$(dirname "$ex"); file=$(basename "$ex" .obj)
    mkdir -p "$out/$dir"
    start=$(date +%s%N)
    ( cd "$dir" && printf 'in %s\nq\n' "$file" |
        env 'OBJ3-QUIET=1' timeout "$timeout_secs" "$bin" ) \
        > "$out/$dir/$file.out" 2>&1
    rc=$?
    end=$(date +%s%N)
    ms=$(( (end - start) / 1000000 ))
    secs=$(printf '%d.%03d' $((ms / 1000)) $((ms % 1000)))
    printf '%s %s\n' "$rc" "$secs" > "$out/$dir/$file.status"
    printf '%-28s exit %-3s %6.1fs\n' "$ex" "$rc" "$secs"
done
