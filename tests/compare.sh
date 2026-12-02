#!/bin/bash
# Run every example with two OBJ3 binaries and compare the transcripts.
#
#   tests/compare.sh [bin/obj3-gcl] [bin/obj3-sbcl] [outdir]
#
# Timing lines ("0.010 cpu 0.010 real") are blanked before comparing.
# Prints one line per example and exits non-zero if any differ.
set -u
here=$(cd "$(dirname "$0")/.." && pwd)
a=${1:-$here/bin/obj3-gcl}
b=${2:-$here/bin/obj3-sbcl}
out=${3:-$here/tests/out}
na=$(basename "$a"); nb=$(basename "$b")

"$here/tests/run-examples.sh" "$a" "$out/$na" > "$out.$na.log" 2>&1 &
"$here/tests/run-examples.sh" "$b" "$out/$nb" > "$out.$nb.log" 2>&1
wait

normalize() {
    sed -E 's/^ *[0-9.]+ cpu +[0-9.]+ real$/<timing>/' "$1"
}

same=0; diffs=0
printf '%-28s %-10s %8s %8s  %s\n' example result "$na" "$nb" "diff lines"
cd "$out/$na"
for f in $(find . -name '*.out' | sed 's|^\./||' | sort); do
    s=${f%.out}.status
    ta=$(cut -d' ' -f2 "$s"); tb=$(cut -d' ' -f2 "$out/$nb/$s")
    ra=$(cut -d' ' -f1 "$s"); rb=$(cut -d' ' -f1 "$out/$nb/$s")
    n=$(diff <(normalize "$f") <(normalize "$out/$nb/$f") | grep -c '^[<>]')
    if [ "$n" = 0 ] && [ "$ra" = "$rb" ]; then
        result=same; same=$((same + 1))
    else
        result=DIFFERENT; diffs=$((diffs + 1))
        diff <(normalize "$f") <(normalize "$out/$nb/$f") > "$out/${f%.out}.diff"
    fi
    printf '%-28s %-10s %7ss %7ss  %s\n' "${f%.out}.obj" "$result" "$ta" "$tb" "$n"
done
echo
echo "$same identical, $diffs different"
[ "$diffs" = 0 ]
