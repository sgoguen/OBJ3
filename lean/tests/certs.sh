#!/bin/sh
# Run every example with --cert and tally the certificate results.
# Usage: lean/tests/certs.sh [OUTDIR]
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
OUT=${1:-$ROOT/lean/tests/out/certs}
mkdir -p "$OUT"
cd "$ROOT/source/examples" || exit 1
for f in $(find . -name '*.obj' | sort); do
  o="$OUT/$(echo "${f#./}" | tr / _).out"
  (cd "$(dirname "$f")" && timeout 120 "$ROOT/lean/.lake/build/bin/obj3" --cert \
     --prelude "$ROOT/source/obj3/prelude/obj3sp.obj" "$(basename "$f")" > "$o" 2>&1)
done
cat "$OUT"/*.out | grep '^certificate' | sed 's/ (.*//' | sort | uniq -c
