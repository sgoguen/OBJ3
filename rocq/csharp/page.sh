#!/bin/sh
# Put the C# interpreter behind the same page and worker as the OCaml build.
# Run from rocq/, after publishing csharp/web.
set -eu
out=_build/csharp/site
mkdir -p "$out/vendor"
(cd ../web/editor && npm run --silent build -- --outfile=../../rocq/_build/csharp/site/vendor/codemirror.js)
python3 ../web/library.py ../source "$out/library.json"
cp ../web/site/app.js web/worker.js csharp/web/obj3.js "$out/"
rm -rf "$out/_framework"
cp -R _build/csharp/web/wwwroot/_framework "$out/_framework"
sed -e '/fonts.googleapis.com/d' -e 's/<body>/<body data-engine="rocq">/' -e 's/Lean 4/Rocq (in C#)/g' -e 's/OBJ3 live editor/OBJ3 Rocq C# live editor/g' -e 's/>OBJ3<\//>OBJ3 · Rocq in C#<\//' ../web/site/index.html > "$out/index.html"
