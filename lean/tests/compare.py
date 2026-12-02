#!/usr/bin/env python3
"""Compare the reductions of the Lean port with the Lisp OBJ3 transcripts.

    lean/tests/compare.py ORACLE_DIR [EXAMPLE ...]

ORACLE_DIR holds the Lisp transcripts made by tests/run-examples.sh
(e.g. out/sbcl).  Each example is run through the Lean binary from its own
directory; then every `reduce` in the Lisp transcript is looked up in the
Lean transcript (by its input term) and the results are compared, with
white space normalized.  We aim at the same results, not byte-identical
transcripts.
"""
import os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..'))
EXAMPLES = os.path.join(ROOT, 'source', 'examples')
BIN = os.path.join(ROOT, 'lean', '.lake', 'build', 'bin', 'obj3')
PRELUDE = os.path.join(ROOT, 'source', 'obj3', 'prelude', 'obj3sp.obj')

def norm(s):
    return re.sub(r'\s+', ' ', s).strip()

def reductions(text):
    """List of (module, input, rewrites, sort, result) from a transcript."""
    res = []
    lines = text.split('\n')
    i = 0
    while i < len(lines):
        ln = lines[i]
        if ln.startswith('reduce in ') and ' : ' not in ln:
            # module name wrapped over several lines
            k = i + 1
            while k < len(lines) and ' : ' not in ln and lines[k].startswith('    '):
                ln += ' ' + lines[k].strip()
                k += 1
            if ' : ' in ln:
                i = k - 1
        m = re.match(r'^reduce in (.*?) : (.*)$', ln)
        if not m:
            i += 1
            continue
        mod, inp = m.group(1), m.group(2)
        i += 1
        while i < len(lines) and not lines[i].startswith('rewrites:') \
                and not lines[i].startswith('result ') and not lines[i].startswith('====') \
                and not lines[i].startswith('No successful parse') and not lines[i].startswith('Error') \
                and not lines[i].startswith('*****') and not lines[i].startswith('  ['):
            inp += ' ' + lines[i]
            i += 1
        # skip trace output
        while i < len(lines) and not lines[i].startswith('rewrites:') \
                and not lines[i].startswith('result ') and not lines[i].startswith('===='):
            i += 1
        rew, srt, out = None, None, None
        if i < len(lines) and lines[i].startswith('rewrites:'):
            rew = lines[i].split(':', 1)[1].strip()
            i += 1
        if i < len(lines) and lines[i].startswith('result '):
            rl = lines[i]
            while ': ' not in rl and i + 1 < len(lines) and lines[i+1].startswith('    '):
                i += 1
                rl += ' ' + lines[i].strip()
            lines[i] = rl
            m2 = re.match(r'^result (.*?): (.*)$', lines[i])
            if m2:
                srt, out = m2.group(1).split('.(')[0], m2.group(2)
                i += 1
                while i < len(lines) and not lines[i].startswith('====') \
                        and not lines[i].startswith('OBJ>') and lines[i].strip() != '':
                    out += ' ' + lines[i]
                    i += 1
        res.append((norm(mod), norm(inp), rew, srt, norm(out) if out is not None else None))
    return res

def run_lean(ex):
    d, f = os.path.split(ex)
    try:
        p = subprocess.run([BIN, '--prelude', PRELUDE, f], cwd=os.path.join(EXAMPLES, d),
                           capture_output=True, text=True, timeout=60)
        return p.stdout + p.stderr
    except subprocess.TimeoutExpired:
        return 'TIMEOUT'

def main():
    oracle = sys.argv[1]
    exs = sys.argv[2:]
    if not exs:
        exs = sorted(os.path.relpath(os.path.join(dp, f), EXAMPLES)
                     for dp, _, fs in os.walk(EXAMPLES) for f in fs if f.endswith('.obj'))
    tot = {'same': 0, 'same-result': 0, 'ac-order': 0, 'differ': 0, 'missing': 0}
    outdir = os.path.join(ROOT, 'lean', 'tests', 'out')
    os.makedirs(outdir, exist_ok=True)
    report = []
    for ex in exs:
        opath = os.path.join(oracle, ex[:-4] + '.out')
        if not os.path.exists(opath):
            continue
        lisp = reductions(open(opath, errors='replace').read())
        lean_text = run_lean(ex)
        lpath = os.path.join(outdir, ex[:-4] + '.out')
        os.makedirs(os.path.dirname(lpath), exist_ok=True)
        open(lpath, 'w').write(lean_text)
        lean = reductions(lean_text)
        used = set()
        counts = {'same': 0, 'same-result': 0, 'ac-order': 0, 'differ': 0, 'missing': 0}
        details = []
        j0 = 0
        for (mod, inp, rew, srt, out) in lisp:
            found = None
            for j in range(j0, len(lean)):
                if j not in used and lean[j][1] == inp:
                    found = j
                    break
            if found is None:
                counts['missing'] += 1
                details.append(f'  missing: {inp[:70]}')
                continue
            used.add(found)
            j0 = found + 1
            _, _, rew2, srt2, out2 = lean[found]
            if out2 == out and srt2 == srt:
                if rew2 == rew:
                    counts['same'] += 1
                else:
                    counts['same-result'] += 1
            elif srt2 == srt and out and out2 and sorted(re.findall(r"[^\s()]+", out)) == sorted(re.findall(r"[^\s()]+", out2)):
                counts['ac-order'] += 1
                details.append(f'  same up to argument order: {inp[:60]}\n    lisp: {out[:100]}\n    lean: {out2[:100]}')
            else:
                counts['differ'] += 1
                details.append(f'  differ: {inp[:60]}\n    lisp: {srt}: {(out or "")[:100]}\n    lean: {srt2}: {(out2 or "")[:100]}')
        for k in tot:
            tot[k] += counts[k]
        n = len(lisp)
        line = f'{ex:28s} {n:4d} reductions: {counts["same"]:3d} same, {counts["same-result"]:3d} same result, {counts["ac-order"]:3d} AC-order, {counts["differ"]:3d} differ, {counts["missing"]:3d} missing'
        print(line)
        report.append(line)
        for dl in details[:8]:
            print(dl)
    n = sum(tot.values())
    print(f'\nTOTAL {n} reductions: {tot["same"]} same (incl. rewrite count), {tot["same-result"]} same result with another rewrite count, {tot["ac-order"]} same up to order of AC arguments (by tokens), {tot["differ"]} differ, {tot["missing"]} missing')

if __name__ == '__main__':
    main()
