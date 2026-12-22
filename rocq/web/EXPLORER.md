# Single-sorted theory explorer

Run `make wasm-test` in `rocq`, serve `_build/site` over HTTP, and open
**Explore**. Choose a preset, paste a module, or use **Load from editor**.
The latter copies the current buffer when navigating from the editor and
strips simple trailing reduction commands. Editing the copy leaves the
original buffer unchanged.

```obj
obj LIGHT is
  sort Light .
  ops On Off : -> Light .
  op Flip : Light -> Light .
  var Color : Light .
  eq Flip(On) = Off .
  eq Flip(Off) = On .
endo
```

Compare `Flip(Flip(Color))` with `Color`. The two ground values agree.
The equations alone do not rewrite the symbolic expression to Color.

## Scope

The JavaScript enumerator reads a small signature grammar. Supply a
standalone object, one sort, alphanumeric names, numeric constants,
prefix operators of arity one through four, or binary infix names such
as `_+_` and `_*_`. Use plain unconditional equations. Imports, attributes,
overloading, subsorts, arbitrary mixfix syntax and conditional equations
are outside this subset. The Rocq interpreter parses and executes the
module. Errors, warnings and missing or trusted reductions stop the run.

Terms are enumerated in increasing tree size using three variables
(first declarations, then fresh names). The sample domain takes up to
four ground terms with distinct printed results in enumeration order.
Its Cartesian cube supplies assignments. Without constants only symbolic
comparisons are available. Searches are capped at 1,200 terms, 128 ground
candidates, 6,000 distinct combined inputs and 60 seconds.

Symbolic reductions substitute fresh constants. The explorer compares
printed results of individually checked reductions in the sort-erased
theory. The JavaScript translation, grouping and comparisons are outside
the checker. Agreement on samples is a conjecture. Different results
need not refute equality in a nonconfluent system. Only the unchanged
Peano preset labels unequal natural-number results as refutations.
No discovered law is added to the theory.

## Finding auxiliary lemmas

Choose Peano addition and Commutativity at size five. Each case links to
the equation that closes it. Inspect the script or download the full
PeanoLaws.v file. A [standalone excerpt](examples/PeanoCommutativity.v)
contains just the two helpers and the commutativity proof.

During the site build, `node web/induction.cjs` runs the same Wasm
enumeration used in the browser with term size five and sample size three.
For each candidate it tries induction on each variable, computation, and
rewriting the induction hypothesis in either direction. It retries the
remaining goals using at most one previously proved lemma per case in
either direction. Each round can use all proofs from earlier rounds.
When induction stalls, the search tries to connect each side through
one shared term by symmetry and transitivity. Search stops when a round
makes no progress or the pool is empty.

Choose **Follow a proof chain** at size five to inspect the
[three-variable reversal proof](examples/PeanoReversal.v). Of 57
candidates, 19 passed direct induction, 29 used direct helpers and eight
more used nested helpers. The last proof combines associativity with a
third-round result through `X + (Y + Z)`. The script panel includes the
definition of addition and all required lemmas in dependency order.
The rounds describe this search strategy. Shorter proofs may exist.

The search probes are discarded. A separate Rocq compilation replays
all successful proofs with Qed before publishing the scripts and their
case dependencies. No candidate becomes an OBJ rewrite rule.

The theorem statements concern the natural numbers in Rocq. The
interpretation of the two PEANO equations as recursion on the right
argument is hand-written and pinned to the preset. The translation from
OBJ is not formally verified. The browser looks up checked proofs by
term pair, independently of the selected sample size. Custom modules
retain their symbolic and sample comparisons only.
