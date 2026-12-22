// Run the actual generated Wasm under Node. Compare reduction results in order.
const fs = require("node:fs");
const assert = require("node:assert/strict");
const [prelude,...files] = require("../_build/site/library.json");
const results = s => s.split("\n").filter(l=>l.startsWith("result "));
function run(fn, name, src) {
  fn("R"+name+"\n"+src);
  let out="";
  for(let i=0;i<10000;i++) {
    const step=fn("S");
    if(!step) return out;
    if(step.startsWith("!")) throw Error(step);
    out+=step.split("\n").slice(3).join("\n")+"\n";
  }
  throw Error("command limit");
}
const timeout=setTimeout(()=>{throw Error("Wasm failed to start")},15000);
Object.defineProperty(globalThis,"obj3",{set(fn){
  clearTimeout(timeout);
  setImmediate(()=>{
    assert.equal(fn("I"+prelude.text),"");
    for(const f of files) fn("F"+f.name+"\n"+f.text);
    const { explore, compare, enumerate, discover } = require("./explore.js");
    const { rows, samples, groups } = explore(fn,5,2);
    assert.equal(rows.length,308);
    assert.equal(samples.length,27);
    const laws = discover(groups);
    assert(laws.some(pair=>pair.includes("(X + Y)") && pair.includes("(Y + X)")));
    assert(laws.some(pair=>pair.includes("((X + Y) + Z)") && pair.includes("(X + (Y + Z))")));
    assert.deepEqual(rows.map(r=>r.term),enumerate(5));
    assert.equal(new Set(rows.map(r=>r.term)).size,rows.length);
    const row = t => rows.find(r=>r.term===t);
    const check = (a,b) => compare(row(a),row(b),samples);
    assert.equal(check("(X + 0)","X").status,"Derived by reduction");
    assert.equal(check("(0 + X)","X").status,"Conjecture");
    assert.equal(check("(X + Y)","(Y + X)").status,"Conjecture");
    assert.equal(check("((X + Y) + Z)","(X + (Y + Z))").status,"Conjecture");
    assert.deepEqual(check("(X + Y)","X"),{status:"Refuted",env:{X:"0",Y:"s(0)",Z:"0"},left:"s(0)",right:"0"});
    let count=0, failed=0;
    for(const f of files){
      console.log(f.name);
      const path="tests/expected/examples/"+f.name.replaceAll("/","_")+".obj.txt";
      const expected=results(fs.readFileSync(path,"utf8"));
      try {
        const out=run(fn,f.name,f.text);
        assert.deepEqual(results(out),expected);
        assert.doesNotMatch(out,/certificate: REJECTED/);
        count+=expected.length;
      } catch(e) { console.error(f.name,e.message.slice(0,320)); failed++; }
    }
    console.log(files.length-failed,"of",files.length,"documents matched,",count,"results");
    assert.match(run(fn,"test","reduce in RAT : 1/2 + 1/3 ."),/result NzRat: 5\/6\ncertificate: checked/);
    if(failed) process.exitCode=1;
  });
}});
require("../_build/site/obj3.js");
