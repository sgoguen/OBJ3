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
    const { explore, compare, enumerate, discover, signature, switches } = require("./explore.js");
    const { rows, samples, groups } = explore(fn,5,2);
    assert.equal(rows.length,308);
    assert.equal(samples.length,27);
    const laws = discover(groups);
    const {proved,total,rounds,open}=require("../_build/site/proofs.json");
    assert.equal(total,laws.length);
    const byId=id=>proved.find(p=>p.id===id);
    assert.deepEqual(rounds,[19,29,8,1]);
    assert.deepEqual(open,[]);
    assert.equal(new Set(proved.map(p=>p.id)).size,total);
    for(const p of proved){
      const helpers=p.used.filter(id=>id!==null).map(byId);
      assert(helpers.every(h=>h.round<p.round));
      assert.equal(p.depth,1+Math.max(-1,...helpers.map(h=>h.depth)));
      assert.deepEqual([p.a,p.b],laws[p.id]);
    }
    const reversal=proved.find(p=>p.a==="((X + Y) + Z)" && p.b==="((Z + Y) + X)");
    assert.equal(reversal.depth,3);
    assert.equal(reversal.via,"(X + (Y + Z))");
    assert.deepEqual(reversal.used.map(id=>byId(id).depth),[0,2]);
    const comm=proved.find(p=>p.a==="(X + Y)" && p.b==="(Y + X)");
    assert.deepEqual(comm.used.map(id=>byId(id).b),["(0 + X)","(s(X) + Y)"]);
    assert.equal(proved.find(p=>p.a==="(X + (Y + Z))" && p.b==="((X + Y) + Z)").cost,0);
    assert.doesNotMatch(fs.readFileSync("_build/site/PeanoLaws.v","utf8"),/Abort|Admitted|Axiom/);
    assert(laws.some(pair=>pair.includes("(X + Y)") && pair.includes("(Y + X)")));
    assert(laws.some(pair=>pair.includes("((X + Y) + Z)") && pair.includes("(X + (Y + Z))")));
    assert.deepEqual(rows.map(r=>r.term),enumerate(5));
    assert.equal(new Set(rows.map(r=>r.term)).size,rows.length);
    const row = t => rows.find(r=>r.term===t);
    const check = (a,b) => compare(row(a),row(b),samples,true);
    assert.equal(check("(X + 0)","X").status,"Derived by reduction");
    assert.equal(check("(0 + X)","X").status,"Conjecture");
    assert.equal(check("(X + Y)","(Y + X)").status,"Conjecture");
    assert.equal(check("((X + Y) + Z)","(X + (Y + Z))").status,"Conjecture");
    assert.deepEqual(check("(X + Y)","X"),{status:"Refuted",env:{X:"0",Y:"s(0)",Z:"0"},left:"s(0)",right:"0"});
    const bits=explore(fn,4,2,switches);
    assert.deepEqual(bits.domain,["lo","hi"]);
    assert.equal(bits.samples.length,8);
    const bit=t=>bits.rows.find(r=>r.term===t);
    assert(discover(bits.groups,bits.variables).some(([a,b])=>a==="A" && b==="flip(flip(A))"));
    assert.equal(compare(bit("meet(hi,A)"),bit("A"),bits.samples).status,"Derived by reduction");
    assert.equal(compare(bit("flip(A)"),bit("A"),bits.samples).status,"Different results");
    const free=explore(fn,3,2,"obj FREE is sort S . op _*_ : S S -> S . endo");
    assert.equal(free.samples.length,0);
    assert.equal(compare(free.rows[0],free.rows[1],free.samples).status,"Unknown");
    const custom=explore(fn,3,1,`obj LIGHT is
      --- Preserve case and avoid collisions with the generated constants.
      sort Light . ops On Off objRigid0 : -> Light . op Flip : Light -> Light .
      var Color : Light . eq Flip(On) = Off . eq Flip(Off) = On . endo`);
    assert.equal(custom.rows.find(r=>r.term==="Flip(Color)").normal,"Flip(Color)");
    assert.equal(custom.rows.find(r=>r.term==="Flip(On)").normal,"Off");
    assert.equal(custom.rows.find(r=>r.term==="objRigid0").normal,"objRigid0");
    const ternary=signature("obj T is sort S . op a : -> S . op f : S S S -> S . endo");
    assert(enumerate(4,ternary).includes("f(X,Y,Z)"));
    assert.throws(()=>signature("obj M is sorts A B . endo"),/one simple sort/);
    assert.throws(()=>signature("obj M is sort S . pr BOOL . endo"),/Unsupported/);
    assert.throws(()=>explore(fn,3,1,"obj BAD is sort S . op a : -> S . eq bad = a . endo"),/no parse/);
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
