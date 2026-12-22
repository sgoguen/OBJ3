// Fixed single-sort pilot. Only the two OBJ equations define addition.
const theory = `obj PEANO is
  sort N .
  op 0 : -> N .
  op s : N -> N .
  op _+_ : N N -> N .
  vars X Y Z : N .
  eq X + 0 = X .
  eq X + s(Y) = s(X + Y) .
endo`;

function enumerate(limit) {
  const sizes = [[], ["0","X","Y","Z"]];
  for (let n=2; n<=limit; n++) {
    const terms = sizes[n-1].map(t => "s("+t+")");
    for (let i=1; i<n-1; i++)
      for (const a of sizes[i])
        for (const b of sizes[n-i-1]) terms.push("("+a+" + "+b+")");
    sizes.push(terms);
  }
  return sizes.flat();
}

function reduceAll(fn, inputs) {
  const output = new Map();
  // Bound token-list traversal and isolate the experiment from editor state.
  for (let i=0; i<inputs.length; i+=48) {
    const batch = inputs.slice(i,i+48);
    const src = theory+"\nopen PEANO . ops x y z : -> N .\n"+
      batch.map(t=>"reduce "+t.toLowerCase()+" .").join("\n");
    const err = fn("Rexplore\n"+src);
    if (err) throw Error(err);
    let k=0;
    for (let step; (step=fn("S")); ) {
      if (step.startsWith("!")) throw Error(step);
      if (step.split("\n")[2]!=="reduce") continue;
      const m = step.match(/^result N: (.+)\ncertificate: checked \(\d+ steps, 0 conditions, 0 trusted built-in equations\)$/m);
      if (!m || k>=batch.length) throw Error("Missing checked reduction for "+batch[k]);
      output.set(batch[k++], m[1].replace(/[xyz]/g,x=>x.toUpperCase()));
    }
    if (k!==batch.length) throw Error("Incomplete reduction batch");
  }
  return output;
}

function explore(fn, limit, bound) {
  const terms = enumerate(limit);
  const nums = ["0"];
  while (nums.length<=bound) nums.push("s("+nums.at(-1)+")");
  const samples = nums.flatMap(X=>nums.flatMap(Y=>nums.map(Z=>({X,Y,Z}))));
  const ground = terms.map(t=>samples.map(env=>t.replace(/[XYZ]/g,x=>env[x])));
  const results = reduceAll(fn,[...new Set([...terms,...ground.flat()])]);
  const rows = terms.map((term,i)=>({
    term, normal:results.get(term), values:ground[i].map(t=>results.get(t))
  }));
  // In this theory distinct closed successor chains denote distinct naturals.
  for (const row of rows) for (const v of row.values)
    if (!/^(s\()*0\)*$/.test(v) || v.split("s").length!==v.split(")").length)
      throw Error("Unexpected ground result "+v);
  const classes = new Map();
  for (const r of rows) {
    const key = r.values.join("|");
    if (!classes.has(key)) classes.set(key,new Map());
    const group = classes.get(key);
    if (!group.has(r.normal)) group.set(r.normal,[]);
    group.get(r.normal).push(r.term);
  }
  return {rows,samples,groups:Array.from(classes.values(),g=>[...g.values()])};
}

// One shortest representative per symbolic result. Prefer balanced laws
// with each variable occurring once, modulo renaming in first-use order.
function discover(groups) {
  const pairs=[];
  const vars=t=>t.match(/[XYZ]/g)||[];
  for (const group of groups) {
    const reps=group.map(terms=>terms[0]);
    for (let i=0; i<reps.length; i++) {
      const a=reps[i], xs=vars(a).join("");
      if (!xs || !"XYZ".startsWith(xs)) continue;
      for (const b of reps.slice(i+1))
        if (vars(b).sort().join("")===xs) pairs.push([a,b]);
    }
  }
  const size=([a,b])=>(a+b).match(/[XYZ0s+]/g).length;
  const reordered=([a,b])=>Number(vars(a).join("")!==vars(b).join(""));
  return pairs.sort((a,b)=>size(a)-size(b) || reordered(a)-reordered(b));
}

function compare(a,b,samples) {
  const i = a.values.findIndex((v,i)=>v!==b.values[i]);
  if (i>=0) return {status:"Refuted",env:samples[i],left:a.values[i],right:b.values[i]};
  return {status:a.normal===b.normal ? "Derived by reduction" : "Conjecture"};
}

if (typeof module!=="undefined") module.exports={explore,compare,enumerate,discover};
else if (typeof document==="undefined") {
  let ready;
  const engine=new Promise(resolve=>{ready=resolve});
  Object.defineProperty(self,"obj3",{set:ready});
  importScripts("obj3.js");
  onmessage=async ({data})=>{
    try {
      const fn=await engine;
      const [prelude]=await (await fetch("library.json")).json();
      const err=fn("I"+prelude.text);
      if (err) throw Error(err);
      postMessage(explore(fn,data.limit,data.bound));
    } catch(e) { postMessage({error:String(e)}); }
  };
}
