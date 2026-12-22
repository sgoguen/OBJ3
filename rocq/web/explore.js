const theory = `obj PEANO is
  sort N .
  op 0 : -> N .
  op s : N -> N .
  op _+_ : N N -> N .
  vars X Y Z : N .
  eq X + 0 = X .
  eq X + s(Y) = s(X + Y) .
endo`;

const switches = `obj SWITCH is
  sort Bit .
  ops lo hi : -> Bit .
  op flip : Bit -> Bit .
  op meet : Bit Bit -> Bit .
  var A : Bit .
  eq flip(lo) = hi .
  eq flip(hi) = lo .
  eq meet(lo,A) = lo .
  eq meet(hi,A) = A .
endo`;

// Read only the signature. The OBJ interpreter elaborates the module,
// parses the equations and performs every reduction.
function signature(source) {
  if (source.length>16000) throw Error("Choose a module under 16,000 characters.");
  const clean=source.replace(/(?:---|\*\*\*).*$/gm,"").trim();
  const m=clean.match(/^obj\s+([A-Za-z][\w-]*)\s+is\s+([\s\S]*?)\s+endo\s*\.?$/);
  if (!m) throw Error("Enter one obj NAME is … endo module without commands.");
  const parts=m[2].split(".").map(x=>x.trim());
  if (parts.pop()) throw Error("End each declaration with a period.");
  const sorts=parts.filter(x=>/^sorts?\s/.test(x));
  const sort=sorts[0]?.match(/^sorts?\s+([a-zA-Z]\w*)$/)?.[1];
  if (!sort || sorts.length!==1) throw Error("Declare exactly one simple sort.");
  const constants=[], ops=[], variables=[], names=new Set();
  for (const part of parts) {
    if (part===sorts[0]) continue;
    if (/^eq\s+[^=]+=.+$/s.test(part) && !/\b(?:endo|obj)\b/.test(part)) continue;
    const d=part.match(/^(ops?|vars?)\s+([^:]+):\s*(.*)$/s);
    if (!d) throw Error("Unsupported declaration: "+part.slice(0,80));
    const isVar=d[1].startsWith("var");
    const types=d[3].split(/\s+/);
    if (types.pop()!==sort || (!isVar && types.pop()!=="->") ||
        types.some(t=>t!==sort) || (isVar && types.length))
      throw Error("Expected only sort "+sort+" and no attributes: "+part);
    for (const name of d[2].trim().split(/\s+/)) {
      const infix=!isVar && types.length===2 && /^_[+*/&|^~-]+_$/.test(name);
      if (!infix && !/^[A-Za-z][A-Za-z0-9]*$/.test(name) &&
          !(!isVar && !types.length && /^\d+$/.test(name)))
        throw Error("Unsupported name: "+name);
      if (names.has(name)) throw Error("Duplicate or overloaded name: "+name);
      names.add(name);
      if (isVar) variables.push(name);
      else if (!types.length) constants.push(name);
      else ops.push({name,arity:types.length,infix});
    }
  }
  if (!constants.length && !ops.length) throw Error("Declare an operator.");
  if (ops.some(o=>o.arity>4)) throw Error("Maximum supported arity is four.");
  for (const name of ["X","Y","Z","U","V","W"])
    if (!names.has(name)) variables.push(name);
  for (let n=0;variables.length<3;n++) if (!names.has("V"+n)) variables.push("V"+n);
  variables.length=3;
  let prefix="objRigid";
  while (clean.includes(prefix)) prefix+="Q";
  const rigid=variables.map((_,i)=>prefix+i);
  return {source:clean,name:m[1],sort,constants,ops,variables,rigid,peano:clean===theory};
}

function enumerate(limit, sig=signature(theory), ground=false) {
  const sizes=[[],[...sig.constants,...(ground?[]:sig.variables)]];
  let count=sizes[1].length;
  const cap=ground?128:1200;
  if (count>cap) throw Error("Too many constants.");
  for (let n=2;n<=limit;n++) {
    const terms=[];
    function fill(op,args,left) {
      const remaining=op.arity-args.length;
      if (!remaining) {
        if (!left) {
          if (++count>cap) throw Error(ground?"Too many sample terms. Reduce the sample size.":"Too many terms. Reduce the term size.");
          terms.push(op.infix ? "("+args.join(" "+op.name.slice(1,-1)+" ")+")" :
            op.name+"("+args.join(",")+")");
        }
        return;
      }
      for (let i=remaining===1?left:1;i<=left-remaining+1;i++)
        for (const t of sizes[i]) fill(op,[...args,t],left-i);
    }
    for (const op of sig.ops) fill(op,[],n-1);
    sizes.push(terms);
  }
  return sizes.flat();
}

function substitute(t,env) {
  return t.replace(/[a-zA-Z][a-zA-Z0-9]*/g,x=>Object.hasOwn(env,x)?env[x]:x);
}

function reduceAll(fn,sig,inputs) {
  const output=new Map();
  const restore=Object.fromEntries(sig.rigid.map((r,i)=>[r,sig.variables[i]]));
  for (let i=0;i<inputs.length;i+=48) {
    const batch=inputs.slice(i,i+48);
    const src=sig.source+"\nopen "+sig.name+" . ops "+sig.rigid.join(" ")+" : -> "+sig.sort+" .\n"+
      batch.map(t=>"reduce "+t+" .").join("\n");
    const err=fn("Rexplore\n"+src);
    if (err) throw Error(err);
    let k=0;
    for (let step; (step=fn("S")); ) {
      const issue=step.match(/^(?:Error|Warning):.*$/mi);
      if (step.startsWith("!") || issue) throw Error((issue?.[0]||step).replace(/^Error: /,""));
      const cmd=step.split("\n")[2];
      if (["obj","open","ops"].includes(cmd)) continue;
      if (cmd!=="reduce") throw Error("Unexpected command: "+cmd);
      const m=step.match(/^result (\w+): (.+)\ncertificate: checked \(\d+ steps, 0 conditions, 0 trusted built-in equations\)$/m);
      if (!m || m[1]!==sig.sort || k>=batch.length)
        throw Error("No checked "+sig.sort+" reduction for "+batch[k]);
      output.set(batch[k++],substitute(m[2],restore));
    }
    if (k!==batch.length) throw Error("Incomplete reduction batch");
  }
  return output;
}

function explore(fn,limit,bound,source=theory) {
  if (![3,4,5].includes(limit) || ![1,2,3].includes(bound)) throw Error("Unsupported search bounds.");
  const sig=signature(source);
  const terms=enumerate(limit,sig);
  // Sample one representative per distinct checked ground result.
  const seeds=enumerate(bound+1,sig,true);
  const seen=new Set(), domain=[];
  for (const [t,v] of reduceAll(fn,sig,seeds)) {
    if (!seen.has(v)) domain.push(t);
    seen.add(v);
    if (domain.length===4) break;
  }
  let samples=[{}];
  for (const x of sig.variables)
    samples=samples.flatMap(env=>domain.map(t=>({...env,[x]:t})));
  const rigid=Object.fromEntries(sig.variables.map((x,i)=>[x,sig.rigid[i]]));
  const symbolic=terms.map(t=>substitute(t,rigid));
  const ground=terms.map(t=>samples.map(env=>substitute(t,env)));
  const inputs=[...new Set([...symbolic,...ground.flat()])];
  if (inputs.length>6000) throw Error("Too many reductions. Lower the bounds.");
  const results=reduceAll(fn,sig,inputs);
  const rows=terms.map((term,i)=>({
    term, normal:results.get(symbolic[i]), values:ground[i].map(t=>results.get(t))
  }));
  const classes=new Map();
  for (const r of rows) {
    const key=JSON.stringify(samples.length?r.values:r.normal);
    if (!classes.has(key)) classes.set(key,new Map());
    const group=classes.get(key);
    if (!group.has(r.normal)) group.set(r.normal,[]);
    group.get(r.normal).push(r.term);
  }
  return {rows,samples,domain,variables:sig.variables,peano:sig.peano,
    groups:Array.from(classes.values(),g=>[...g.values()])};
}

function varIds(t,variables) {
  return (t.match(/[A-Za-z][A-Za-z0-9]*/g)||[]).filter(x=>variables.includes(x)).map(x=>variables.indexOf(x));
}
// One shortest representative per symbolic result. Prefer balanced laws
// with each variable occurring once, modulo renaming in first-use order.
function discover(groups,variables=["X","Y","Z"]) {
  const pairs=[];
  const vars=t=>varIds(t,variables);
  for (const group of groups) {
    const reps=group.map(terms=>terms[0]);
    for (let i=0; i<reps.length; i++) {
      const a=reps[i], xs=vars(a).join("");
      if (!xs || !"012".startsWith(xs)) continue;
      for (const b of reps.slice(i+1))
        if (vars(b).sort().join("")===xs) pairs.push([a,b]);
    }
  }
  const size=([a,b])=>(a+" "+b).match(/[A-Za-z0-9]+|[+*/&|^~-]+/g).length;
  const reordered=([a,b])=>Number(vars(a).join("")!==vars(b).join(""));
  return pairs.sort((a,b)=>size(a)-size(b) || reordered(a)-reordered(b));
}

function compare(a,b,samples,peano=false) {
  if (!samples.length && a.normal!==b.normal) return {status:"Unknown"};
  const i = a.values.findIndex((v,i)=>v!==b.values[i]);
  if (i>=0) return {status:peano?"Refuted":"Different results",env:samples[i],left:a.values[i],right:b.values[i]};
  return {status:a.normal===b.normal ? "Derived by reduction" : "Conjecture"};
}

if (typeof module!=="undefined") module.exports={theory,explore,compare,enumerate,discover,signature,switches};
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
      const result=explore(fn,data.limit,data.bound,data.source);
      if (result.peano) {
        const proofs=await (await fetch("proofs.json")).json();
        if (proofs.theory===theory) result.proofs=proofs;
      }
      postMessage(result);
    } catch(e) { postMessage({error:String(e)}); }
  };
}
