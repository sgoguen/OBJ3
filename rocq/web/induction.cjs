// Search with the Rocq prover at build time. Only the final, replayed
// proofs go into the static site. All lemma statements come from discover.
const fs = require("node:fs");
const {execFileSync} = require("node:child_process");
const {theory, explore, discover} = require("./explore.js");
// Keep the hand translation below tied to the exact equations and signature.
const hash = require("node:crypto").createHash("sha256").update(theory+"\n").digest("hex");
if (hash!=="5ea7fd29478bb4f130c1622644d8fb37d7cb9794243ca154e07da36bc7a4b6cf")
  throw Error("Review the Rocq interpretation before changing the PEANO preset.");
const dir = "_build";
const preamble = `(* The PEANO preset interpreted over inductive naturals. *)
Fixpoint plusR (x y : nat) {struct y} : nat :=
  match y with
  | O => x
  | S k => S (plusR x k)
  end.

`;

function compile(name, text) {
  fs.writeFileSync(dir+"/"+name+".v",text);
  return execFileSync("rocq",["c",name+".v"],{cwd:dir,encoding:"utf8"});
}

// The enumerator emits fully parenthesized applications.
function term(t) {
  if (/^[XYZ0]$/.test(t)) return t==="0"?"O":t;
  if (t.startsWith("s(")) return "(S "+term(t.slice(2,-1))+")";
  let depth=0;
  for(let i=0;i<t.length;i++){
    if(t[i]==="(") depth++;
    if(t[i]===")") depth--;
    if(depth===1 && t[i]==="+")
      return "(plusR "+term(t.slice(1,i-1))+" "+term(t.slice(i+2,-1))+")";
  }
  throw Error("Unexpected Peano term "+t);
}

function search(pairs) {
  const laws=pairs.map(([a,b],id)=>{
    const vars=[...new Set((a+b).match(/[XYZ]/g))];
    return {id,a,b,vars,statement:"forall "+vars.join(" ")+" : nat, "+term(a)+" = "+term(b)};
  });
  const intro=(l,x)=>"intros "+l.vars.join(" ")+"; induction "+x+" as [|"+x+" IH]";
  // Each branch tries computation alone, then one lemma in either direction.
  // Only emit a hit after the two sides unify. Recheck everything with Qed.
  const inductionSteps=["","rewrite <- IH; ","rewrite IH; "];
  function probe(goals,helpers,definitions){
    let src=preamble+definitions;
    const options=[""];
    for(const h of helpers) for(const arrow of ["<- ",""])
      options.push("rewrite "+arrow+"law"+h.id+"; cbn; ");
    for(const l of goals) for(const x of l.vars.slice().reverse()){
      const branch=i=>"first [ "+options.map((t,k)=>{
        const alternatives=(i?inductionSteps:[""]).map((step,j)=>
          step+'match goal with |- ?v = ?v => idtac "hit '+[l.id,x,i,k,j].join(" ")+'"; reflexivity end');
        return "solve [ "+t+"first [ "+alternatives.join(" | ")+" ] ]";
      }).join("\n | ")+" | idtac ]";
      src+="Goal "+l.statement+".\nProof.\n"+intro(l,x)+"; cbn; [ "+branch(0)+" | "+branch(1)+" ].\nAbort.\n";
    }
    const hits=new Map();
    for(const m of compile("Probe",src).matchAll(/^hit (\d+) ([XYZ]) ([01]) (\d+) ([012])$/gm))
      hits.set(m[1]+m[2]+m[3],{k:Number(m[4]),j:Number(m[5])});
    const found=[];
    for(const l of goals){
      let best;
      for(const x of l.vars.slice().reverse()){
        const steps=[0,1].map(i=>hits.get(l.id+x+i));
        if(steps.includes(undefined)) continue;
        const used=steps.map(({k})=>k?helpers[Math.floor((k-1)/2)].id:null);
        const cost=steps.filter(s=>s.k).length;
        if(best && best.cost<=cost) continue;
        const script="Lemma law"+l.id+" : "+l.statement+".\nProof.\n  "+intro(l,x)+".\n"+
          steps.map(({k,j})=>"  - cbn; "+options[k]+inductionSteps[j]+"reflexivity.\n").join("")+"Qed.\n\n";
        best={...l,x,used,cost,script};
      }
      if(best) found.push(best);
    }
    return found;
  }
  // Compose two exact term matches, allowing either equality to be reversed.
  // Instantiate binders explicitly, even when a helper lists them differently.
  function compose(goal,helpers){
    const edges=helpers.flatMap(h=>[false,true].map(reverse=>({
      from:reverse?h.b:h.a,to:reverse?h.a:h.b,id:h.id,
      tactic:"  - "+(reverse?"symmetry; ":"")+"exact (law"+h.id+" "+h.vars.join(" ")+").\n"
    })));
    for(const left of edges){
      if(left.from!==goal.a) continue;
      const right=edges.find(e=>e.from===left.to && e.to===goal.b);
      if(!right) continue;
      const script="Lemma law"+goal.id+" : "+goal.statement+".\nProof.\n  intros "+
        goal.vars.join(" ")+"; transitivity "+term(left.to)+".\n"+
        left.tactic+right.tactic+"Qed.\n\n";
      return {...goal,via:left.to,used:[left.id,right.id],cost:2,script};
    }
  }
  const scripts=ls=>ls.map(l=>l.script).join("");
  // Freeze the helper set for each round, so every edge points strictly
  // backwards. Stop at a fixed point or when the candidate pool is empty.
  const proved=[], rounds=[];
  let open=laws;
  while(open.length){
    let hits=probe(open,proved,scripts(proved));
    if(!hits.length) hits=open.map(l=>compose(l,proved)).filter(Boolean);
    if(!hits.length) break;
    for(const h of hits){
      h.round=rounds.length+1;
      h.depth=1+Math.max(-1,...h.used.filter(id=>id!==null).map(id=>proved.find(p=>p.id===id).depth));
    }
    rounds.push(hits.length);
    proved.push(...hits);
    open=open.filter(l=>!hits.some(h=>h.id===l.id));
    console.log("Round",rounds.length,hits.length,"proved,",open.length,"open");
  }
  const replay=preamble+scripts(proved);
  compile("PeanoLaws",replay);
  const audit=compile("AuditLaws",replay+proved.map(p=>"Print Assumptions law"+p.id+".\n").join(""));
  if((audit.match(/Closed under the global context/g)||[]).length!==proved.length)
    throw Error("Check assumptions of generated proofs: "+audit);
  fs.writeFileSync(dir+"/site/PeanoLaws.v",replay);
  fs.writeFileSync(dir+"/site/proofs.json",JSON.stringify({theory,total:laws.length,proved,rounds,open,preamble}));
  for(const l of open) console.log("Open",l.id,l.a,"=",l.b);

}

Object.defineProperty(globalThis,"obj3",{set(fn){
  setImmediate(()=>{
    const err=fn("I"+require("../_build/site/library.json")[0].text);
    if(err) throw Error(err);
    search(discover(explore(fn,5,2).groups));
  });
}});
require("../_build/site/obj3.js");
