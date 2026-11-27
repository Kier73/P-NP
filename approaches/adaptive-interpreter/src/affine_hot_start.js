// SG-040: direct proof-qualified affine hot start, without unrelated Horn-language admission.
function makeDirect(P,H,G,S){
"use strict";
const bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses});
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),charge=s=>P.length(s)-1;
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=4096&&Array.isArray(s.clauses)&&s.clauses.length<=50000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=3&&c.every(l=>Number.isInteger(l)&&l&&Math.abs(l)<=s.n));
const holds=(s,w)=>Array.isArray(w)&&w.length===s.n&&w.every(b=>b===0||b===1)&&s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0)));
function selected(s,formation,{maxCandidates=24,fraction=0.75,earlyStop=true}={}){
 const pairs=formation.derived?.pairs;if(!pairs?.length)throw Error("missing binary consequence");
 const support=[...new Set(pairs.flatMap(r=>[r.a,r.b]).map(v=>formation.quotient.variableMap[v-1]))].sort((a,b)=>a-b);
 // SG-038 expects the candidate-support record shape; this is an internal
 // adapter, NOT a Horn obstruction certificate. Every support coordinate
 // is justified instead by the independently checked GF(2) proof DAG.
 const q=G.select(formation.quotient.quotient,{status:"OBSTRUCTION",cores:[{support}]},
   {maxCandidates:Math.min(maxCandidates,formation.quotient.quotient.n),fraction,earlyStop});
 return {...q,candidateBasis:{kind:"source-derived-affine",support,pairs:pairs.length},
  options:{maxCandidates,fraction,earlyStop}};
}
function run(s,{work=P.cap(s),seed=33033,maxCandidates=24,fraction=0.75,earlyStop=true}={}){
 if(!valid(s)||!Number.isSafeInteger(work)||work<0||work>P.cap(s)||!Number.isInteger(seed)||seed<0||seed>4294967295||!Number.isInteger(maxCandidates)||maxCandidates<1||maxCandidates>s.n)throw Error("options");
 const source=bind(s);let used=0;
 const refuse=(reason,rest={})=>({source,status:"UNKNOWN",reason,...rest,metrics:{work:used,cap:work}});
 const formation=H.form(s);if(used+formation.metrics.work>work)return refuse("formation-budget");used+=formation.metrics.work;
 if(["local-conflict","affine-conflict"].includes(formation.status))
  return {source,status:"UNSAT",method:"direct-affine-conflict",formation,metrics:{work:used,cap:work}};
 if(formation.status!=="formed")return refuse("no-derived-binary-ground",{formation});
 const plan=selected(s,formation,{maxCandidates,fraction,earlyStop});
 if(used+plan.work>work)return refuse("separator-budget",{formation});used+=plan.work;
 if(plan.status!=="admitted")return refuse("no-useful-affine-section",{formation,plan});
 const pivot=plan.selection.pivot,branches=[],reserve=Math.min(charge(s),Math.max(0,work-used));
 const order=plan.selection.branches.slice().sort((a,b)=>a.largest-b.largest||a.bit-b.bit).map(b=>b.bit);
 for(let i=0;i<order.length;i++){
  const value=order[i],t=G.partition(formation.quotient.quotient,pivot,value);
  if(used+t.cost>work)return refuse("partition-budget",{formation,plan,branches});used+=t.cost;
  if(t.empty){branches.push({value,status:"UNSAT",empty:true,components:[]});continue;}
  let comparisons=0;
  const ordered=t.components.slice().sort((a,b)=>{
   comparisons++;return b.source.clauses.length*a.variables.length-a.source.clauses.length*b.variables.length||a.variables.length-b.variables.length||a.variables[0]-b.variables[0];
  });
  if(used+comparisons>work)return refuse("ordering-budget",{formation,plan,branches});used+=comparisons;
  const rows=[],qWitness=Array(formation.quotient.quotient.n).fill(0);qWitness[pivot-1]=value;
  let negative=false,unknown=false;
  for(let j=0;j<ordered.length;j++){
   const c=ordered[j],room=Math.max(0,work-used-reserve),left=Math.max(1,ordered.length-j+1+(i===0?1:0));
   const allowance=Math.min(P.cap(c.source),Math.floor(room/left));
   const r=P.run(c.source,{policy:"composed",seed,work:allowance});
   used+=r.metrics.work;rows.push({variables:c.variables,proof:r});
   if(r.status==="UNSAT"){negative=true;break;}
   if(r.status==="SAT")for(let k=0;k<c.variables.length;k++)qWitness[c.variables[k]-1]=r.witness[k];
   else unknown=true;
  }
  const status=negative?"UNSAT":unknown||rows.length<t.components.length?"UNKNOWN":"SAT";
  branches.push({value,status,components:rows});
  if(status==="SAT"){
   if(used+charge(s)>work)return refuse("witness-budget",{formation,plan,branches});
   const witness=S.lift(formation.quotient,qWitness);used+=charge(s);
   if(!holds(s,witness))throw Error("direct witness reconstruction");
   return {source,status:"SAT",formation,plan,pivot,branches,witness,metrics:{work:used,cap:work}};
  }
 }
 const status=branches.length===2&&branches.every(b=>b.status==="UNSAT")?"UNSAT":"UNKNOWN";
 return {source,status,...(status==="UNKNOWN"?{reason:"incomplete-factors"}:{}),formation,plan,pivot,branches,metrics:{work:used,cap:work}};
}
function verify(s,r,work=P.cap(s),audit={}){
 audit.work=0;try{
 if(!valid(s)||!Number.isSafeInteger(work)||work<0||work>P.cap(s)||r?.source!==bind(s)||!["SAT","UNSAT"].includes(r.status))return false;
 const a={};if(!H.verifyForm(s,r.formation,work,a))return false;audit.work=a.work??0;
 if(["local-conflict","affine-conflict"].includes(r.formation.status))
  return r.status==="UNSAT"&&r.method==="direct-affine-conflict"&&audit.work<=work;
 if(r.formation.status!=="formed")return false;
 const plan=selected(s,r.formation,r.plan?.options);audit.work+=plan.work;
 if(plan.status!=="admitted"||!same(plan,r.plan)||plan.selection.pivot!==r.pivot||!Array.isArray(r.branches)||r.branches.length<1||r.branches.length>2)return false;
 let positive=false;const seen=new Set();
 for(const branch of r.branches){
  if(![0,1].includes(branch.value)||seen.has(branch.value))return false;seen.add(branch.value);
  const t=G.partition(r.formation.quotient.quotient,r.pivot,branch.value);audit.work+=t.cost;
  if(t.empty){if(branch.status!=="UNSAT"||branch.empty!==true||branch.components?.length!==0)return false;continue;}
  if(!Array.isArray(branch.components)||branch.components.length>t.components.length)return false;
  const pending=new Map(t.components.map(c=>[c.variables.join(","),c])),qWitness=Array(r.formation.quotient.quotient.n).fill(0);qWitness[r.pivot-1]=branch.value;
  let negative=false,complete=0;
  for(const item of branch.components){
   const key=item?.variables?.join(","),c=pending.get(key);
   if(!c||!same(c.variables,item.variables))return false;pending.delete(key);complete++;
   const a={};if(!["SAT","UNSAT"].includes(item.proof?.status)||!P.verify(c.source,item.proof,Math.min(P.cap(c.source),Math.max(0,work-audit.work)),a))return false;
   audit.work+=a.work??0;
   if(item.proof.status==="UNSAT"){negative=true;break;}
   for(let i=0;i<c.variables.length;i++)qWitness[c.variables[i]-1]=item.proof.witness[i];
  }
  if(negative){if(branch.status!=="UNSAT")return false;continue;}
  if(complete!==t.components.length||branch.status!=="SAT")return false;
  positive=true;const w=S.lift(r.formation.quotient,qWitness);audit.work+=charge(s);
  if(r.status!=="SAT"||!same(w,r.witness)||!holds(s,w))return false;
 }
 return audit.work<=work&&(r.status==="SAT"?positive:r.branches.length===2&&seen.size===2&&!positive);
 }catch{return false;}
}
function verifyRefusal(s,r,work=P.cap(s),audit={}){
 audit.work=0;try{
 if(!valid(s)||r?.source!==bind(s)||r.status!=="UNKNOWN")return false;
 const a={};if(!H.verifyForm(s,r.formation,work,a))return false;audit.work=a.work??0;
 if(r.reason==="no-derived-binary-ground")return r.formation.status==="no-binary-consequence";
 if(r.reason!=="no-useful-affine-section"||r.formation.status!=="formed")return false;
 const p=selected(s,r.formation,r.plan?.options);audit.work+=p.work;
 return audit.work<=work&&p.status==="no-useful-section"&&same(p,r.plan);
 }catch{return false;}
}
return {run,verify,verifyRefusal,selected};
}
module.exports=makeDirect(require('./intention_portfolio.js'),require('./higher_affine_ground.js'),require('./conditional_product_ground.js'),require('./symbolic_separator_ground.js'));
