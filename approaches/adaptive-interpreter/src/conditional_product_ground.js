// SG-038: obstruction-supported conditional product Grounds.
// A source may become a product of independent exact fibers after one observation.
function makeConditionalProduct(P,A){
"use strict";
const bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses});
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=4096&&Array.isArray(s.clauses)&&s.clauses.length<=50000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=3&&c.every(l=>Number.isInteger(l)&&l&&Math.abs(l)<=s.n));
const charge=s=>P.length(s)-1;
const holds=(s,w)=>Array.isArray(w)&&w.length===s.n&&w.every(b=>b===0||b===1)&&s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0)));
const identical=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
// Original clause order is preserved inside each component. This is a
// reconstructed exact identity, never a heuristic inference of independence.
function partition(s,v,b){
 if(!valid(s)||!Number.isInteger(v)||v<1||v>s.n||![0,1].includes(b))throw Error("partition");
 const clauses=[],parent=Array.from({length:s.n+1},(_,i)=>i),active=new Set(),cost=charge(s);
 const find=x=>{while(parent[x]!==x)x=parent[x]=parent[parent[x]];return x};
 for(const c of s.clauses){
  if(c.some(l=>Math.abs(l)===v&&Number(l>0)===b))continue;
  const d=c.filter(l=>Math.abs(l)!==v);
  if(!d.length)return {bit:b,empty:true,active:0,largest:0,components:[],cost};
  const ids=[...new Set(d.map(Math.abs))];ids.forEach(x=>active.add(x));
  for(let i=1;i<ids.length;i++)parent[find(ids[i])]=find(ids[0]);
  clauses.push(d);
 }
 const groups=new Map();
 for(const c of clauses){const root=find(Math.abs(c[0])),g=groups.get(root)||[];g.push(c);groups.set(root,g);}
 const components=[];
 for(const rows of groups.values()){
  const variables=[...new Set(rows.flatMap(c=>c.map(Math.abs)))].sort((a,b)=>a-b);
  const ids=new Map(variables.map((x,i)=>[x,i+1]));
  components.push({variables,source:{kind:"cnf",n:variables.length,clauses:rows.map(c=>c.map(l=>Math.sign(l)*ids.get(Math.abs(l))))}});
 }
 components.sort((a,b)=>a.variables[0]-b.variables[0]);
 return {bit:b,empty:false,active:active.size,largest:Math.max(0,...components.map(c=>c.variables.length)),components,cost};
}
function select(s,gate,{maxCandidates=24,fraction=0.75,earlyStop=true}={}){
 if(!valid(s)||gate?.status!=="OBSTRUCTION"||!Array.isArray(gate.cores)||!gate.cores.length||!Number.isInteger(maxCandidates)||maxCandidates<1||maxCandidates>s.n||typeof fraction!=="number"||!Number.isFinite(fraction)||fraction<=0||fraction>1||typeof earlyStop!=="boolean")throw Error("selection options");
 const support=[...new Set(gate.cores.flatMap(c=>c.support))],degree=new Uint32Array(s.n+1),active=new Set();
 let work=0;
 for(const c of s.clauses){work+=c.length+1;for(const l of c){degree[Math.abs(l)]++;active.add(Math.abs(l));work++;}}
 support.sort((a,b)=>degree[b]-degree[a]||a-b);
 let best=null,probes=[];
 for(const v of support.slice(0,maxCandidates)){
  const a=partition(s,v,0),b=partition(s,v,1);work+=a.cost+b.cost;
  const worst=Math.max(a.largest,b.largest),count=a.components.length+b.components.length;
  const q={pivot:v,worst,components:count,branches:[{bit:0,active:a.active,largest:a.largest,count:a.components.length,empty:a.empty},{bit:1,active:b.active,largest:b.largest,count:b.components.length,empty:b.empty}]};
  probes.push(q);
  if(!best||worst<best.worst||worst===best.worst&&count>best.components||worst===best.worst&&count===best.components&&v<best.pivot)best=q;
  // A strong structural certificate is enough to navigate. Do not insist
  // on finding an optimal pivot before executing an already useful Ground.
  if(earlyStop&&best.worst<=Math.floor(Math.sqrt(active.size))&&best.components>=4)break;
 }
 return {status:best&&best.worst<=Math.floor(fraction*active.size)?"admitted":"no-useful-section",
  options:{maxCandidates,fraction,earlyStop},candidateCount:probes.length,totalSupport:support.length,
  active:active.size,selection:best,probes,work};
}
function run(s,reduced,gate,{work=P.cap(s),seed=33033,maxCandidates=24,fraction=0.75,earlyStop=true}={}){
 if(!valid(s)||!valid(reduced)||s.n!==reduced.n||!Number.isSafeInteger(work)||work<0||work>P.cap(s)||!Number.isInteger(seed)||seed<0||seed>4294967295)throw Error("options");
 const source=bind(s),reducedSource=bind(reduced),a={};let used=0;
 const fail=(reason,extra={})=>({source,reducedSource,gate,status:"UNKNOWN",reason,...extra,metrics:{work:used,cap:work}});
 if(!A.verify(reduced,gate,work,a))return fail("unqualified-gate");
 used+=a.work??0;
 const plan=select(s,gate,{maxCandidates:Math.min(maxCandidates,s.n),fraction,earlyStop});
 if(used+plan.work>work)return fail("selection-work");
 used+=plan.work;
 if(plan.status!=="admitted")return fail("no-useful-section",{plan});
 const pivot=plan.selection.pivot,branches=[],reserve=Math.min(charge(s),Math.max(0,work-used));
 const order=plan.selection.branches.slice().sort((a,b)=>a.largest-b.largest||a.bit-b.bit).map(x=>x.bit);
 for(let i=0;i<order.length;i++){
  const bit=order[i],t=partition(s,pivot,bit);
  if(used+t.cost>work)return fail("partition-work",{plan,branches});
  used+=t.cost;
  if(t.empty){branches.push({bit,status:"UNSAT",empty:true,components:[]});continue;}
  const rows=[],w=Array(s.n).fill(0);w[pivot-1]=bit;
  let negative=false,unknown=false;
  const ordered=t.components.slice().sort((a,b)=>a.variables.length-b.variables.length||a.variables[0]-b.variables[0]);
  for(let j=0;j<ordered.length;j++){
   const c=ordered[j],room=Math.max(0,work-used-reserve),left=Math.max(1,ordered.length-j+1+(i===0?1:0));
   const allowance=Math.min(P.cap(c.source),Math.floor(room/left));
   const p=P.run(c.source,{work:allowance,seed,policy:"composed"});
   used+=p.metrics.work;rows.push({variables:c.variables,proof:p});
   if(p.status==="UNSAT"){negative=true;break;}
   if(p.status==="SAT")for(let q=0;q<c.variables.length;q++)w[c.variables[q]-1]=p.witness[q];
   else unknown=true;
  }
  const status=negative?"UNSAT":unknown||rows.length<t.components.length?"UNKNOWN":"SAT";
  branches.push({bit,status,components:rows});
  if(status==="SAT"){
   if(used+charge(s)>work)return fail("witness-work",{plan,branches});
   used+=charge(s);
   if(!holds(s,w))throw Error("reconstruction");
   return {source,reducedSource,gate,status:"SAT",pivot,plan,branches,witness:w,metrics:{work:used,cap:work}};
  }
 }
 return {source,reducedSource,gate,status:branches.length===2&&branches.every(b=>b.status==="UNSAT")?"UNSAT":"UNKNOWN",
  ...(branches.some(b=>b.status!=="UNSAT")?{reason:"incomplete-components"}:{}),pivot,plan,branches,metrics:{work:used,cap:work}};
}
function verify(s,reduced,r,work=P.cap(s),audit={}){
 audit.work=0;try{
 if(!valid(s)||!valid(reduced)||s.n!==reduced.n||!Number.isSafeInteger(work)||work<0||work>P.cap(s)||r?.source!==bind(s)||r.reducedSource!==bind(reduced)||!["SAT","UNSAT"].includes(r.status))return false;
 const a={};if(!A.verify(reduced,r.gate,work,a))return false;audit.work=a.work??0;
 const plan=select(s,r.gate,r.plan?.options);
 audit.work+=plan.work;
 if(plan.status!=="admitted"||!identical(plan,r.plan)||plan.selection.pivot!==r.pivot||!Array.isArray(r.branches)||r.branches.length<1||r.branches.length>2)return false;
 const seen=new Set();let yes=false;
 for(const branch of r.branches){
  if(![0,1].includes(branch.bit)||seen.has(branch.bit))return false;seen.add(branch.bit);
  const t=partition(s,r.pivot,branch.bit);audit.work+=t.cost;
  if(t.empty){if(branch.status!=="UNSAT"||branch.empty!==true||branch.components?.length!==0)return false;continue;}
  if(!Array.isArray(branch.components)||branch.components.length>t.components.length)return false;
  const components=new Map(t.components.map(c=>[c.variables.join(","),c])),w=Array(s.n).fill(0);w[r.pivot-1]=branch.bit;
  let negative=false,complete=0;
  for(const item of branch.components){
   const key=item?.variables?.join(","),c=components.get(key);
   if(!c||!identical(c.variables,item.variables))return false;
   components.delete(key);complete++;
   const b={};if(!["SAT","UNSAT"].includes(item.proof?.status)||!P.verify(c.source,item.proof,Math.min(P.cap(c.source),Math.max(0,work-audit.work)),b))return false;
   audit.work+=b.work??0;
   if(item.proof.status==="UNSAT"){negative=true;break;}
   for(let i=0;i<c.variables.length;i++)w[c.variables[i]-1]=item.proof.witness[i];
  }
  if(negative){if(branch.status!=="UNSAT")return false;continue;}
  if(complete!==t.components.length||branch.status!=="SAT"||!holds(s,w))return false;
  yes=true;audit.work+=charge(s);
  if(r.status!=="SAT"||!Array.isArray(r.witness)||!identical(r.witness,w))return false;
 }
 return audit.work<=work&&(r.status==="SAT"?yes:r.branches.length===2&&seen.size===2&&!yes);
 }catch{return false;}
}
function verifyRefusal(s,reduced,r,work=P.cap(s),audit={}){
 audit.work=0;try{
  if(!valid(s)||!valid(reduced)||r?.status!=="UNKNOWN"||r.reason!=="no-useful-section"||r.source!==bind(s)||r.reducedSource!==bind(reduced))return false;
  const a={};if(!A.verify(reduced,r.gate,work,a))return false;
  const p=select(s,r.gate,r.plan?.options);audit.work=(a.work??0)+p.work;
  return audit.work<=work&&p.status==="no-useful-section"&&identical(p,r.plan);
 }catch{return false;}
}
return {partition,select,run,verify,verifyRefusal};
}
module.exports=makeConditionalProduct(require('./intention_portfolio.js'),require('./language_obstruction.js'));
