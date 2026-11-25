// SG-039: qualified affine coordinate quotient and symbolic conditional products.
function makeSymbolic(P,A,G){
"use strict";
const bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses});
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=4096&&Array.isArray(s.clauses)&&s.clauses.length<=50000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=3&&c.every(l=>Number.isInteger(l)&&l&&Math.abs(l)<=s.n));
const charge=s=>P.length(s)-1,canon=c=>[...new Set(c)].sort((a,b)=>a-b);
const holds=(s,w)=>Array.isArray(w)&&w.length===s.n&&w.every(v=>v===0||v===1)&&s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0)));
function form(s){
 if(!valid(s))throw Error("source");
 const pairs=new Map();let work=charge(s)+s.n;
 for(let i=0;i<s.clauses.length;i++){
  const c=s.clauses[i];if(c.length!==2||Math.abs(c[0])===Math.abs(c[1]))continue;
  let a=c[0],b=c[1];if(Math.abs(a)>Math.abs(b))[a,b]=[b,a];
  const u=Math.abs(a),v=Math.abs(b),key=u+","+v,old=pairs.get(key)||{a:u,b:v,ids:[-1,-1,-1,-1]};
  const sign=a>0?(b>0?0:1):(b>0?2:3);
  if(old.ids[sign]<0)old.ids[sign]=i;
  pairs.set(key,old);work+=3;
 }
 const parent=Array.from({length:s.n+1},(_,i)=>i),offset=Array(s.n+1).fill(0),equations=[];
 function find(i){if(parent[i]===i)return[i,0];const [r,p]=find(parent[i]);offset[i]^=p;parent[i]=r;return[r,offset[i]];}
 function join(a,b,parity,clauses){
  const [ra,pa]=find(a),[rb,pb]=find(b),z=pa^pb^parity;work+=4;
  if(ra===rb)return z===0;
  if(ra<rb){parent[rb]=ra;offset[rb]=z;}else{parent[ra]=rb;offset[ra]=z;}
  equations.push({a,b,parity,clauses});return true;
 }
 for(const q of [...pairs.values()].sort((x,y)=>x.a-y.a||x.b-y.b)){
  if(q.ids[1]>=0&&q.ids[2]>=0&&!join(q.a,q.b,0,[q.ids[1],q.ids[2]]))
   return {status:"inconsistent-affine",source:bind(s),equations,conflict:{a:q.a,b:q.b,parity:0,clauses:[q.ids[1],q.ids[2]]},work};
  if(q.ids[0]>=0&&q.ids[3]>=0&&!join(q.a,q.b,1,[q.ids[0],q.ids[3]]))
   return {status:"inconsistent-affine",source:bind(s),equations,conflict:{a:q.a,b:q.b,parity:1,clauses:[q.ids[0],q.ids[3]]},work};
 }
 const roots=[],map={},offsets=[];
 for(let v=1;v<=s.n;v++){const [r,z]=find(v);map[v]=r;offsets.push(z);if(r===v)roots.push(v);work++;}
 const ids=new Map(roots.map((r,i)=>[r,i+1])),clauseMap=new Map();
 for(const row of s.clauses){
  const c=canon(row.map(l=>{const v=Math.abs(l),pos=(l>0)!==Boolean(offsets[v-1]);return (pos?1:-1)*ids.get(map[v]);}));
  work+=row.length+1;if(c.some(l=>c.includes(-l)))continue;
  clauseMap.set(c.join(","),c);
 }
 return {status:equations.length?"formed":"no-affine-ground",source:bind(s),equations,
  roots,offsets,variableMap:Array.from({length:s.n},(_,i)=>ids.get(map[i+1])),
  quotient:{kind:"cnf",n:roots.length,clauses:[...clauseMap.values()]},work};
}
function candidates(s,gate,formation){
 const adj=Array.from({length:s.n+1},()=>new Set());let work=0;
 for(const c of s.clauses){const vs=[...new Set(c.map(Math.abs))];work+=vs.length*vs.length+1;
  for(const v of vs)for(const u of vs)if(v!==u)adj[v].add(u);}
 const seeds=new Set(gate.cores.flatMap(c=>c.support));let reach=new Set(seeds);
 for(let step=0;step<2;step++){const q=new Set(reach);for(const v of reach)for(const u of adj[v])q.add(u);reach=q;work+=reach.size;}
 return {coordinates:[...new Set([...reach].map(v=>formation.variableMap[v-1]))].sort((a,b)=>a-b),
  reachable:reach.size,seeds:seeds.size,work};
}
function select(s,gate,formation,{maxCandidates=24,fraction=0.75,earlyStop=true}={}){
 if(!valid(s)||gate?.status!=="OBSTRUCTION"||formation?.status!=="formed"||!Number.isInteger(maxCandidates)||maxCandidates<1||maxCandidates>s.n||typeof fraction!=="number"||!Number.isFinite(fraction)||fraction<=0||fraction>1||typeof earlyStop!=="boolean")throw Error("selection options");
 const h=candidates(s,gate,formation),hint={status:"OBSTRUCTION",cores:[{support:h.coordinates}]};
 const r=G.select(formation.quotient,hint,{maxCandidates:Math.min(maxCandidates,formation.quotient.n),fraction,earlyStop});
 return {...r,options:{maxCandidates,fraction,earlyStop},candidateSource:{count:h.coordinates.length,reachable:h.reachable,seeds:h.seeds},work:r.work+h.work};
}
function lift(f,w){return f.variableMap.map((v,i)=>w[v-1]^f.offsets[i]);}
function run(s,reduced,gate,{work=P.cap(s),seed=33033,maxCandidates=24,fraction=0.75,earlyStop=true}={}){
 if(!valid(s)||!valid(reduced)||s.n!==reduced.n||!Number.isSafeInteger(work)||work<0||work>P.cap(s)||!Number.isInteger(seed)||seed<0||seed>4294967295||!Number.isInteger(maxCandidates)||maxCandidates<1||maxCandidates>s.n)throw Error("options");
 const source=bind(s),reducedSource=bind(reduced);let used=0;
 const fail=(reason,more={})=>({source,reducedSource,gate,status:"UNKNOWN",reason,...more,metrics:{work:used,cap:work}});
 const audit={};if(!A.verify(reduced,gate,work,audit))return fail("unqualified-gate");used+=audit.work??0;
 const f=form(s);if(used+f.work>work)return fail("affine-work");used+=f.work;
 if(f.status==="inconsistent-affine")return {source,reducedSource,gate,status:"UNSAT",method:"affine-conflict",formation:f,metrics:{work:used,cap:work}};
 if(f.status!=="formed")return fail("no-affine-ground",{formation:f});
 const plan=select(s,gate,f,{maxCandidates,fraction,earlyStop});
 if(used+plan.work>work)return fail("selection-work",{formation:f});used+=plan.work;
 if(plan.status!=="admitted")return fail("no-useful-symbolic-section",{formation:f,plan});
 const pivot=plan.selection.pivot,branches=[],reserve=Math.min(charge(s),Math.max(0,work-used));
 const order=plan.selection.branches.slice().sort((a,b)=>a.largest-b.largest||a.bit-b.bit).map(x=>x.bit);
 for(let i=0;i<order.length;i++){
  const bit=order[i],t=G.partition(f.quotient,pivot,bit);
  if(used+t.cost>work)return fail("partition-work",{formation:f,plan,branches});
  used+=t.cost;
  if(t.empty){branches.push({bit,status:"UNSAT",empty:true,components:[]});continue;}
  const rows=[],qWitness=Array(f.quotient.n).fill(0);qWitness[pivot-1]=bit;
  let negative=false,unknown=false;
  const ordered=t.components.slice().sort((a,b)=>a.variables.length-b.variables.length||a.variables[0]-b.variables[0]);
  for(let j=0;j<ordered.length;j++){
   const c=ordered[j],room=Math.max(0,work-used-reserve);
   const left=Math.max(1,ordered.length-j+1+(i===0?1:0));
   const allowance=Math.min(P.cap(c.source),Math.floor(room/left));
   const q=P.run(c.source,{work:allowance,seed,policy:"composed"});
   used+=q.metrics.work;rows.push({variables:c.variables,proof:q});
   if(q.status==="UNSAT"){negative=true;break;}
   if(q.status==="SAT")for(let k=0;k<c.variables.length;k++)qWitness[c.variables[k]-1]=q.witness[k];
   else unknown=true;
  }
  const status=negative?"UNSAT":unknown||rows.length<t.components.length?"UNKNOWN":"SAT";
  branches.push({bit,status,components:rows});
  if(status==="SAT"){
   if(used+charge(s)>work)return fail("witness-work",{formation:f,plan,branches});
   const witness=lift(f,qWitness);used+=charge(s);
   if(!holds(s,witness))throw Error("failed symbolic reconstruction");
   return {source,reducedSource,gate,status:"SAT",formation:f,plan,pivot,branches,witness,metrics:{work:used,cap:work}};
  }
 }
 const status=branches.length===2&&branches.every(b=>b.status==="UNSAT")?"UNSAT":"UNKNOWN";
 return {source,reducedSource,gate,status,...(status==="UNKNOWN"?{reason:"incomplete-symbolic-factors"}:{}),formation:f,plan,pivot,branches,metrics:{work:used,cap:work}};
}
function verify(s,reduced,r,work=P.cap(s),audit={}){
 audit.work=0;try{
 if(!valid(s)||!valid(reduced)||s.n!==reduced.n||!Number.isSafeInteger(work)||work<0||work>P.cap(s)||r?.source!==bind(s)||r.reducedSource!==bind(reduced)||!["SAT","UNSAT"].includes(r.status))return false;
 const a={};if(!A.verify(reduced,r.gate,work,a))return false;audit.work=a.work??0;
 const f=form(s);audit.work+=f.work;
 if(!same(f,r.formation))return false;
 if(f.status==="inconsistent-affine")return r.status==="UNSAT"&&r.method==="affine-conflict"&&audit.work<=work;
 if(f.status!=="formed")return false;
 const plan=select(s,r.gate,f,r.plan?.options);audit.work+=plan.work;
 if(plan.status!=="admitted"||!same(plan,r.plan)||plan.selection.pivot!==r.pivot||!Array.isArray(r.branches)||r.branches.length<1||r.branches.length>2)return false;
 const seen=new Set();let positive=false;
 for(const branch of r.branches){
  if(![0,1].includes(branch.bit)||seen.has(branch.bit))return false;seen.add(branch.bit);
  const t=G.partition(f.quotient,r.pivot,branch.bit);audit.work+=t.cost;
  if(t.empty){if(branch.status!=="UNSAT"||branch.empty!==true||branch.components?.length!==0)return false;continue;}
  if(!Array.isArray(branch.components)||branch.components.length>t.components.length)return false;
  const pending=new Map(t.components.map(c=>[c.variables.join(","),c])),qWitness=Array(f.quotient.n).fill(0);qWitness[r.pivot-1]=branch.bit;
  let negative=false,complete=0;
  for(const item of branch.components){
   const key=item?.variables?.join(","),c=pending.get(key);
   if(!c||!same(c.variables,item.variables))return false;pending.delete(key);complete++;
   const b={};if(!["SAT","UNSAT"].includes(item.proof?.status)||!P.verify(c.source,item.proof,Math.min(P.cap(c.source),Math.max(0,work-audit.work)),b))return false;
   audit.work+=b.work??0;
   if(item.proof.status==="UNSAT"){negative=true;break;}
   for(let i=0;i<c.variables.length;i++)qWitness[c.variables[i]-1]=item.proof.witness[i];
  }
  if(negative){if(branch.status!=="UNSAT")return false;continue;}
  if(complete!==t.components.length||branch.status!=="SAT")return false;
  positive=true;const witness=lift(f,qWitness);audit.work+=charge(s);
  if(r.status!=="SAT"||!same(witness,r.witness)||!holds(s,witness))return false;
 }
 return audit.work<=work&&(r.status==="SAT"?positive:r.branches.length===2&&seen.size===2&&!positive);
 }catch{return false;}
}
function verifyRefusal(s,reduced,r,work=P.cap(s),audit={}){
 audit.work=0;try{
 if(!valid(s)||!valid(reduced)||r?.status!=="UNKNOWN"||r.source!==bind(s)||r.reducedSource!==bind(reduced))return false;
 const a={};if(!A.verify(reduced,r.gate,work,a))return false;audit.work=a.work??0;
 const f=form(s);audit.work+=f.work;
 if(r.reason==="no-affine-ground")return f.status==="no-affine-ground"&&same(f,r.formation)&&audit.work<=work;
 if(r.reason!=="no-useful-symbolic-section"||f.status!=="formed"||!same(f,r.formation))return false;
 const p=select(s,r.gate,f,r.plan?.options);audit.work+=p.work;
 return audit.work<=work&&p.status==="no-useful-section"&&same(p,r.plan);
 }catch{return false;}
}
return {form,candidates,select,lift,run,verify,verifyRefusal};
}
module.exports=makeSymbolic(require('./intention_portfolio.js'),require('./language_obstruction.js'),require('./conditional_product_ground.js'));
