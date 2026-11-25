// SG-040: proof-producing local affine consequences, GF(2) closure and quotient navigation.
function makeHigher(P,A,G,S){
"use strict";
const bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=4096&&Array.isArray(s.clauses)&&s.clauses.length<=50000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=3&&c.every(l=>Number.isInteger(l)&&l&&Math.abs(l)<=s.n));
const canon=c=>[...new Set(c)].sort((a,b)=>a-b),bit=v=>1n<<BigInt(v),charge=s=>P.length(s)-1;
const holds=(s,w)=>Array.isArray(w)&&w.length===s.n&&w.every(b=>b===0||b===1)&&s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0)));
function extract(s){
 if(!valid(s))throw Error("source");
 const groups=new Map();let work=charge(s);
 for(let i=0;i<s.clauses.length;i++){const scope=canon(s.clauses[i].map(Math.abs)),key=scope.join(",");let g=groups.get(key);
  if(!g){g={scope,clauses:[]};groups.set(key,g);}
  g.clauses.push(i);work+=s.clauses[i].length+2;}
 const rows=[];let inconsistent=null,examined=0;
 for(const g of groups.values()){
  const {scope,clauses}=g,k=scope.length,allow=[];
  for(let a=0;a<(1<<k);a++){let trueCount=0;
   for(const id of clauses){let row=s.clauses[id],yes=false;
    for(const l of row){const j=scope.indexOf(Math.abs(l));work++;if(((a>>j)&1)===Number(l>0)){yes=true;break;}}
    if(yes)trueCount++;
   }
   if(trueCount===clauses.length)allow.push(a);
  }
  examined++;
  if(!allow.length){inconsistent={scope,clauses};break;}
  for(let m=1;m<(1<<k);m++){
   let want=null,validRow=true;
   for(const a of allow){let x=a&m,par=0;while(x){par^=1;x&=x-1;}work++;
    if(want===null)want=par;else if(want!==par){validRow=false;break;}
   }
   if(validRow){let variables=0n;for(let j=0;j<k;j++)if(m>>j&1)variables|=bit(scope[j]);
    rows.push({scope,clauses,mask:m,rhs:want,variables:String(variables)});}
  }
 }
 return {rows,work,examined,scopeCount:groups.size,inconsistent};
}
function closure(s,scan){
 let work=0,rank=0,conflict=null,basis=new Map();
 for(let j=0;j<scan.rows.length;j++){
  const p=scan.rows[j];let v=BigInt(p.variables),rhs=p.rhs,source=bit(j+1);
  while(v){const pivot=v.toString(2).length-1,w=basis.get(pivot);work++;
   if(!w){basis.set(pivot,{v,rhs,source});rank++;break;}
   v^=w.v;rhs^=w.rhs;source^=w.source;
  }
  if(!v&&rhs){conflict={localRows:bits(source)};break;}
 }
 function bits(value){const out=[];let i=0;while(value){if(value&1n)out.push(i-1);value>>=1n;i++;}return out;}
 if(conflict)return {status:"affine-conflict",rank,work,conflict,pairs:[]};
 const pivots=[...basis.keys()].sort((a,b)=>a-b);
 for(const p of pivots){const row=basis.get(p);for(const q of pivots){if(q>=p)break;if(row.v&bit(q)){const b=basis.get(q);row.v^=b.v;row.rhs^=b.rhs;row.source^=b.source;work++;}}}
 const signatures=new Map();
 for(let v=1;v<=s.n;v++){
  const b=basis.get(v),sig=b?(b.v^bit(v)):bit(v),rhs=b?b.rhs:0,source=b?b.source:0n,key=String(sig);
  let g=signatures.get(key);if(!g){g=[];signatures.set(key,g);}g.push({v,rhs,source});work++;
 }
 const pairs=[];
 for(const group of signatures.values()){if(group.length<2)continue;let root=group[0];
  for(let i=1;i<group.length;i++){
   const q=group[i],trace=bits(root.source^q.source);
   pairs.push({a:root.v,b:q.v,parity:root.rhs^q.rhs,localRows:trace});work+=trace.length+1;
  }
 }
 return {status:pairs.length?"formed":"no-binary-consequence",rank,work,pairs};
}
function build(s,scan,derived){
 let work=charge(s),parent=Array.from({length:s.n+1},(_,i)=>i),off=Array(s.n+1).fill(0);
 const find=v=>{if(parent[v]===v)return[v,0];const [r,p]=find(parent[v]);off[v]^=p;parent[v]=r;return [r,off[v]];};
 for(const q of derived.pairs){const [a,pa]=find(q.a),[b,pb]=find(q.b),z=pa^pb^q.parity;
  if(a===b){if(z)throw Error("derived contradiction");continue;}
  if(a<b){parent[b]=a;off[b]=z;}else{parent[a]=b;off[a]=z;}work+=4;
 }
 const roots=[],mapping=[],offsets=[],rootToId=new Map();
 for(let i=1;i<=s.n;i++){const [r,p]=find(i);if(!rootToId.has(r)){roots.push(r);rootToId.set(r,rootToId.size+1);}mapping.push(rootToId.get(r));offsets.push(p);work++;}
 const clauses=new Map();
 for(const row of s.clauses){
  const c=canon(row.map(l=>{const v=Math.abs(l),sign=(l>0)!==Boolean(offsets[v-1]);return (sign?1:-1)*mapping[v-1];}));
  work+=row.length+1;if(c.some(l=>c.includes(-l)))continue;clauses.set(c.join(","),c);
 }
 return {source:bind(s),status:"formed",variableMap:mapping,roots,offsets,quotient:{kind:"cnf",n:roots.length,clauses:[...clauses.values()]},work};
}
function form(s){
 const scan=extract(s),cost=scan.work;
 if(scan.inconsistent)return {status:"local-conflict",source:bind(s),scan,metrics:{work:cost},conflict:scan.inconsistent};
 const derived=closure(s,scan),used=cost+derived.work;
 if(derived.status==="affine-conflict")return {status:"affine-conflict",source:bind(s),scan,derived,metrics:{work:used}};
 if(derived.status!=="formed")return {status:"no-binary-consequence",source:bind(s),scan,derived,metrics:{work:used}};
 const q=build(s,scan,derived);
 return {status:"formed",source:bind(s),scan,derived,quotient:q,metrics:{work:used+q.work}};
}
function replayLocal(s,scan){
 if(!valid(s)||!Array.isArray(scan?.rows))return false;
 for(const r of scan.rows){
  const V=r.scope;if(!Array.isArray(V)||V.length>3||!V.every((v,i)=>Number.isInteger(v)&&v>=1&&v<=s.n&&(i===0||v>V[i-1]))||!Array.isArray(r.clauses)||!r.clauses.length||!Number.isInteger(r.mask)||r.mask<1||r.mask>=1<<V.length||![0,1].includes(r.rhs))return false;
  let mask=0n;for(let j=0;j<V.length;j++)if(r.mask>>j&1)mask|=bit(V[j]);if(String(mask)!==r.variables)return false;
  for(const id of r.clauses)if(!Number.isInteger(id)||id<0||id>=s.clauses.length||s.clauses[id].some(l=>!V.includes(Math.abs(l))))return false;
  for(let assignment=0;assignment<(1<<V.length);assignment++){
   let satisfies=true;for(const id of r.clauses){let sat=false;for(const l of s.clauses[id]){const j=V.indexOf(Math.abs(l));if(((assignment>>j)&1)===Number(l>0)){sat=true;break;}}if(!sat){satisfies=false;break;}}
   if(satisfies){let v=assignment&r.mask,p=0;while(v){v&=v-1;p^=1;}if(p!==r.rhs)return false;}
  }
 }
 return true;
}
function replayPairs(scan,pairs){
 if(!Array.isArray(pairs))return false;
 for(const e of pairs){if(!Number.isInteger(e.a)||!Number.isInteger(e.b)||e.a>=e.b||![0,1].includes(e.parity)||!Array.isArray(e.localRows))return false;
  let mask=0n,rhs=0;const seen=new Set();
  for(const i of e.localRows){if(!Number.isInteger(i)||i<0||i>=scan.rows.length||seen.has(i))return false;seen.add(i);let row=scan.rows[i];mask^=BigInt(row.variables);rhs^=row.rhs;}
  if(mask!==(bit(e.a)^bit(e.b))||rhs!==e.parity)return false;
 }
 return true;
}
function verifyForm(s,f,work=P.cap(s),audit={}){
 audit.work=0;try{
  if(!valid(s)||!Number.isSafeInteger(work)||work<0||work>P.cap(s)||f?.source!==bind(s))return false;
  const k=form(s);audit.work=k.metrics.work;
  if(audit.work>work||!same(k,f)||!replayLocal(s,f.scan))return false;
  if(f.status==="formed"&&!replayPairs(f.scan,f.derived.pairs))return false;
  if(f.status==="affine-conflict"){
   let mask=0n,rhs=0;
   for(const i of f.derived.conflict.localRows){const row=f.scan.rows[i];if(!row)return false;mask^=BigInt(row.variables);rhs^=row.rhs;}
   if(mask!==0n||rhs!==1)return false;
  }
  return true;
 }catch{return false;}
}
function run(s,reduced,gate,{work=P.cap(s),seed=33033,maxCandidates=24,fraction=0.75,earlyStop=true}={}){
 if(!valid(s)||!valid(reduced)||s.n!==reduced.n||!Number.isSafeInteger(work)||work<0||work>P.cap(s)||!Number.isInteger(seed)||seed<0||seed>4294967295||!Number.isInteger(maxCandidates)||maxCandidates<1||maxCandidates>s.n)throw Error("options");
 const source=bind(s),reducedSource=bind(reduced);let used=0;
 const refuse=(reason,more={})=>({source,reducedSource,gate,status:"UNKNOWN",reason,...more,metrics:{work:used,cap:work}});
 const a={};if(!A.verify(reduced,gate,work,a))return refuse("unqualified-gate");used+=a.work??0;
 const formation=form(s);if(used+formation.metrics.work>work)return refuse("higher-affine-work");used+=formation.metrics.work;
 if(["local-conflict","affine-conflict"].includes(formation.status))
  return {source,reducedSource,gate,status:"UNSAT",method:"higher-affine-conflict",formation,metrics:{work:used,cap:work}};
 if(formation.status!=="formed")return refuse("no-derived-binary-ground",{formation});
 const plan=S.select(s,gate,formation.quotient,{maxCandidates,fraction,earlyStop});
 if(used+plan.work>work)return refuse("higher-selection-work",{formation});
 used+=plan.work;
 if(plan.status!=="admitted")return refuse("no-useful-higher-section",{formation,plan});
 const pivot=plan.selection.pivot,branches=[],reserve=Math.min(charge(s),Math.max(0,work-used));
 const order=plan.selection.branches.slice().sort((a,b)=>a.largest-b.largest||a.bit-b.bit).map(x=>x.bit);
 for(let i=0;i<order.length;i++){
  const val=order[i],t=G.partition(formation.quotient.quotient,pivot,val);
  if(used+t.cost>work)return refuse("higher-partition-work",{formation,plan,branches});used+=t.cost;
  if(t.empty){branches.push({value:val,status:"UNSAT",empty:true,components:[]});continue;}
  const rows=[],w=Array(formation.quotient.quotient.n).fill(0);w[pivot-1]=val;
  let negative=false,unknown=false;
  let comparisons=0;
  const ordered=t.components.slice().sort((a,b)=>{
   comparisons++;
   return b.source.clauses.length*a.variables.length-a.source.clauses.length*b.variables.length||a.variables.length-b.variables.length||a.variables[0]-b.variables[0];
  });
  // Charge the actual number of comparisons in the source-derived factor ordering.
  if(used+comparisons>work)return refuse("higher-order-work",{formation,plan,branches});
  used+=comparisons;
  for(let j=0;j<ordered.length;j++){
   const c=ordered[j],room=Math.max(0,work-used-reserve),left=Math.max(1,ordered.length-j+1+(i===0?1:0));
   const allowance=Math.min(P.cap(c.source),Math.floor(room/left));
   const q=P.run(c.source,{policy:"composed",seed,work:allowance});
   used+=q.metrics.work;rows.push({variables:c.variables,proof:q});
   if(q.status==="UNSAT"){negative=true;break;}
   if(q.status==="SAT")for(let k=0;k<c.variables.length;k++)w[c.variables[k]-1]=q.witness[k];
   else unknown=true;
  }
  const status=negative?"UNSAT":unknown||rows.length<t.components.length?"UNKNOWN":"SAT";
  branches.push({value:val,status,components:rows});
  if(status==="SAT"){
   if(used+charge(s)>work)return refuse("higher-witness-work",{formation,plan,branches});
   const witness=S.lift(formation.quotient,w);used+=charge(s);
   if(!holds(s,witness))throw Error("higher reconstruction");
   return {source,reducedSource,gate,status:"SAT",formation,plan,pivot,branches,witness,metrics:{work:used,cap:work}};
  }
 }
 const status=branches.length===2&&branches.every(x=>x.status==="UNSAT")?"UNSAT":"UNKNOWN";
 return {source,reducedSource,gate,status,...(status==="UNKNOWN"?{reason:"higher-incomplete-factors"}:{}),formation,plan,pivot,branches,metrics:{work:used,cap:work}};
}
function verify(s,reduced,r,work=P.cap(s),audit={}){
 audit.work=0;try{
 if(!valid(s)||!valid(reduced)||s.n!==reduced.n||!Number.isSafeInteger(work)||work<0||work>P.cap(s)||r?.source!==bind(s)||r.reducedSource!==bind(reduced)||!["SAT","UNSAT"].includes(r.status))return false;
 const a={};if(!A.verify(reduced,r.gate,work,a))return false;audit.work=a.work??0;
 const b={};if(!verifyForm(s,r.formation,Math.min(P.cap(s),Math.max(0,work-audit.work)),b))return false;
 audit.work+=b.work??0;
 if(["local-conflict","affine-conflict"].includes(r.formation.status))
  return r.status==="UNSAT"&&r.method==="higher-affine-conflict"&&audit.work<=work;
 if(r.formation.status!=="formed")return false;
 const plan=S.select(s,r.gate,r.formation.quotient,r.plan?.options);
 audit.work+=plan.work;
 if(plan.status!=="admitted"||!same(plan,r.plan)||plan.selection.pivot!==r.pivot||!Array.isArray(r.branches)||r.branches.length<1||r.branches.length>2)return false;
 const seen=new Set();let positive=false;
 for(const branch of r.branches){
  if(![0,1].includes(branch.value)||seen.has(branch.value))return false;seen.add(branch.value);
  const t=G.partition(r.formation.quotient.quotient,r.pivot,branch.value);audit.work+=t.cost;
  if(t.empty){if(branch.status!=="UNSAT"||branch.empty!==true||branch.components?.length!==0)return false;continue;}
  if(!Array.isArray(branch.components)||branch.components.length>t.components.length)return false;
  const pending=new Map(t.components.map(c=>[c.variables.join(","),c])),w=Array(r.formation.quotient.quotient.n).fill(0);w[r.pivot-1]=branch.value;
  let negative=false,complete=0;
  for(const item of branch.components){
   const key=item?.variables?.join(","),c=pending.get(key);
   if(!c||!same(c.variables,item.variables))return false;pending.delete(key);complete++;
   const x={};if(!["SAT","UNSAT"].includes(item.proof?.status)||!P.verify(c.source,item.proof,Math.min(P.cap(c.source),Math.max(0,work-audit.work)),x))return false;
   audit.work+=x.work??0;
   if(item.proof.status==="UNSAT"){negative=true;break;}
   for(let i=0;i<c.variables.length;i++)w[c.variables[i]-1]=item.proof.witness[i];
  }
  if(negative){if(branch.status!=="UNSAT")return false;continue;}
  if(complete!==t.components.length||branch.status!=="SAT")return false;
  positive=true;const witness=S.lift(r.formation.quotient,w);audit.work+=charge(s);
  if(r.status!=="SAT"||!same(witness,r.witness)||!holds(s,witness))return false;
 }
 return audit.work<=work&&(r.status==="SAT"?positive:r.branches.length===2&&seen.size===2&&!positive);
 }catch{return false;}
}
function verifyRefusal(s,reduced,r,work=P.cap(s),audit={}){
 audit.work=0;try{
  if(!valid(s)||!valid(reduced)||r?.status!=="UNKNOWN"||r.source!==bind(s)||r.reducedSource!==bind(reduced))return false;
  const a={};if(!A.verify(reduced,r.gate,work,a))return false;audit.work=a.work??0;
  const b={};if(!verifyForm(s,r.formation,Math.min(P.cap(s),Math.max(0,work-audit.work)),b))return false;audit.work+=b.work??0;
  if(r.reason==="no-derived-binary-ground")return r.formation.status==="no-binary-consequence"&&audit.work<=work;
  if(r.reason!=="no-useful-higher-section"||r.formation.status!=="formed")return false;
  const plan=S.select(s,r.gate,r.formation.quotient,r.plan?.options);audit.work+=plan.work;
  return audit.work<=work&&plan.status==="no-useful-section"&&same(plan,r.plan);
 }catch{return false;}
}
return {extract,closure,build,form,replayLocal,replayPairs,verifyForm,run,verify,verifyRefusal};
}
module.exports=makeHigher(require('./intention_portfolio.js'),require('./language_obstruction.js'),require('./conditional_product_ground.js'),require('./symbolic_separator_ground.js'));
