// SG-028: counterexample-guided functional dependencies and bijective projected Grounds.
function makeDependency(C,P,G,M){
"use strict";
const bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses}),copy=x=>JSON.parse(JSON.stringify(x)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=4096&&Array.isArray(s.clauses)&&s.clauses.length<=50000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=12&&c.every(l=>Number.isInteger(l)&&l&&Math.abs(l)<=s.n));
const coords=(s,V)=>Array.isArray(V)&&V.every((v,i)=>Number.isInteger(v)&&v>=1&&v<=s.n&&(!i||V[i-1]<v)),sort=V=>[...new Set(V)].sort((a,b)=>a-b),limit=x=>Number.isSafeInteger(x)&&x>=0&&x<=20000000;
const all=s=>Array.from({length:s.n},(_,i)=>i+1),holds=(s,w)=>Array.isArray(w)&&w.length===s.n&&w.every(b=>b===0||b===1)&&s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0)));
function effective(s,ledger,verification,audit){
 if(!valid(s))return null;
 if(ledger===null)return s;
 if(!M.verifyLedger(s,ledger,verification,audit))return null;
 const q={kind:"cnf",n:s.n,clauses:[...s.clauses,...ledger.clauses.filter(c=>c.length<=12)]};
 return valid(q)?q:null;
}
// Physically identify the shared variables in the two copies. For multiple
// targets, selectors imply a disagreement; a bounded-width OR chain demands
// at least one selector. Existential auxiliary assignments preserve the miter.
function miter(s,T,O){
 if(!valid(s)||!coords(s,T)||!coords(s,O)||!O.length||O.some(v=>T.includes(v)))throw Error("miter");
 let n=s.n;const shared=new Set(T),map=all(s).map(v=>shared.has(v)?v:++n);
 const clauses=[...s.clauses.map(c=>c.slice()),...s.clauses.map(c=>c.map(l=>Math.sign(l)*map[Math.abs(l)-1]))];
 if(O.length===1){const a=O[0],b=map[a-1];clauses.push([a,b],[-a,-b]);}
 else{
  let selectors=[];for(const a of O){const b=map[a-1],d=++n;selectors.push(d);clauses.push([-d,a,b],[-d,-a,-b]);}
  while(selectors.length>12){const [a,b,...rest]=selectors,z=++n;clauses.push([-z,a,b]);selectors=[...rest,z];}
  clauses.push(selectors);
 }
 const source={kind:"cnf",n,clauses};return valid(source)?{source,map}:null;
}
function pair(s,m,r){const x=r.witness.slice(0,s.n),y=m.map.map(v=>r.witness[v-1]);return {x,y,difference:all(s).filter(v=>x[v-1]!==y[v-1])};}
function query(s,T,O,options){
 const m=miter(s,T,O);if(!m)return {inputs:T,status:"UNKNOWN",reason:"source-cap"};
 const decision=C.solve(m.source,options);
 if(decision.status!=="exact")return {inputs:T,status:"UNKNOWN",reason:decision.reason,decision};
 return {inputs:T,status:decision.decision==="UNSAT"?"determined":"counterexample",decision,...(decision.decision==="SAT"?{pair:pair(s,m,decision)}:{})};
}
function checkQuery(s,O,q,verification,audit){
 try{
  if(!coords(s,q.inputs)||O.some(v=>q.inputs.includes(v)))return false;
  const m=miter(s,q.inputs,O);
  if(q.status==="UNKNOWN")return !q.pair&&q.decision?.status!=="exact";
  if(!m||!["determined","counterexample"].includes(q.status)||q.decision?.decision!==(q.status==="determined"?"UNSAT":"SAT")||!C.verify(m.source,q.decision,verification,audit))return false;
  return q.status==="determined"?!q.pair:same(q.pair,pair(s,m,q.decision))&&holds(s,q.pair.x)&&holds(s,q.pair.y)&&q.inputs.every(v=>!q.pair.difference.includes(v))&&O.some(v=>q.pair.difference.includes(v));
 }catch{return false;}
}
// Counterexamples impose hitting-set obligations on the determining set.
function choose(pool,rows,cap){
 let selected=[],remaining=rows.slice();
 while(remaining.length&&selected.length<cap){
  let best=null,score=0;
  for(const v of pool){if(selected.includes(v))continue;const k=remaining.reduce((n,d)=>n+Number(d.includes(v)),0);if(k>score){best=v;score=k;}}
  if(best===null)break;selected.push(best);remaining=remaining.filter(d=>!d.includes(best));
 }
 return remaining.length?null:sort(selected);
}
function discover(s,O,pool,{ledger=null,maxInputs=6,maxQueries=12,work=300000,verification=20000000}={}){
 if(!valid(s)||!coords(s,O)||!O.length||!Array.isArray(pool)||new Set(pool).size!==pool.length||!pool.every(v=>Number.isInteger(v)&&v>=1&&v<=s.n&&!O.includes(v))||!Number.isInteger(maxInputs)||maxInputs<0||maxInputs>32||!Number.isInteger(maxQueries)||maxQueries<1||maxQueries>128||!limit(work)||!limit(verification))throw Error("options");
 const a={work:0},S=effective(s,ledger,verification,a);if(!S)return {status:"UNKNOWN",reason:"ledger-refused",admissionWork:a.work};
 let queries=[],rows=[],inputs=[],status="UNKNOWN",reason="query-cap",producerWork=0,decisionVerification=0,remaining=work;
 // The declared work is aggregate across all decision queries.
 for(let i=0;i<maxQueries;i++){
  const q=query(S,inputs,O,{work:remaining,verification});queries.push(q);const cost=q.decision?.metrics?.work??0;remaining-=cost;producerWork+=cost;decisionVerification+=q.decision?.verificationWork??0;
  if(q.status==="determined"){status="determined";reason=null;break;}
  if(q.status==="UNKNOWN"){reason=q.reason??"decision-refused";break;}
  const d=pool.filter(v=>q.pair.difference.includes(v));rows.push(d);
  if(!d.length){status="not-determined";reason="pool-counterexample";break;}
  const next=choose(pool,rows,maxInputs);if(!next){reason="input-cap";break;}inputs=next;
  if(!remaining){reason="work";break;}
 }
 const r={source:bind(s),ledger,outputs:O.slice(),pool:pool.slice(),maxInputs,maxQueries,status,reason,inputs:queries.at(-1).inputs,queries,metrics:{producerWork,decisionVerification,admissionWork:a.work}};
 const audit={};if(!verify(s,r,verification,audit))return {status:"UNKNOWN",reason:"verification-refused",metrics:r.metrics,verificationWork:audit.work};
 return {...r,verificationWork:audit.work};
}
function verify(s,r,verification=20000000,audit={}){
 let used=0;try{
  if(!limit(verification)||!valid(s)||r?.source!==bind(s)||!coords(s,r.outputs)||!r.outputs.length||!Array.isArray(r.pool)||new Set(r.pool).size!==r.pool.length||!r.pool.every(v=>Number.isInteger(v)&&v>=1&&v<=s.n&&!r.outputs.includes(v))||!Number.isInteger(r.maxInputs)||r.maxInputs<0||r.maxInputs>32||!Number.isInteger(r.maxQueries)||r.maxQueries<1||r.maxQueries>128||!Array.isArray(r.queries)||!r.queries.length||r.queries.length>r.maxQueries)return false;
  const a={work:0},S=effective(s,r.ledger,verification,a);used+=a.work;if(!S)return false;
  let rows=[],next=[],status="UNKNOWN";
  for(let i=0;i<r.queries.length;i++){
   const q=r.queries[i],last=i===r.queries.length-1,b={work:0};
   if(!same(q.inputs,next)||!checkQuery(S,r.outputs,q,verification-used,b))return false;used+=b.work;
   if(q.status==="determined"){if(!last)return false;status="determined";}
   else if(q.status==="UNKNOWN"){if(!last)return false;}
   else{const d=r.pool.filter(v=>q.pair.difference.includes(v));rows.push(d);if(!d.length){if(!last)return false;status="not-determined";}
     else {next=choose(r.pool,rows,r.maxInputs);if(next===null&&!last)return false;}}
  }
  return r.status===status&&same(r.inputs,r.queries.at(-1).inputs);
 }catch{return false;}finally{audit.work=used;}
}
// A direct prescribed key/coordinate test, not a discovery heuristic.
function test(s,T,O,{ledger=null,work=5000000,verification=20000000}={}){
 if(!valid(s)||!coords(s,T)||!coords(s,O)||!O.length||O.some(v=>T.includes(v))||!limit(work)||!limit(verification))throw Error("options");
 const a={work:0},S=effective(s,ledger,verification,a);if(!S)return {status:"UNKNOWN",reason:"ledger-refused"};
 const q=query(S,T,O,{work,verification}),r={source:bind(s),ledger,outputs:O.slice(),...q,admissionWork:a.work};
 const audit={};if(!verifyTest(s,r,verification,audit))return {status:"UNKNOWN",reason:"verification-refused",verificationWork:audit.work};
 return {...r,verificationWork:audit.work};
}
function verifyTest(s,r,verification=20000000,audit={}){
 let used=0;try{if(!limit(verification)||!valid(s)||r?.source!==bind(s)||!coords(s,r.outputs)||!r.outputs.length)return false;const a={work:0},S=effective(s,r.ledger,verification,a);used=a.work;if(!S)return false;const b={work:0},ok=checkQuery(S,r.outputs,r,verification-used,b);used+=b.work;return ok;}catch{return false;}finally{audit.work=used;}
}

 function contraction(S,T,work,proof=null){
  if(!limit(work))return null;
  let used=0;const A=new Map(),steps=[],keep=new Set(T);
  const tick=n=>{if(used+n>work)throw Error("work");used+=n;};
  function residual(c){tick(c.length+1);const D=new Set();for(const l of c){if(A.get(Math.abs(l))===Number(l>0)||c.includes(-l))return null;if(!A.has(Math.abs(l)))D.add(l);}return [...D];}
  function put(l,i){if(!Number.isInteger(l)||!l||Math.abs(l)>S.n||keep.has(Math.abs(l))||A.has(Math.abs(l))||!Number.isInteger(i)||i<0||i>=S.clauses.length)return false;const c=residual(S.clauses[i]);if(c===null||c.length!==1||c[0]!==l)return false;A.set(Math.abs(l),Number(l>0));steps.push({l,clause:i});return true;}
  try{
   if(proof!==null){if(!Array.isArray(proof)||proof.length>S.n)return null;for(const q of proof)if(!q||!put(q.l,q.clause))return null;}
   else{while(true){let picked=null;for(let i=0;i<S.clauses.length;i++){const c=residual(S.clauses[i]);if(c?.length===1&&!keep.has(Math.abs(c[0]))){picked={l:c[0],clause:i};break;}}if(!picked)break;if(!put(picked.l,picked.clause))return null;}}
   const remaining=all(S).filter(v=>!A.has(v)),map=new Map(remaining.map((v,i)=>[v,i+1])),clauses=[];
   for(const c of S.clauses){const d=residual(c);if(d!==null)clauses.push(d.map(l=>Math.sign(l)*map.get(Math.abs(l))));}
   if(!remaining.length)clauses.push([-1]);
   return {steps,remaining,interface:T.map(v=>map.get(v)),source:{kind:"cnf",n:Math.max(1,remaining.length),clauses},work:used};
  }catch{return null;}
 }

// A proven key plus exact existential projection is a bijective Ground.
// Unlike ordinary projection it preserves multiplicity.
function compile(s,key,{projectionWork=5000000,coverWork=5000000,verification=20000000,width=8,unitContract=false,contractionWork=5000000}={}){
 if(!valid(s)||key?.status!=="determined"||!coords(s,key.inputs)||!same(key.outputs,all(s).filter(v=>!key.inputs.includes(v)))||!verifyTest(s,key,verification))return {status:"UNKNOWN",reason:"key-refused"};
 const a={work:0},S=effective(s,key.ledger,verification,a);if(!S)return {status:"UNKNOWN",reason:"ledger-refused"};
 const full=key.ledger===null?s:{kind:"cnf",n:s.n,clauses:[...s.clauses,...key.ledger.clauses]};
 const reduced=unitContract?contraction(full,key.inputs,contractionWork):null;
 if(unitContract&&(!reduced||!valid(reduced.source)))return {status:"UNKNOWN",reason:"contraction-refused"};
 const projection=P.prepare(reduced?.source??S,reduced?.interface??key.inputs,{width,work:projectionWork,verification,policy:"growth"});
 if(projection.status!=="exact")return {status:"UNKNOWN",reason:projection.reason??"projection-refused",projectionMetrics:projection.metrics};
 const residual=key.inputs.length?projection.projection:{kind:"cnf",n:1,clauses:[...projection.projection.clauses,[-1]]};
 const cover=G.discover(residual,{work:coverWork,verification});
 if(!cover.geometry)return {status:"UNKNOWN",reason:"cover-refused",projectionMetrics:projection.metrics};
 const {status,count,lower,upper}=cover.geometry,r={source:bind(s),key,...(reduced?{contraction:reduced}:{}),projection,residual,cover,status,count,lower,upper};
 const audit={};if(!verifyChart(s,r,verification,audit))return {status:"UNKNOWN",reason:"verification-refused",verificationWork:audit.work};
 return {...r,verificationWork:audit.work};
}
function verifyChart(s,r,verification=20000000,audit={}){
 let used=0;try{
  if(!limit(verification)||!valid(s)||r?.source!==bind(s)||r.key?.status!=="determined"||!coords(s,r.key.inputs)||!same(r.key.outputs,all(s).filter(v=>!r.key.inputs.includes(v))))return false;
  const a={work:0};if(!verifyTest(s,r.key,verification,a))return false;used+=a.work;
  // Ledger was already independently checked by verifyTest.
  const S=r.key.ledger===null?s:{kind:"cnf",n:s.n,clauses:[...s.clauses,...r.key.ledger.clauses.filter(c=>c.length<=12)]};
  let reduced=null;
  if(r.contraction!==undefined){
   const full=r.key.ledger===null?s:{kind:"cnf",n:s.n,clauses:[...s.clauses,...r.key.ledger.clauses]};
   reduced=contraction(full,r.key.inputs,verification-used,r.contraction.steps);
   if(!reduced||!valid(reduced.source)||!same(reduced.steps,r.contraction.steps)||!same(reduced.remaining,r.contraction.remaining)||!same(reduced.interface,r.contraction.interface)||!same(reduced.source,r.contraction.source))return false;
   used+=reduced.work;
  }
  const b={work:0};if(!same(r.projection.interface,reduced?.interface??r.key.inputs)||!P.verify(reduced?.source??S,r.projection,verification-used,b))return false;used+=b.work;
  const residual=r.key.inputs.length?r.projection.projection:{kind:"cnf",n:1,clauses:[...r.projection.projection.clauses,[-1]]};
  const c={work:0};if(!same(residual,r.residual)||!G.verify(residual,r.cover,{verification:verification-used},c))return false;used+=c.work;
  const g=r.cover.geometry;return r.status===g.status&&r.count===g.count&&r.lower===g.lower&&r.upper===g.upper;
 }catch{return false;}finally{audit.work=used;}
}
function admit(s,r,verification=20000000){
 const S=copy(s),R=copy(r),a={};if(R.status!=="exact"||!verifyChart(S,R,verification,a))return {status:"UNKNOWN",reason:"exact-chart-required",verificationWork:a.work};
 const E=R.key.ledger===null?S:{kind:"cnf",n:S.n,clauses:[...S.clauses,...R.key.ledger.clauses.filter(c=>c.length<=12)]},h=P.admit(R.contraction?.source??E,R.projection,verification);
 if(h.status!=="admitted")return h;
 let count=0n,segments=[];const n=R.residual.n;
 for(const cube of R.cover.geometry.cubes){const fixed=new Map(cube.map(l=>[Math.abs(l),Number(l>0)])),V=Array.from({length:n},(_,i)=>i+1).filter(v=>!fixed.has(v)),size=1n<<BigInt(V.length);segments.push({fixed,V,start:count,end:count+size});count+=size;}
 function unrank(k,options){
  if(typeof k!=="string"||!/^(0|[1-9][0-9]*)$/.test(k)||k.length>1234||BigInt(k)>=count)return null;
  const t=BigInt(k),q=segments.find(q=>t>=q.start&&t<q.end),b=Array(n).fill(0);let j=t-q.start;
  for(const [v,x] of q.fixed)b[v-1]=x;for(const v of q.V){b[v-1]=Number(j&1n);j>>=1n;}
  const w=h.observe(R.key.inputs.length?b:[],options);if(w.status!=="possible")return null;
  let original=w.witness;
  if(R.contraction){original=Array(S.n).fill(null);R.contraction.remaining.forEach((v,i)=>original[v-1]=w.witness[i]);for(const q of R.contraction.steps)original[Math.abs(q.l)-1]=Number(q.l>0);}
  return holds(S,original)?original:null;
 }
 function rank(w){if(!holds(S,w))return null;const b=R.key.inputs.length?R.key.inputs.map(v=>w[v-1]):[0],q=segments.find(q=>[...q.fixed].every(([v,x])=>b[v-1]===x));if(!q)return null;let k=q.start;for(let j=0;j<q.V.length;j++)if(b[q.V[j]-1])k+=1n<<BigInt(j);return String(k);}
 return {status:"admitted",count:String(count),rank,unrank,verificationWork:a.work+h.verificationWork};
}

 // Whole-space key discovery: the target is every coordinate not currently
 // shared. A pair of distinct models creates a new hitting-set obligation.
 function discoverKey(s,{ledger=null,pool=all(s),maxInputs=12,maxQueries=16,work=5000000,verification=20000000}={}){
  if(!valid(s)||!Array.isArray(pool)||new Set(pool).size!==pool.length||!pool.every(v=>Number.isInteger(v)&&v>=1&&v<=s.n)||!Number.isInteger(maxInputs)||maxInputs<0||maxInputs>32||!Number.isInteger(maxQueries)||maxQueries<1||maxQueries>128||!limit(work)||!limit(verification))throw Error("options");
  const a={work:0},S=effective(s,ledger,verification,a);if(!S)return {status:"UNKNOWN",reason:"ledger-refused"};
  let T=[],queries=[],rows=[],status="UNKNOWN",reason="query-cap",producerWork=0,decisionVerification=0;
  for(let i=0;i<maxQueries;i++){
   const O=all(s).filter(v=>!T.includes(v));if(!O.length){reason="identity-key";break;}
   const q=query(S,T,O,{work:work-producerWork,verification});queries.push(q);
   producerWork+=q.decision?.metrics?.work??0;decisionVerification+=q.decision?.verificationWork??0;
   if(q.status==="determined"){status="determined";reason=null;break;}
   if(q.status==="UNKNOWN"){reason=q.reason??"decision-refused";break;}
   const d=pool.filter(v=>q.pair.difference.includes(v));rows.push(d);
   if(!d.length){status="not-determined";reason="pool-counterexample";break;}
   const next=choose(pool,rows,maxInputs);if(next===null){reason="input-cap";break;}T=next;
   if(producerWork===work){reason="work";break;}
  }
  const last=queries.at(-1),key=status==="determined"?{source:bind(s),ledger,outputs:all(s).filter(v=>!last.inputs.includes(v)),...last}:null;
  const r={source:bind(s),ledger,pool:pool.slice(),maxInputs,maxQueries,status,reason,inputs:last.inputs,queries,key,metrics:{producerWork,decisionVerification,admissionWork:a.work}};
  const audit={};if(!verifyKeyDiscovery(s,r,verification,audit))return {status:"UNKNOWN",reason:"verification-refused",metrics:r.metrics,verificationWork:audit.work};
  return {...r,verificationWork:audit.work};
 }
 function verifyKeyDiscovery(s,r,verification=20000000,audit={}){
  let used=0;try{
   if(!valid(s)||!limit(verification)||r?.source!==bind(s)||!Array.isArray(r.pool)||new Set(r.pool).size!==r.pool.length||!r.pool.every(v=>Number.isInteger(v)&&v>=1&&v<=s.n)||!Number.isInteger(r.maxInputs)||r.maxInputs<0||r.maxInputs>32||!Number.isInteger(r.maxQueries)||r.maxQueries<1||r.maxQueries>128||!Array.isArray(r.queries)||!r.queries.length||r.queries.length>r.maxQueries)return false;
   const a={work:0},S=effective(s,r.ledger,verification,a);used=a.work;if(!S)return false;
   let T=[],rows=[],status="UNKNOWN",key=null;
   for(let i=0;i<r.queries.length;i++){
    const q=r.queries[i],O=all(s).filter(v=>!T.includes(v)),last=i===r.queries.length-1,b={work:0};
    if(!O.length||!same(q.inputs,T)||!checkQuery(S,O,q,verification-used,b))return false;used+=b.work;
    if(q.status==="determined"){if(!last)return false;status="determined";key={source:bind(s),ledger:r.ledger,outputs:O,...q};}
    else if(q.status==="UNKNOWN"){if(!last)return false;}
    else {const d=r.pool.filter(v=>q.pair.difference.includes(v));rows.push(d);if(!d.length){if(!last)return false;status="not-determined";}else{const next=choose(r.pool,rows,r.maxInputs);if(next===null&&!last)return false;T=next??T;}}
   }
   return status===r.status&&same(key,r.key)&&same(r.inputs,r.queries.at(-1).inputs);
  }catch{return false;}finally{audit.work=used;}
 }

return {discover,verify,test,verifyTest,compile,verifyChart,admit,discoverKey,verifyKeyDiscovery};
}
module.exports=makeDependency(require('./conflict_ground.js'),require('./implication_ground.js'),require('./solution_geometry.js'),require('./ground_memory.js'));
