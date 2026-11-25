// DGN-010: exact reduction and costed residual route selection.
function makeAdaptive(F,B,D){
"use strict";
const bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function cap(n){if(!Number.isSafeInteger(n)||n<0||n>20000000)throw Error("budget");return n}
function bank(){
 const memory=B.bank();
 function run(s,K,{work=600000,verification=1200000,width=16,support=4}={}){
 cap(work);cap(verification);let producer=0,checked=0,attempts=[];
 const r=F.prepare(s,K,{work:Math.min(work,Math.floor(work/4)),support});producer+=r.metrics.work;
 if(r.status!=="exact")return {status:"UNKNOWN",reason:"reduction",metrics:{producer,verification:checked,attempts}};
 const audit={work:0};if(!F.verifyReduction(s,r,{verification,telemetry:audit}))return {status:"UNKNOWN",reason:"reduction-verification",metrics:{producer,verification:audit.work,attempts}};checked+=audit.work;
 const q=r.residual.source;const adj=Array.from({length:q.n+1},()=>new Set());
 const tick=n=>{if(n>work-producer)return false;producer+=n;return true};
 const refused=()=>({status:"UNKNOWN",reason:"route-budget",metrics:{producer,verification:checked,attempts}});
 for(const c of q.clauses){if(!tick(c.length+1))return refused();for(const x of c)for(const y of c){if(!tick(1))return refused();if(Math.abs(x)!==Math.abs(y))adj[Math.abs(x)].add(Math.abs(y))}}
 const degree=Math.max(...adj.map(a=>a.size)),dense=q.clauses.length>2*q.n&&degree>=7;
 const routes=dense?["dense","prepared"]:["prepared","dense"];
 // Dense is a scalar counting backend. The retained boundary contract is
 // supplied by the reduction; it does not expose boundary-query tables.
 for(let i=0;i<routes.length;i++){
  const mode=routes[i],w=work-producer,v=verification-checked;if(w<=0||v<=0)break;
  const quota=i===0?Math.floor(w*0.75):w;let g,count,p,c;
  if(mode==="dense"){g=D.solve(q,{work:quota,verification:v});p=g.metrics?.work??0;c=g.verificationWork??0;count=g.count}
  else{g=memory.run(q,r.residual.interface,{work:quota,verification:v,width});p=g.metrics.producer;c=g.metrics.verification;count=g.count}
  producer+=p;checked+=c;attempts.push({mode,status:g.status,producer:p,verification:c,reason:g.reason??null});
  if(g.status==="exact")return {status:"exact",version:"DGN-010-v1",source:bind(s),reduction:r,mode,receipt:g,count:String(BigInt(r.scale)*BigInt(count)),metrics:{producer,verification:checked,eliminated:r.steps.length,residualN:r.residual.variables.length,degree,attempts}};
 }
 return {status:"UNKNOWN",reason:"routes-refused",metrics:{producer,verification:checked,eliminated:r.steps.length,residualN:r.residual.variables.length,degree,attempts}};
 }
 return {run};
}
function verify(s,r,{verification=1200000,width=16}={}){
 try{cap(verification);if(r?.status!=="exact"||r.version!=="DGN-010-v1"||r.source!==bind(s)||!["dense","prepared"].includes(r.mode))return false;
 const a={work:0};if(!F.verifyReduction(s,r.reduction,{verification,telemetry:a}))return false;
 const q=r.reduction.residual,receipt=r.receipt,remaining=verification-a.work;
 if(r.mode==="dense"){if(!D.verify(q.source,receipt,remaining))return false}
 else if(!same(q.interface,receipt.interface)||!B.verify(q.source,receipt,{verification:remaining,width}))return false;
 return r.count===String(BigInt(r.reduction.scale)*BigInt(receipt.count));
 }catch{return false}
}
return {bank,verify};
}
module.exports=makeAdaptive(require('./functional_transport.js'),require('./persistent_regions.js'),require('../../adaptive-interpreter/src/dense_count.js'));
