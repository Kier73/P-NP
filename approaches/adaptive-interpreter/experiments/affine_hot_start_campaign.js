// SG-041: admit source-certified affine Grounds without paying for Horn exclusion.
const F=require('../src/algorithm_formation.js'),D=require('../src/affine_hot_start.js'),
      H=require('../src/higher_affine_ground.js'),P=require('../src/intention_portfolio.js'),
      T=require('../evidence/SG-035-targets.json');
function campaign(F,D,H,P,T){
 const check=(x,m)=>{if(!x)throw Error(m)},clone=x=>JSON.parse(JSON.stringify(x));
 const xor=(v,r,C)=>{for(let m=0;m<8;m++){
  const parity=((m&1)+((m>>1)&1)+((m>>2)&1))&1;
  if(parity!==r)C.push(v.map((x,i)=>m>>i&1?-x:x));
 }};
 function family(k,type){
  const X=6*k+1,Y=X+1,U=Y+1,V=U+1,n=V+(type==="negative"||type==="cycle"?6:0),C=[];
  xor([X,U,V],0,C);xor([Y,U,V],type==="complement"?1:0,C);
  for(let j=0;j<k;j++){const a=6*j+1,b=a+1;
   for(const [t,[u,v]] of [[1,1],[1,-1],[-1,1],[-1,-1]].entries()){
    const g=a+2+t;C.push([u*a,v*b,g]);if(j)C.push([X,g],[Y,g]);
   }}
  if(type==="negative"){
   const z=V+1;
   for(let p=0;p<3;p++)C.push([z+2*p,z+2*p+1]);
   for(let h=0;h<2;h++)for(let a=0;a<3;a++)for(let b=a+1;b<3;b++)
    C.push([-(z+2*a+h),-(z+2*b+h)]);
   C.push([X,z],[Y,z]);
  }
  if(type==="cycle"){
   const a=V+1,b=a+1,c=b+1,d=c+1,e=d+1,f=e+1;
   xor([a,b,c],0,C);xor([a,b,d],0,C);xor([c,e,f],0,C);xor([d,e,f],1,C);
   C.push([X,a],[Y,a]);
  }
  return {kind:"cnf",n,clauses:C};
 }
 const controls=[],tamper={source:0,formation:0,separator:0,component:0,witness:0,missingBranch:0,affineConflict:0};
 for(const type of ["positive","complement","negative","cycle"]){
  const s=family(12,type),baseline=F.run(s,{pilot:false,routePolicy:"higher-affine"}),
        r=F.run(s,{routePolicy:"affine-hot-start"}),audit={},
        want=type==="positive"||type==="complement"?"SAT":"UNSAT";
  check(r.status===want&&r.method==="affine-hot-start"&&F.verify(s,r,undefined,audit),"direct result "+type);
  check(r.metrics.attempts.length===1&&r.metrics.attempts[0].method==="source-qualified-affine","no prior language gate");
  check(r.metrics.work<baseline.metrics.work,"cost improvement from eliminating gate "+type);
  const sBad=clone(r);sBad.source+="forged";check(!F.verify(s,sBad),"forged source");tamper.source++;
  const form=clone(r);form.direct.formation.scan.rows[0].clauses[0]=-1;check(!F.verify(s,form),"forged local proof");tamper.formation++;
  if(type==="cycle"){
   const bad=clone(r);bad.direct.formation.derived.conflict.localRows.pop();check(!F.verify(s,bad),"affine conflict corruption");tamper.affineConflict++;
  }else{
   const plan=clone(r);plan.direct.plan.selection.worst++;check(!F.verify(s,plan),"fake separation");tamper.separator++;
   const proof=clone(r);proof.direct.branches[0].components[0].proof.source+="forged";check(!F.verify(s,proof),"fake factor proof");tamper.component++;
   if(want==="SAT"){
    const w=clone(r);w.direct.witness[0]^=1;check(!F.verify(s,w),"bad source witness");tamper.witness++;
   }else{const missing=clone(r);missing.direct.branches.pop();check(!F.verify(s,missing),"incomplete UNSAT");tamper.missingBranch++;}
  }
  controls.push({type,status:r.status,originalVariables:s.n,clauses:s.clauses.length,
   gatedWork:baseline.metrics.work,directWork:r.metrics.work,
   certifiedRows:r.direct.formation.scan.rows.length,rank:r.direct.formation.derived?.rank??null,
   sourceDerivedPairs:r.direct.formation.derived?.pairs?.length??0,
   selected:r.direct.plan?.selection?.pivot??null,largestFactor:r.direct.plan?.selection?.worst??null,
   checkedFactors:r.direct.branches?.map(b=>({bit:b.value,status:b.status,checked:b.components.length}))??[],
   consumerReplay:audit.work});
 }
 const scaling=[];
 for(const k of [24,48,96,192,384])for(const negative of [false,true]){
  const s=family(k,negative?"negative":"positive"),
        r=F.run(s,{routePolicy:"affine-hot-start"}),audit={};
  check(r.status===(negative?"UNSAT":"SAT")&&F.verify(s,r,undefined,audit),"scaled direct proof "+k);
  check(r.metrics.work<=P.cap(s)&&r.metrics.attempts.length===1,"direct admission budget");
  const evidence={gadgets:k,goal:negative?"UNSAT":"SAT",n:s.n,clauses:s.clauses.length,
   status:r.status,work:r.metrics.work,cap:P.cap(s),consumerReplay:audit.work,
   checkedFactors:r.direct.branches.map(b=>b.components.length)};
  if(k===384){
   const gated=F.run(s,{pilot:false,routePolicy:"higher-affine"});
   check(gated.status==="UNKNOWN","expected expensive gate refusal at 384");
   evidence.legacyGateStatus=gated.status;evidence.legacyGateReason=gated.reason;
   evidence.legacyGateWork=gated.metrics.work;
  }
  scaling.push(evidence);
 }
 const dense=[];
 for(const t of T.targets){
  const s=t.source,r=F.run(s,{routePolicy:"affine-hot-start"}),audit={};
  check(r.status==="UNKNOWN"&&r.reason==="no-derived-binary-ground"&&D.verifyRefusal(s,r.direct,undefined,audit),"scoped hot refusal");
  check(r.metrics.attempts.length===1&&r.direct.formation.scan.rows.length===0,"not routed into old gate");
  dense.push({source:t.n+"/"+t.j,n:s.n,status:r.status,reason:r.reason,
   localRows:r.direct.formation.scan.rows.length,work:r.metrics.work,consumerReplay:audit.work,
   verifiedRefusal:true});
 }
 const zero=D.run(family(12,"positive"),{work:0});check(zero.status==="UNKNOWN","no free computation");
 let invalid=false;try{F.run(family(12,"positive"),{routePolicy:"unverified-hot-start"});}catch(e){invalid=e.message==="options";}
 check(invalid,"route options");
 return {schema:"sg-041",controls,scaling,tamper,dense,zeroWork:zero.status,invalidRoutePolicy:"rejected"};
}
console.log(JSON.stringify(campaign(F,D,H,P,T),null,2));
