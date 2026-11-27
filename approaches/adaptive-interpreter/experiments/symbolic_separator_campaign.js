// SG-039: exact affine quotient, source-bound symbolic product and qualified refusals.
const F=require('../src/algorithm_formation.js'),S=require('../src/symbolic_separator_ground.js'),
      P=require('../src/intention_portfolio.js'),T=require('../evidence/SG-035-targets.json');
function campaign(F,S,P,T){
 const ok=(x,m)=>{if(!x)throw Error(m)},copy=x=>JSON.parse(JSON.stringify(x));
 function family(k,variant){
  const X=6*k+1,Y=X+1,add=variant==="negative"?5:variant==="conflict"?1:0,
        clauses=[[-X,Y],[X,-Y]];
  for(let j=0;j<k;j++){const a=6*j+1,b=a+1;
   for(const [t,[u,v]] of [[1,1],[1,-1],[-1,1],[-1,-1]].entries()){
    const g=a+2+t;clauses.push([u*a,v*b,g]);
    if(j>0)clauses.push([X,g],[Y,g]); // two distinct source bridges
   }}
  if(variant==="negative"){
   const [a,b,c,d,e]=Array.from({length:5},(_,i)=>6*k+3+i);
   const xor=(vars,rhs)=>{for(let mask=0;mask<8;mask++){
    const p=((mask&1)+((mask>>1)&1)+((mask>>2)&1))&1;
    if(p!==rhs)clauses.push(vars.map((v,i)=>mask>>i&1?-v:v));
   }};
   xor([a,b,c],0);xor([a,d,e],1);
   clauses.push([-b,d],[b,-d],[-c,e],[c,-e],[X,a],[Y,a]);
  }
  if(variant==="conflict"){const z=6*k+3;
   clauses.push([-Y,z],[Y,-z],[X,z],[-X,-z]); // X=Y=Z and X!=Z
  }
  return {kind:"cnf",n:6*k+2+add,clauses};
 }
 function holds(s,w){return s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0)));}
 const controls=[],forgeries={gate:0,formation:0,plan:0,factor:0,witness:0,negative:0,conflict:0};
 for(const variant of ["positive","negative","conflict"]){
  const s=family(12,variant),prior=F.run(s,{pilot:false,routePolicy:"conditional-product"}),
        old=F.run(s,{pilot:false,routeExcluded:false}),r=F.run(s,{pilot:false,routePolicy:"symbolic-quotient"}),audit={};
  const expected=variant==="positive"?"SAT":"UNSAT";
  ok(prior.status==="UNKNOWN"&&old.reason==="language-excluded","old representation refusal");
  ok(r.status===expected&&r.method==="obstruction-symbolic-quotient"&&F.verify(s,r,undefined,audit),"exact symbolic realization");
  ok(r.metrics.work<=P.cap(s)&&r.gate.lower>r.metrics.attempts.find(a=>a.method==="algorithm-space-gate").bound,"shared cap and certified exclusion");
  const badGate=copy(r);badGate.gate.lower++;ok(!F.verify(s,badGate),"forged gate");forgeries.gate++;
  const badForm=copy(r);badForm.symbolic.formation.equations[0].clauses[0]=-1;ok(!F.verify(s,badForm),"forged affine derivation");forgeries.formation++;
  if(variant==="conflict"){const c=copy(r);c.symbolic.formation.conflict.parity^=1;ok(!F.verify(s,c),"forged contradiction");forgeries.conflict++;}
  else{
   const pl=copy(r);pl.symbolic.plan.selection.worst++;ok(!F.verify(s,pl),"forged separator");forgeries.plan++;
   const fac=copy(r);fac.symbolic.branches[0].components[0].proof.source+="!";ok(!F.verify(s,fac),"forged factor");forgeries.factor++;
   if(variant==="positive"){const c=copy(r);c.symbolic.witness[0]^=1;ok(!F.verify(s,c),"forged reconstructed witness");forgeries.witness++;}
   else{const c=copy(r);c.symbolic.branches.pop();ok(!F.verify(s,c),"missing refuted branch");forgeries.negative++;}
  }
  controls.push({variant,status:r.status,originalVariables:s.n,clauses:s.clauses.length,
    oldStatus:prior.status,oldWork:prior.metrics.work,backdoorLower:r.gate.lower,
    quotientVariables:r.symbolic.formation.quotient?.n??null,
    certifiedRelations:r.symbolic.formation.equations.length,
    affineConflict:r.symbolic.formation.status==="inconsistent-affine",
    inspectedPivots:r.symbolic.plan?.candidateCount??0,
    largestComponent:r.symbolic.plan?.selection?.worst??null,
    branchSummary:r.symbolic.branches?.map(b=>({value:b.bit,status:b.status,checkedFactors:b.components.length}))??[],
    totalWork:r.metrics.work,symbolicWork:r.metrics.attempts.at(-1).work,consumerReplay:audit.work});
 }
 // Exhaustive independent truth-table comparison for formed affine quotients.
 let seed=390390;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const differential={sources:0,sourceModels:0,quotientModels:0,unions:0,conflicting:0,assignmentChecks:0};
 for(let n=3;n<=7;n++)for(let t=0;t<18;t++){
  const clauses=[];const x=1+rnd(n),y=(x%n)+1;
  if(t%3===0)clauses.push([-x,y],[x,-y]);
  else if(t%3===1)clauses.push([x,y],[-x,-y]);
  for(let j=0;j<t%6+2;j++)clauses.push(Array.from({length:1+rnd(3)},()=>{const v=1+rnd(n);return rnd(2)?v:-v;}));
  if(t%13===0)clauses.push([]);
  const s={kind:"cnf",n,clauses},f=S.form(s);
  let originals=0;for(let mask=0;mask<2**n;mask++){
   const w=Array.from({length:n},(_,i)=>mask>>i&1);if(holds(s,w))originals++;
  }
  differential.sourceModels+=originals;
  if(f.status==="inconsistent-affine"){ok(originals===0,"affine contradiction oracle");differential.conflicting++;}
  else{
   let total=0;
   for(let mask=0;mask<2**f.quotient.n;mask++){
    const w=Array.from({length:f.quotient.n},(_,i)=>mask>>i&1),original=S.lift(f,w);
    ok(holds(s,original)===holds(f.quotient,w),"two-sided local truth transfer");
    total+=Number(holds(f.quotient,w));differential.assignmentChecks++;
   }
   ok(total===originals,"bijection on source models");
   differential.quotientModels+=total;differential.unions+=f.equations.length;
  }
  differential.sources++;
 }
 const dense=[];
 for(const t of T.targets){
  const s=t.source,base=F.run(s,{routeExcluded:false}),
        r=S.run(s,base.translation.reduced,base.gate,{work:P.cap(s)-base.metrics.work,maxCandidates:16}),audit={};
  ok(r.status==="UNKNOWN"&&r.reason==="no-affine-ground"&&S.verifyRefusal(s,base.translation.reduced,r,undefined,audit),"qualified source-language refusal");
  dense.push({source:t.n+"/"+t.j,originalVariables:s.n,certifiedRelations:r.formation.equations.length,
   status:r.status,reason:r.reason,sharedWork:base.metrics.work+r.metrics.work,symbolicWork:r.metrics.work,
   consumerReplay:audit.work,verifiedRefusal:true});
 }
 const s=family(12,"positive"),base=F.run(s,{pilot:false,routeExcluded:false}),
       zero=S.run(s,base.translation.reduced,base.gate,{work:0});
 ok(zero.status==="UNKNOWN","zero-work");
 let optionsRejected=false;try{F.run(s,{routePolicy:"unknown-symbolic-language"});}catch(e){optionsRejected=e.message==="options";}
 ok(optionsRejected,"unsupported route refused");
 return {schema:"sg-039",controls,forgeries,differential,dense,zeroWork:zero.status,invalidPolicy:"rejected"};
}
console.log(JSON.stringify(campaign(F,S,P,T),null,2));
