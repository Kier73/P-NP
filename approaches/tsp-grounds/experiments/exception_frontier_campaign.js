// TSP-003: exact one-exception cut budgets and independent path-forest proofs.
'use strict';
const P=require('../src/exception_frontier_ground.js');
const C=require('../src/cut_path_ground.js');
const T=require('../src/tsp_ground.js');
function campaign(){
 const check=(v,m)=>{if(!v)throw Error(m);},clone=x=>JSON.parse(JSON.stringify(x));
 // A counterexample whose cheapest global tour genuinely leaves the
 // single-prefix-path language: one four-crossing cut is necessary.
 const source8={kind:'symmetric-tsp',costs:[
  [0,8,69,60,110,141,83,136],
  [8,0,79,27,65,49,79,111],
  [69,79,0,2,122,27,87,49],
  [60,27,2,0,86,24,61,94],
  [110,65,122,86,0,2,114,117],
  [141,49,27,24,2,0,105,28],
  [83,79,87,61,114,105,0,3],
  [136,111,49,94,117,28,3,0]
 ]};
 const old=C.solve(source8),r8=P.solve(source8),v8=P.verify(source8,r8),dense=T.denseReference(source8);
 check(old.status==='UNKNOWN'&&old.upper.cost===238&&old.lower===152&&dense.cost===236,'separating 8-city source');
 check(r8.status==='OPTIMAL'&&r8.cost===236&&v8.ok,'exceptional witness 8');
 const crossings=C.cutCounts(r8.tour,r8.groups);
 check(crossings.join(',')==='2,4,2'&&r8.prices.join(',')==='27,22,27','four-crossing necessary');
 const separating={n:8,oldRestrictedMinimum:old.upper.cost,globalMinimum:r8.cost,
  exactOracleMinimum:dense.cost,dualLower:r8.lower,slack:r8.slack,prices:r8.prices,
  crossings,sourceMatrix:source8.costs,tour:r8.tour,producerWork:r8.metrics.work,
  verifierWork:v8.work,peakStates:r8.metrics.peakStates,independentPeak:v8.independentPeak};
 // Reconstruct the exact original TSP-002 paired-source sweep without
 // replacing the difficult 128-city source or its random-generation order.
 let seed=2917;
 const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const dist=pts=>({kind:'symmetric-tsp',costs:pts.map((u,i)=>pts.map((v,j)=>i===j?0:Math.round(Math.hypot(u[0]-v[0],u[1]-v[1]))))});
 const paired=(n,gap)=>dist(Array.from({length:n},(_,i)=>[Math.floor(i/2)*gap+rnd(300),i%2*40+rnd(300)]));
 let holdout=null,qualified128=null;
 const sweeps=[];
 for(const n of [20,24,32,48,64,96,128])for(const gap of [5000,10000]){
  if(Math.ceil(n/2)*gap>750000)continue;
  const s=paired(n,gap),prior=C.solve(s);
  if(n===128&&gap===5000)holdout={s,prior};
  if(n===128&&gap===10000)qualified128={s,prior};
  if([20,32,64].includes(n)&&gap===5000){
   const r=P.solve(s,{forceException:true}),v=P.verify(s,r);
   check(r.status==='OPTIMAL'&&v.ok&&r.cost===prior.upper.cost,'scaled force-exception '+n);
   sweeps.push({n,gap,method:r.method,cost:r.cost,work:r.metrics.work,
    verifier:v.work,peak:r.metrics.peakStates,dualitySlack:r.slack});
  }
 }
 check(holdout?.prior?.status==='UNKNOWN'&&holdout.prior.reason==='cut-crossing-gap'&&holdout.prior.upper.cost===630491,'unchanged 128 holdout');
 const r128=P.solve(holdout.s),v128=P.verify(holdout.s,r128,{maxWork:120000000});
 check(r128.status==='OPTIMAL'&&r128.method==='priced-one-exception'&&r128.cost===630491&&v128.ok,'heldout 128 exact proof');
 check(r128.slack===13309&&Math.min(...r128.prices)===4760&&r128.slack<4*Math.min(...r128.prices),'at most one four-cut');
 const counts128=C.cutCounts(r128.tour,r128.groups);
 const holdout128={n:128,spacing:5000,oldStatus:holdout.prior.status,oldReason:holdout.prior.reason,
  oldRestrictedCost:holdout.prior.upper.cost,originalCostRow0:holdout.s.costs[0].slice(0,8),
  exactStatus:r128.status,globalMinimum:r128.cost,lower:r128.lower,slack:r128.slack,
  minimumCutPrice:Math.min(...r128.prices),cuts:r128.prices.length,
  fourCrossedCuts:counts128.filter(v=>v===4).length,
  crossings:counts128.reduce((o,v)=>(o[v]=(o[v]??0)+1,o),{}),
  producerWork:r128.metrics.work,workPhases:r128.metrics.parts,
  peakFrontierStates:r128.metrics.peakStates,trialTransitions:r128.metrics.trials,
  verifierWork:v128.work,independentPeak:v128.independentPeak,
  independentlyExamined:v128.examined,verified:v128.ok};
 // Source qualified already by TSP-002: the new route must preserve exact
 // previously admitted optima and use the simple proof when possible.
 const old128=P.solve(qualified128.s),oldProof=P.verify(qualified128.s,old128,{maxWork:10000000});
 check(old128.status==='OPTIMAL'&&old128.method==='prior-two-frontier'&&oldProof.ok,'do not degrade prior 128 success');
 const prior128={n:128,spacing:10000,status:old128.status,method:old128.method,
  minimum:old128.previous.cost,work:old128.metrics.work,verified:oldProof.ok,verifierWork:oldProof.work};
 // Independent dense Held-Karp check on randomly generated sources, with
 // source-checked refusal rather than manufacturing a false OPTIMAL.
 let seed2=93077;const rnum=n=>{seed2=(Math.imul(seed2,1664525)+1013904223)>>>0;return(seed2>>>8)%n;};
 const differential={sources:0,qualified:0,priorQualified:0,oneExceptionQualified:0,refusals:0,
  forceExceptionCases:0,sourceChecks:0,incorrectOptima:0};
 for(const n of [4,6,8])for(let sample=0;sample<24;sample++){
  const centers=20+rnum(35),extra=20+rnum(75),mat=Array.from({length:n},()=>Array(n).fill(0));
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
   const a=Math.floor(i/2),b=Math.floor(j/2);
   const w=a===b?rnum(20):centers*Math.abs(a-b)+rnum(extra+1);
   mat[i][j]=mat[j][i]=w;
  }
  const s={kind:'symmetric-tsp',costs:mat},result=P.solve(s),ref=T.denseReference(s);
  check(ref.status==='OPTIMAL','independent dense baseline');
  if(result.status==='OPTIMAL'){
   const verdict=P.verify(s,result);check(verdict.ok&&ref.cost===result.cost,'differential exact '+n+'/'+sample);
   differential.qualified++;
   differential[result.method==='prior-two-frontier'?'priorQualified':'oneExceptionQualified']++;
  }else{
   check(result.reason==='interface-width','scoped hard source refusal '+n+'/'+sample);
   const verdict=P.verifyRefusal(s,result);check(verdict.ok,'valid scoped refusal '+n+'/'+sample);
   differential.refusals++;
  }
  differential.sourceChecks++;differential.sources++;
  // Force producer and independent oracle through the new state language
  // when the required price width is actually qualified.
  if(result.status==='OPTIMAL'&&result.method==='prior-two-frontier'&&sample%4===0){
   const forced=P.solve(s,{forceException:true});
   if(forced.status==='OPTIMAL'){
    const v=P.verify(s,forced);
    check(v.ok&&forced.cost===ref.cost,'forced exception route '+n+'/'+sample);
    differential.forceExceptionCases++;
   }
  }
 }
 // The proof checker must not accept an unproven change to the source,
 // price authority, restricted optimum, tour or interface certificate.
 const tamper={source:false,price:false,lower:false,upper:false,cost:false,tour:false,
  groups:false,method:false,claim:false,budget:false,sourceMatrix:false,prior:false};
 let z=clone(r8);z.source+='altered';tamper.source=!P.verify(source8,z).ok;
 z=clone(r8);z.prices[0]+=1000;tamper.price=!P.verify(source8,z).ok;
 z=clone(r8);z.lower++;tamper.lower=!P.verify(source8,z).ok;
 z=clone(r8);z.upper.cost--;tamper.upper=!P.verify(source8,z).ok;
 z=clone(r8);z.cost++;tamper.cost=!P.verify(source8,z).ok;
 z=clone(r8);[z.tour[1],z.tour[2]]=[z.tour[2],z.tour[1]];tamper.tour=!P.verify(source8,z).ok;
 z=clone(r8);z.groups[0][0]=z.groups[1][0];tamper.groups=!P.verify(source8,z).ok;
 z=clone(r8);z.method='unverified';tamper.method=!P.verify(source8,z).ok;
 z=clone(r8);z.status='UNKNOWN';tamper.claim=!P.verify(source8,z).ok;
 tamper.budget=!P.verify(source8,r8,{maxWork:0}).ok;
 const sChange=clone(source8);sChange.costs[0][1]++;sChange.costs[1][0]++;
 tamper.sourceMatrix=!P.verify(sChange,r8).ok;
 z=clone(old128);z.previous.cost++;tamper.prior=!P.verify(qualified128.s,z,{maxWork:10000000}).ok;
 check(Object.values(tamper).every(Boolean),'all corruptions rejected');
 const zero=P.solve(source8,{maxWork:0});
 check(zero.status==='UNKNOWN'&&zero.reason==='no-cut-formation','zero work refuses');
 return {schema:'TSP-003',theorem:'cost <= U implies sum((r_j-1)*2*lambda_j)<=U-L; if U-L < 4 min(lambda), at most one prefix has two components and none has three',
  separating,holdout128,prior128,sweeps,differential,tamper,zeroWork:zero.status,
  scope:'qualified exact source-cost tours; no generic polynomial-time TSP theorem'};
}
console.log(JSON.stringify(campaign(),null,2));
