// TSP-004: future-equivalence selector and layered min-plus proof campaign.
'use strict';
const Q=require('../src/layered_path_ground.js');
const C=require('../src/cut_path_ground.js');
const P=require('../src/exception_frontier_ground.js');
const T=require('../src/tsp_ground.js');
function campaign(){
 const check=(v,msg)=>{if(!v)throw Error(msg);},clone=x=>JSON.parse(JSON.stringify(x));
 // Future equivalence means identical sets of ALL future r-words,
 // not merely equality of immediate available actions.
 const selectorA=Q.formSelector([5,10,5],15);
 const selectorB=Q.formSelector([5,7,5],19);
 check(Q.verifySelector([5,10,5],15,selectorA).ok,'selector A admission');
 check(Q.verifySelector([5,7,5],19,selectorB).ok,'selector B admission');
 check(selectorA.classCounts[1]===2&&selectorB.classCounts[2]===2&&selectorB.layers[2].length===3,'future class split/merge');
 // In A, after cut 0, raw spends 0 and 10 admit the SAME immediate
 // 1-path action at the expensive cut 1, but DIFFER on future cut 2.
 const rawA=selectorA.layers[1],tA=selectorA.transitions[1];
 check(rawA.length===2&&tA[rawA[0][1]][1]===null&&tA[rawA[1][1]][1]===null&&rawA[0][1]!==rawA[1][1],
  'hidden future branch distinguishes states with same immediate action');
 function words(prices,slack,step,spent){
  const out=[];
  function walk(j,b,word){
   if(j===prices.length){out.push(word.join(','));return;}
   walk(j+1,b,[...word,1]);
   if(b+2*prices[j]<=slack)walk(j+1,b+2*prices[j],[...word,2]);
  }
  walk(step,spent,[]);
  return out.sort().join('|');
 }
 let brutePairs=0,bruteMismatches=0;
 for(const [prices,slack,sel] of [[[5,10,5],15,selectorA],[[5,7,5],19,selectorB]]){
  for(let j=0;j<sel.layers.length;j++)for(const x of sel.layers[j])for(const y of sel.layers[j]){
   brutePairs++;
   if((x[1]===y[1])!==(words(prices,slack,j,x[0])===words(prices,slack,j,y[0])))bruteMismatches++;
  }
 }
 check(bruteMismatches===0,'independent complete future word oracle');
 const matrix8=[[0,8,69,60,110,141,83,136],[8,0,79,27,65,49,79,111],
  [69,79,0,2,122,27,87,49],[60,27,2,0,86,24,61,94],
  [110,65,122,86,0,2,114,117],[141,49,27,24,2,0,105,28],
  [83,79,87,61,114,105,0,3],[136,111,49,94,117,28,3,0]];
 const source8={kind:'symmetric-tsp',costs:matrix8};
 const old8=C.solve(source8),r8=Q.solve(source8),v8=Q.verify(source8,r8),oracle8=T.denseReference(source8);
 check(old8.status==='UNKNOWN'&&old8.upper.cost===238&&r8.status==='OPTIMAL'&&r8.cost===236&&v8.ok&&oracle8.cost===236,'separating original source8');
 check(r8.operator.forwardMinimum===236&&r8.operator.gaugeRootCost===236&&r8.operator.minimumReducedCost===0&&r8.operator.zeroReducedArcs>0,'source8 minplus gauge');
 const separating={n:8,oldTwoFrontier:238,exactCost:r8.cost,oracleCost:oracle8.cost,
  sourceCutPrices:r8.prices,sourceCutSlack:r8.slack,tour:r8.tour,
  operator:r8.operator,rawSelectorStates:r8.selector.rawStates,
  futureSelectorClasses:r8.selector.futureClasses,selectorClassCounts:r8.selector.classCounts,
  producerWork:r8.metrics.work,independentWork:v8.work,verified:v8.ok};
 // Original exactly seeded 128-city refusal and a previously qualified sibling.
 let seed=2917;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const dist=pts=>({kind:'symmetric-tsp',costs:pts.map((u,i)=>pts.map((v,j)=>i===j?0:Math.round(Math.hypot(u[0]-v[0],u[1]-v[1]))))});
 const paired=(n,gap)=>dist(Array.from({length:n},(_,i)=>[Math.floor(i/2)*gap+rand(300),i%2*40+rand(300)]));
 let holdout=null,qualified=null,mid64=null;
 for(const n of [20,24,32,48,64,96,128])for(const gap of [5000,10000]){
  if(Math.ceil(n/2)*gap>750000)continue;
  const s=paired(n,gap);
  if(n===64&&gap===5000)mid64=s;
  if(n===128&&gap===5000)holdout=s;
  if(n===128&&gap===10000)qualified=s;
 }
 const r128=Q.solve(holdout,{maxWork:90000000}),v128=Q.verify(holdout,r128,{maxWork:120000000});
 check(r128.status==='OPTIMAL'&&r128.cost===630491&&v128.ok,'128 exact original optimum');
 check(r128.selector.rawStates===2027&&r128.selector.futureClasses===126,'formed selector 128');
 check(r128.operator.minimumReducedCost===0&&r128.operator.gaugeRootCost===630491,'128 gauge');
 const holdout128={n:128,spacing:5000,minimum:r128.cost,status:r128.status,
  upperCost:r128.upper.cost,cutLower:r128.lower,slack:r128.slack,
  rawSelectorStates:r128.selector.rawStates,futureSelectorClasses:r128.selector.futureClasses,
  compressedFactor:r128.selector.rawStates/r128.selector.futureClasses,
  classCountsTail:r128.selector.classCounts.slice(-5),operator:r128.operator,
  producerWork:r128.metrics.work,producerPhases:r128.metrics.phases,
  independentProofWork:v128.work,independentPeak:v128.independentPeak,verified:v128.ok};
 const q128=Q.solve(qualified),vq128=Q.verify(qualified,q128);
 check(q128.status==='OPTIMAL'&&q128.method==='prior-two-frontier'&&q128.cost===1259927&&vq128.ok,'preserve cheaper existing proof');
 const qualified128={status:q128.status,method:q128.method,minimum:q128.cost,producerWork:q128.metrics.work,verifierWork:vq128.work};
 const r64=Q.solve(mid64,{forceLayered:true}),v64=Q.verify(mid64,r64);
 check(r64.status==='OPTIMAL'&&v64.ok&&r64.cost===310398,'64 optional formed path');
 const midScale={n:64,minimum:r64.cost,operator:r64.operator,
  rawSelectorStates:r64.selector.rawStates,futureClasses:r64.selector.futureClasses,
  producerWork:r64.metrics.work,verifierWork:v64.work};
 // New nonmetric small-source differential tests, not reusing campaign-003 samples.
 let state=20261125;const rnd=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return(state>>>8)%n;};
 const differential={sources:0,optimal:0,prior:0,layered:0,refused:0,verifiedRefusals:0,
   forcedLayered:0,mismatches:0};
 for(const n of [4,6,8])for(let sample=0;sample<24;sample++){
  const centers=10+rnd(80),noise=10+rnd(90),costs=Array.from({length:n},()=>Array(n).fill(0));
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){
   const wa=Math.floor(a/2),wb=Math.floor(b/2);
   const w=wa===wb?rnd(30):centers*Math.abs(wa-wb)+rnd(noise+1);
   costs[a][b]=costs[b][a]=w;
  }
  const s={kind:'symmetric-tsp',costs},q=Q.solve(s),exact=T.denseReference(s);
  check(exact.status==='OPTIMAL','dense small exact');
  if(q.status==='OPTIMAL'){
   const v=Q.verify(s,q);
   check(v.ok&&q.cost===exact.cost,'differential exact '+n+'/'+sample);
   differential.optimal++;differential[q.method==='prior-two-frontier'?'prior':'layered']++;
   if(q.method==='prior-two-frontier'&&sample%4===0){
    const forced=Q.solve(s,{forceLayered:true});
    if(forced.status==='OPTIMAL'){
     const fv=Q.verify(s,forced);
     check(fv.ok&&forced.cost===exact.cost,'forced layer '+n+'/'+sample);
     differential.forcedLayered++;
    }
   }
  }else{
   check(q.status==='UNKNOWN'&&['selector-width','no-price-ground'].includes(q.reason),'bounded refusal');
   differential.refused++;
   if(q.reason==='selector-width'){
    check(Q.verifyRefusal(s,q).ok,'independent scoped width refusal');
    differential.verifiedRefusals++;
   }
  }
  differential.sources++;
 }
 // Adversarial formation and proof corruption. Source identity cannot
 // substitute for the source prices or future language congruence.
 const tamper={source:false,price:false,lower:false,upper:false,tour:false,cost:false,
  group:false,rawSelector:false,classSelector:false,transition:false,gauge:false,
  method:false,refusal:false,sourceMatrix:false,budget:false,prior:false};
 let z=clone(r8);z.source+='!';tamper.source=!Q.verify(source8,z).ok;
 z=clone(r8);z.prices[0]+=100;tamper.price=!Q.verify(source8,z).ok;
 z=clone(r8);z.lower++;tamper.lower=!Q.verify(source8,z).ok;
 z=clone(r8);z.upper.cost--;tamper.upper=!Q.verify(source8,z).ok;
 z=clone(r8);z.tour[2]=z.tour[3];tamper.tour=!Q.verify(source8,z).ok;
 z=clone(r8);z.cost++;tamper.cost=!Q.verify(source8,z).ok;
 z=clone(r8);z.groups[0][0]=z.groups[1][0];tamper.group=!Q.verify(source8,z).ok;
 z=clone(r8);z.selector.layers[1][1][0]+=1;tamper.rawSelector=!Q.verify(source8,z).ok;
 z=clone(r8);z.selector.layers[1][1][1]=z.selector.layers[1][0][1];tamper.classSelector=!Q.verify(source8,z).ok;
 z=clone(r8);z.selector.transitions[1][0][0]=999;tamper.transition=!Q.verify(source8,z).ok;
 z=clone(r8);z.operator.gaugeRootCost++;tamper.gauge=!Q.verify(source8,z).ok;
 z=clone(r8);z.method='guess';tamper.method=!Q.verify(source8,z).ok;
 z=clone(r8);z.status='UNKNOWN';tamper.refusal=!Q.verify(source8,z).ok;
 const forgedSource=clone(source8);forgedSource.costs[0][1]++;forgedSource.costs[1][0]++;
 tamper.sourceMatrix=!Q.verify(forgedSource,r8).ok;
 tamper.budget=Q.solve(source8,{maxWork:0}).status==='UNKNOWN';
 z=clone(q128);z.previous.cost++;tamper.prior=!Q.verify(qualified,z).ok;
 check(Object.values(tamper).every(Boolean),'all adversarial checks');
 return {schema:'TSP-004',algebra:'ordered min-plus cost operators, source-price future-selector congruence, exact Bellman reduced-cost gauge',
  selector:{immediateSameFutureDifferent:true,rawA:selectorA.rawStates,classesA:selectorA.futureClasses,
    rawB:selectorB.rawStates,classesB:selectorB.futureClasses,bruteFutureWordPairChecks:brutePairs,bruteMismatches},
  separating,holdout128,qualified128,midScale,differential,tamper,
  scope:'Finite source-qualified instance families; original-source verifier does not trust selector or operator telemetry; no universal efficient TSP theorem'};
}
console.log(JSON.stringify(campaign(),null,2));
