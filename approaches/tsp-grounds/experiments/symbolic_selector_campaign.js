// TSP-005: independent future-word and TSP-source verification campaign.
'use strict';
const S=require('../src/symbolic_selector_ground.js');
const Q=require('../src/layered_path_ground.js');
const P=require('../src/exception_frontier_ground.js');
const C=require('../src/cut_path_ground.js');
const T=require('../src/tsp_ground.js');
function campaign(){
 const check=(v,m)=>{if(!v)throw Error(m);},clone=x=>JSON.parse(JSON.stringify(x));
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 // Completely separate, enumerative future-language oracle. State b is
 // the cumulative price cost before the next proper prefix cut.
 function futures(prices,B,j,b){
  const out=[];
  function visit(k,spent,prefix){
   if(k===prices.length){out.push(prefix.join(''));return;}
   visit(k+1,spent,[...prefix,1]);
   if(spent+2*prices[k]<=B)visit(k+1,spent+2*prices[k],[...prefix,2]);
  }
  visit(j,b,[]);return out.sort().join('|');
 }
 // Simple direct enumerator avoids trusting the old selector's raw list.
 function rawLayers(prices,B){
  const all=[[0]];for(let j=0;j<prices.length;j++){
   const next=new Set(all[j]);
   for(const b of all[j])if(b+2*prices[j]<=B)next.add(b+2*prices[j]);
   all.push([...next].sort((a,b)=>a-b));
  }
  return all;
 }
 let rng=190091;const rand=n=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return(rng>>>8)%n;};
 const selectors={admitted:0,allPositions:0,rawStatesOracle:0,
   classEquivalenceChecks:0,independentlyEnumeratedFuturePairs:0,exhaustiveMismatches:0,
   differentialTransitionMismatches:0,largestCutCount:0,largestRawCount:0};
 function testSelector(prices,B,brute=true){
  const symbolic=S.form(prices,B),v=S.verifySelector(prices,B,symbolic),baseline=Q.formSelector(prices,B);
  check(v.ok,'symbolic independent verifier');
  check(same(symbolic.transitions,baseline.transitions)&&same(symbolic.classCounts,baseline.classCounts),'raw vs symbolic transition disagreement');
  const layers=rawLayers(prices,B);selectors.admitted++;
  selectors.allPositions+=prices.length;selectors.rawStatesOracle+=layers.reduce((sum,x)=>sum+x.length,0);
  selectors.largestCutCount=Math.max(selectors.largestCutCount,prices.length);
  selectors.largestRawCount=Math.max(selectors.largestRawCount,baseline.rawStates);
  for(let j=0;j<layers.length;j++){
   const raw=layers[j];
   check(raw.length===baseline.layers[j].length,'raw enumeration');
   for(let i=0;i<raw.length;i++){
    const spent=raw[i];
    check(spent===baseline.layers[j][i][0],'reference history');
    if(!brute)continue;
    const language=futures(prices,B,j,spent);
    for(let k=0;k<raw.length;k++){
     const language2=futures(prices,B,j,raw[k]);
     selectors.classEquivalenceChecks++;
     if((baseline.layers[j][i][1]===baseline.layers[j][k][1])!==(language===language2))
      selectors.exhaustiveMismatches++;
     const groups=baseline.layers[j].map(z=>z[1]);
     if((groups[i]===groups[k])!==(language===language2))selectors.differentialTransitionMismatches++;
    }
    selectors.independentlyEnumeratedFuturePairs++;
   }
  }
  return symbolic;
 }
 // Every 1..3-cut vector with prices 1..6, every qualifying integer slack.
 for(let n=1;n<=3;n++){
  function walk(a){
   if(a.length===n){
    const min=Math.min(...a);
    for(let B=0;B<4*min;B++)testSelector(a,B,true);
    return;
   }
   for(let p=1;p<=6;p++)walk([...a,p]);
  }
  walk([]);
 }
 // Longer formations: source-independent 4..63-cut price families.
 for(let trial=0;trial<220;trial++){
  const n=4+rand(60),prices=Array.from({length:n},()=>1+rand(200));
  const B=rand(4*Math.min(...prices));
  testSelector(prices,B,false);
 }
 check(selectors.exhaustiveMismatches===0&&selectors.differentialTransitionMismatches===0,'exhaustive future oracle');
 // The layered costs are already original-source verified; select the same
 // source as TSP-003 to force a genuine four-crossing improvement.
 const source8={kind:'symmetric-tsp',costs:[
  [0,8,69,60,110,141,83,136],[8,0,79,27,65,49,79,111],
  [69,79,0,2,122,27,87,49],[60,27,2,0,86,24,61,94],
  [110,65,122,86,0,2,114,117],[141,49,27,24,2,0,105,28],
  [83,79,87,61,114,105,0,3],[136,111,49,94,117,28,3,0]]};
 const s8=S.solve(source8),v8=S.verify(source8,s8),q8=Q.solve(source8),dense=T.denseReference(source8);
 check(s8.status==='OPTIMAL'&&v8.ok&&s8.cost===236&&dense.cost===236&&q8.cost===236,'8-city original exact');
 check(same(s8.selector.transitions,q8.selector.transitions)&&same(s8.operator,q8.operator),'8-city minplus parity');
 const separating={n:8,minimum:s8.cost,referenceMinimum:dense.cost,
  cutPrices:s8.prices,pricesVerified:true,tour:s8.tour,
  symbolicClasses:s8.selector.classNodes,rawSpendsEnumerated:s8.selector.rawSpendsEnumerated,
  referenceRawSpends:q8.selector.rawStates,
  producerWork:s8.metrics.work,referenceProducerWork:q8.metrics.work,
  verificationWork:v8.work,referenceVerificationWork:Q.verify(source8,q8).work,
  compiledOperator:s8.operator};
 // Exact same seeded 128-city source from TSP-002/003/004.
 let seed=2917;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const dist=pts=>({kind:'symmetric-tsp',costs:pts.map((p,i)=>pts.map((q,j)=>i===j?0:Math.round(Math.hypot(p[0]-q[0],p[1]-q[1]))))});
 const paired=(n,gap)=>dist(Array.from({length:n},(_,i)=>[Math.floor(i/2)*gap+rnd(300),i%2*40+rnd(300)]));
 let held=null,earlier=null,mid64=null;
 for(const n of [20,24,32,48,64,96,128])for(const gap of [5000,10000]){
  if(Math.ceil(n/2)*gap>750000)continue;
  const source=paired(n,gap);
  if(n===64&&gap===5000)mid64=source;
  if(n===128&&gap===5000)held=source;
  if(n===128&&gap===10000)earlier=source;
 }
 const old128=Q.solve(held,{maxWork:90000000}),s128=S.solve(held,{maxWork:90000000}),v128=S.verify(held,s128,{maxWork:120000000});
 check(old128.status==='OPTIMAL'&&s128.status==='OPTIMAL'&&v128.ok&&s128.cost===630491,'128 exact');
 check(same(s128.selector.transitions,old128.selector.transitions),'128 exact selector language');
 check(same(s128.operator,old128.operator),'128 exact composed minplus operators');
 const held128={n:128,spacing:5000,status:s128.status,minimum:s128.cost,
  sourceLower:s128.lower,sourceSlack:s128.slack,guardCuts:s128.prices.length,
  rawSpendsEnumerated:s128.selector.rawSpendsEnumerated,
  oldEnumeratedRawStates:old128.selector.rawStates,
  symbolicClassNodes:s128.selector.classNodes,
  sourceGuardProofChecks:v128.selector.sourceGuardChecks,
  producerWork:s128.metrics.work,oldProducerWork:old128.metrics.work,
  verifierWork:v128.work,oldVerifierWork:Q.verify(held,old128,{maxWork:120000000}).work,
  workPhases:s128.metrics.phases,operator:s128.operator,verified:v128.ok};
 const easy=S.solve(earlier),veasy=S.verify(earlier,easy);
 check(easy.status==='OPTIMAL'&&easy.method==='prior-two-frontier'&&easy.cost===1259927&&veasy.ok,'prior proof retained');
 const easy128={status:easy.status,method:easy.method,minimum:easy.cost,verified:veasy.ok};
 const small64=S.solve(mid64,{forceSymbolic:true}),v64=S.verify(mid64,small64);
 check(small64.status==='OPTIMAL'&&small64.cost===310398&&v64.ok,'64 forced symbolic');
 const scale64={minimum:small64.cost,work:small64.metrics.work,verified:v64.ok,
  symbolicClasses:small64.selector.classNodes,rawSpendsEnumerated:small64.selector.rawSpendsEnumerated};
 // New small exact nonmetric differentials; refuse when the symbolic
 // single-exception theorem cannot apply, never fabricate an optimum.
 let srcSeed=531119;const random=n=>{srcSeed=(Math.imul(srcSeed,1664525)+1013904223)>>>0;return(srcSeed>>>8)%n;};
 const small={samples:0,optimal:0,symbolic:0,prior:0,unknown:0,verifiedWidthRefusals:0,
  forcedSymbolic:0,differentialMismatches:0};
 for(const n of [4,6,8])for(let trial=0;trial<32;trial++){
  const gap=12+random(100),spread=15+random(95),costs=Array.from({length:n},()=>Array(n).fill(0));
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
   const p=Math.floor(i/2),q=Math.floor(j/2);
   const c=p===q?random(31):gap*Math.abs(p-q)+random(spread+1);
   costs[i][j]=costs[j][i]=c;
  }
  const s={kind:'symmetric-tsp',costs},r=S.solve(s),baseline=T.denseReference(s);
  check(baseline.status==='OPTIMAL','dense oracle');
  if(r.status==='OPTIMAL'){
   const v=S.verify(s,r);
   check(v.ok&&r.cost===baseline.cost,'independent small-source exact '+n+'/'+trial);
   small.optimal++;small[r.method==='symbolic-layered-min-plus'?'symbolic':'prior']++;
   if(trial%5===0&&r.method==='prior-two-frontier'){
    const forced=S.solve(s,{forceSymbolic:true});
    if(forced.status==='OPTIMAL'){
     const vf=S.verify(s,forced);
     check(vf.ok&&forced.cost===baseline.cost,'forced symbolic exact');
     small.forcedSymbolic++;
    }
   }
  }else{
   check(['symbolic-width','no-price-ground'].includes(r.reason),'scoped UNKNOWN');
   small.unknown++;
   if(r.reason==='symbolic-width'){
    const vf=S.verifyRefusal(s,r);check(vf.ok,'source width refusal');
    small.verifiedWidthRefusals++;
   }
  }
  small.samples++;
 }
 const forgery={source:false,price:false,upper:false,lower:false,tour:false,cost:false,
  budget:false,guard:false,reachability:false,suffix:false,classes:false,transition:false,
  metrics:false,gauge:false,method:false,sourceMatrix:false,prior:false,status:false,refusal:false};
 let z=clone(s8);z.source+=':spoof';forgery.source=!S.verify(source8,z).ok;
 z=clone(s8);z.prices[0]+=100;forgery.price=!S.verify(source8,z).ok;
 z=clone(s8);z.upper.cost--;forgery.upper=!S.verify(source8,z).ok;
 z=clone(s8);z.lower++;forgery.lower=!S.verify(source8,z).ok;
 z=clone(s8);z.tour[1]=z.tour[2];forgery.tour=!S.verify(source8,z).ok;
 z=clone(s8);z.cost++;forgery.cost=!S.verify(source8,z).ok;
 z=clone(s8);z.slack++;forgery.budget=!S.verify(source8,z).ok;
 z=clone(s8);z.selector.affordable[0]=false;forgery.guard=!S.verify(source8,z).ok;
 z=clone(s8);z.selector.past[1]=false;forgery.reachability=!S.verify(source8,z).ok;
 z=clone(s8);z.selector.future[1]=false;forgery.suffix=!S.verify(source8,z).ok;
 z=clone(s8);z.selector.layers[1].pop();forgery.classes=!S.verify(source8,z).ok;
 z=clone(s8);z.selector.transitions[1][1][0]=99;forgery.transition=!S.verify(source8,z).ok;
 z=clone(s8);z.selector.rawSpendsEnumerated=1;forgery.metrics=!S.verify(source8,z).ok;
 z=clone(s8);z.operator.gaugeRootCost++;forgery.gauge=!S.verify(source8,z).ok;
 z=clone(s8);z.method='guessed';forgery.method=!S.verify(source8,z).ok;
 const changed=clone(source8);changed.costs[0][1]++;changed.costs[1][0]++;
 forgery.sourceMatrix=!S.verify(changed,s8).ok;
 z=clone(easy);z.previous.cost++;forgery.prior=!S.verify(earlier,z).ok;
 z=clone(s8);z.status='UNKNOWN';forgery.status=!S.verify(source8,z).ok;
 z=clone(s8);z.status='UNKNOWN';z.reason='symbolic-width';forgery.refusal=!S.verifyRefusal(source8,z).ok;
 check(Object.values(forgery).every(Boolean),'forged receipts rejected');
 const zero=S.solve(source8,{maxWork:0});
 check(zero.status==='UNKNOWN'&&zero.reason==='no-price-ground','zero budget refusal');
 return {schema:'TSP-005',theorem:'Under U-L<4 min(lambda), spent future action language is {all-ones}; free language differs iff an affordable suffix cut exists. Reachable spent iff an earlier affordable cut exists.',
  selectors,separating,held128,easy128,scale64,small,forgery,zeroBudget:zero.reason,
  scope:'Source-qualified exact bounded-width TSP; symbolic selector formation O(cuts) excluding path-operator construction; no claim of universal TSP efficiency'};
}
console.log(JSON.stringify(campaign(),null,2));
