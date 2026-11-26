// TSP-006: two necessary exceptional units, symbolic suffix languages,
// and independently checked exact repair under changing source costs.
'use strict';
const R=require('../src/threshold_path_ground.js');
const T=require('../src/tsp_ground.js');
const C=require('../src/cut_path_ground.js');
function campaign(){
 const check=(x,m)=>{if(!x)throw Error(m);},clone=x=>JSON.parse(JSON.stringify(x));
 const same=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const G=[[0,1],[2,3],[4,5],[6,7]],p=[10,10,10],B=50;
 const witness=[0,2,4,6,7,5,3,1];
 const two={kind:'symmetric-tsp',costs:[
 [0,0,10,110,120,120,130,130],[0,0,110,27,120,120,30,130],
 [10,110,0,100,26,110,120,20],[110,27,100,0,10,10,120,120],
 [120,120,26,10,0,100,10,110],[120,120,110,10,100,0,110,10],
 [130,30,120,120,10,110,0,17],[130,130,20,120,110,10,17,0]]};
 const three={kind:'symmetric-tsp',costs:[
 [0,0,22,110,120,120,130,30],[0,0,110,23,120,20,130,130],
 [22,110,0,100,10,110,20,120],[110,23,100,0,10,10,120,120],
 [120,120,10,10,0,100,22,110],[120,20,110,10,100,0,110,23],
 [130,130,20,120,22,110,0,0],[30,130,120,120,110,23,0,0]]};
 function restricted(s,accept){
  let min=Infinity,count=0;
  function walk(path,left){
   if(!left.length){
    count++;if(accept(C.cutCounts(path,G)))min=Math.min(min,T.tourCost(s,path));return;
   }
   for(const u of left)walk([...path,u],left.filter(x=>x!==u));
  }
  walk([0],[1,2,3,4,5,6,7]);return{minimum:min,permutations:count};
 }
 const cases=[];
 for(const [s,type,accept,cross] of [
  [two,'two-exception-boundaries',k=>k.reduce((v,x)=>v+x/2-1,0)<=1,[2,4,4]],
  [three,'three-path-components',k=>Math.max(...k)<=4,[2,6,2]]
 ]){
  const result=R.createSession(G,p,B).update(s,witness),proof=R.verify(s,result),oracle=T.denseReference(s),restriction=restricted(s,accept);
  check(result.status==='OPTIMAL'&&result.cost===100&&proof.ok&&oracle.cost===100,'separating exact '+type);
  check(restriction.minimum===110&&same(C.cutCounts(result.tour,G),cross),'necessary structural width '+type);
  cases.push({type,matrix:s.costs,groups:G,prices:p,budget:B,upper:T.tourCost(s,witness),lower:result.lower,
   optimum:result.cost,tour:result.tour,crossings:cross,restricted:restriction,independent:proof.method,proofWork:proof.work});
 }
 // Direct exhaustive future words, plus raw-history reachability, for
 // small price systems. Neither uses the producer's threshold recurrence.
 let selectors=0,capacityPairs=0,reachableChecks=0,transitionChecks=0;
 function test(p,B){
  const q=R.formSelector(p,B);
  check(R.verifySelector(p,B,q).ok,'threshold checker');
  const rank=(xs,b)=>xs.filter(x=>x<=b).length-1;
  let spends=new Set([0]);
  for(let j=0;j<=p.length;j++){
   const words=[];
   function enumerate(i,c,w){
    if(i===p.length){words.push([c,w]);return;}
    for(let e=0;e<=2;e++)if(c+2*e*p[i]<=B)enumerate(i+1,c+2*e*p[i],w+e);
   }
   enumerate(j,0,'');
   const signatures=Array.from({length:B+1},(_,b)=>words.filter(x=>x[0]<=b).map(x=>x[1]).join('|'));
   for(let a=0;a<=B;a++)for(let b=0;b<=B;b++){
    check((signatures[a]===signatures[b])===(rank(q.thresholds[j],a)===rank(q.thresholds[j],b)),'suffix minimality');capacityPairs++;
   }
   const reachable=[...new Set([...spends].map(x=>rank(q.thresholds[j],B-x)))].sort((a,b)=>a-b);
   check(same(reachable,q.reachable[j]),'reachable quotient');reachableChecks++;
   if(j===p.length)break;
   const next=new Set(),rows=new Map(q.transitions[j]);
   for(const spent of spends)for(let e=0;e<=2;e++){
    const x=spent+2*e*p[j],expected=x<=B?rank(q.thresholds[j+1],B-x):null;
    check(rows.get(rank(q.thresholds[j],B-spent))[e]===expected,'raw to threshold congruence');transitionChecks++;
    if(x<=B)next.add(x);
   }
   spends=next;
  }
  selectors++;
 }
 for(let n=1;n<=3;n++){
  function walk(a){if(a.length===n){for(let b=0;b<6*Math.min(...a);b++)test(a,b);return;}for(let k=1;k<=4;k++)walk([...a,k]);}
  walk([]);
 }
 test([4,5,7,9],23);test([7,4,8,5,6],23);
 // Original 8-city single-exception source, automatic price construction.
 const old8={kind:'symmetric-tsp',costs:[
 [0,8,69,60,110,141,83,136],[8,0,79,27,65,49,79,111],
 [69,79,0,2,122,27,87,49],[60,27,2,0,86,24,61,94],
 [110,65,122,86,0,2,114,117],[141,49,27,24,2,0,105,28],
 [83,79,87,61,114,105,0,3],[136,111,49,94,117,28,3,0]]};
 const old=R.solve(old8),oldProof=R.verify(old8,old);
 check(old.cost===236&&oldProof.ok,'prior exact route');
 // Fresh source controls, including automatic width qualification/refusal.
 let seed=587932;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 let qualified=0,refused=0,twoUnitEnvelope=0;
 for(let i=0;i<160;i++){
  const n=6+2*(i%3),gap=20+rnd(40),noise=20+rnd(100),costs=Array.from({length:n},()=>Array(n).fill(0));
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){
   const x=a>>1,y=b>>1;costs[a][b]=costs[b][a]=x===y?rnd(12):gap*Math.abs(x-y)+rnd(noise+1);
  }
  const s={kind:'symmetric-tsp',costs},r=R.solve(s),d=T.denseReference(s);
  if(r.status==='OPTIMAL'){
   check(r.cost===d.cost&&R.verify(s,r).ok,'automatic exact differential '+i);qualified++;
   if(r.budget>=4*Math.min(...r.prices))twoUnitEnvelope++;
  }else{check(r.status==='UNKNOWN','scoped refusal');refused++;}
 }
 // Noisy city: same source prices and budget, observed edge-cost changes.
 const n=16,groups=Array.from({length:n/2},(_,i)=>[2*i,2*i+1]),prices=groups.slice(1).map(()=>1000),budget=4500;
 let state=998721;const rand=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return(state>>>8)%n};
 let s={kind:'symmetric-tsp',costs:Array.from({length:n},()=>Array(n).fill(0))};
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)s.costs[a][b]=s.costs[b][a]=1000*Math.abs((a>>1)-(b>>1))+rand(151);
 const w=[...Array.from({length:n/2},(_,i)=>2*i),...Array.from({length:n/2},(_,i)=>n-1-2*i)];
 const session=R.createSession(groups,prices,budget);
 const snapshots=[];
 function record(current,prior,edge){
  const result=session.update(current,w),fresh=R.createSession(groups,prices,budget).update(current,w),proof=R.verify(current,result);
  check(result.status==='OPTIMAL'&&fresh.status==='OPTIMAL'&&proof.ok&&fresh.cost===result.cost,'snapshot exact');
  if(edge)check(!same(prior.tour,result.tour),'changed optimum route');
  snapshots.push({edge,cost:result.cost,tour:result.tour,witnessCost:T.tourCost(current,w),
   reusedLayers:result.metrics.reusedLayers,recomputedLayers:result.metrics.recomputedLayers,changedEdges:result.metrics.changedEdges,
   updateWork:result.metrics.work,coldWork:fresh.metrics.work,independentProofWork:proof.work,workPhases:result.metrics.parts});
  return result;
 }
 let r=record(s,null,null),lastEdge;
 for(const j of [7,6,5,7]){
  const edge=r.tour.map((a,i)=>[a,r.tour[(i+1)%n]]).find(([a,b])=>Math.max(a>>1,b>>1)===j);
  check(!!edge,'target edge');const [a,b]=edge;s=clone(s);s.costs[a][b]+=900;s.costs[b][a]+=900;
  r=record(s,r,edge);lastEdge=edge;
 }
 const cold=R.createSession(groups,prices,budget).update(s,w);
 const bad=clone(s);bad.costs[0][2]=bad.costs[2][0]=0;
 const invalid=session.update(bad,w);
 check(invalid.status==='UNKNOWN'&&invalid.reason==='envelope-invalid','price invalidation refused');
 const exhausted=session.update(s,w,{maxWork:0});check(exhausted.status==='UNKNOWN'&&exhausted.reason==='work','budget exhaustion');
 const unchanged=session.update(s,w);
 check(unchanged.status==='OPTIMAL'&&unchanged.cost===r.cost&&unchanged.metrics.reusedLayers===8&&unchanged.metrics.recomputedLayers===0,'cache continuity after refusal');
 const [a,b]=lastEdge;s=clone(s);s.costs[a][b]-=900;s.costs[b][a]-=900;
 const decreased=session.update(s,w),freshDecrease=R.createSession(groups,prices,budget).update(s,w);
 check(decreased.status==='OPTIMAL'&&decreased.cost===freshDecrease.cost&&R.verify(s,decreased).ok,'cost decrease exact');
 // Receipt mutations must not be able to mint a false optimality proof.
 const base=R.createSession(G,p,B).update(two,witness);
 const corruptions=[
  x=>{x.source+='x';},x=>{x.prices[0]++;},x=>{x.budget=60;},
  x=>{x.upper.cost++;},x=>{x.cost--;},x=>{x.tour[1]=x.tour[2];},
  x=>{x.selector.thresholds[0].pop();},x=>{x.selector.reachable[1].pop();},
  x=>{x.selector.transitions[0][0][1][2]=99;},x=>{x.selector.rawHistorySpendsEnumerated=1;}
 ];
 for(const mutate of corruptions){const forged=clone(base);mutate(forged);check(!R.verify(two,forged).ok,'forged receipt');}
 return{schema:'TSP-006',theorem:'suffix price thresholds characterize exact future component-count languages under the two-extra-component price envelope',
  selectorChecks:{systems:selectors,capacityPairs,reachableChecks,transitionChecks},
  separating:cases,automatic:{priorEight:old.cost,sources:160,qualified,refused,twoUnitEnvelope},
  noisyCity:{n,groups,prices,budget,selectorFormationWork:session.formationWork,snapshots,
   invalidEnvelope:invalid.reason,exhausted:exhausted.reason,unchanged:{cost:unchanged.cost,reusedLayers:unchanged.metrics.reusedLayers,updateWork:unchanged.metrics.work},
   decrease:{edge:lastEdge,cost:decreased.cost,updateWork:decreased.metrics.work,coldWork:freshDecrease.metrics.work,reusedLayers:decreased.metrics.reusedLayers,verified:true}},
  corruptionsRejected:corruptions.length,
  scope:'Exact fixed-price-envelope snapshots, not online routing under future unknown changes. Diagnostic counters exclude external sensing, full machine cost and separately measured proof replay.'};
}
console.log(JSON.stringify(campaign(),null,2));
