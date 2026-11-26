// TSP-004 — Exact price-selector quotient and layered min-plus path Ground.
'use strict';
const T=require('./tsp_ground.js');
const C=require('./cut_path_ground.js');
const P=require('./exception_frontier_ground.js');
const key=(c,q)=>q+'|'+c.map(p=>p.join(',')).join(';');
const source=s=>JSON.stringify({kind:s.kind,costs:s.costs});
function meter(limit){
 if(!Number.isSafeInteger(limit)||limit<0)throw Error('work option');
 return {work:0,phase:'setup',phases:{},tick(n=1){
  if(this.work+n>limit)throw Error('work');
  this.work+=n;this.phases[this.phase]=(this.phases[this.phase]||0)+n;
 }};
}
function guard(prices,slack){
 return Array.isArray(prices)&&prices.length>=1&&prices.length<=63&&
 prices.every(x=>Number.isSafeInteger(x)&&x>0&&2*x<=Number.MAX_SAFE_INTEGER)&&
 Number.isSafeInteger(slack)&&slack>=0&&slack<4*Math.min(...prices);
}
// Raw selector states retain the exact cumulative price cost. A layer
// transition chooses one or two path components at that proper prefix.
function formSelector(prices,slack){
 if(!guard(prices,slack))throw Error('selector-width');
 const n=prices.length,raw=[[0]];
 for(let j=0;j<n;j++){
  const next=new Set();
  for(const spent of raw[j]){
   next.add(spent);
   if(spent+2*prices[j]<=slack)next.add(spent+2*prices[j]);
  }
  raw.push([...next].sort((a,b)=>a-b));
 }
 const names=Array(n+1),ids=Array(n+1),transitions=Array(n);
 ids[n]=raw[n].map(()=>0);names[n]=['terminal'];
 for(let j=n-1;j>=0;j--){
  const index=new Map(raw[j+1].map((b,i)=>[b,ids[j+1][i]]));
  const signatures=raw[j].map(spent=>{
   const yes=index.get(spent),extra=index.get(spent+2*prices[j]);
   return '1:'+yes+(extra===undefined?'':'|2:'+extra);
  });
  names[j]=[...new Set(signatures)].sort();
  ids[j]=signatures.map(s=>names[j].indexOf(s));
  const tr=names[j].map(sig=>{
   const m=/^1:(\d+)(?:\|2:(\d+))?$/.exec(sig);
   if(!m)throw Error('selector signature');
   return [Number(m[1]),m[2]===undefined?null:Number(m[2])];
  });
  transitions[j]=tr;
 }
 const layers=raw.map((spends,j)=>spends.map((spent,i)=>[spent,ids[j][i]]));
 return {schema:'tsp004.future-selector.v1',slack,prices:prices.slice(),layers,transitions,
  rawStates:layers.reduce((t,a)=>t+a.length,0),
  futureClasses:layers.reduce((t,a)=>t+new Set(a.map(x=>x[1])).size,0),
  classCounts:layers.map(a=>new Set(a.map(x=>x[1])).size)};
}
// Independent selector checker. It builds the raw budget transition system
// from source prices, and tests all ordered state-pair future congruences.
// Distinct classes must have distinct successor-language signatures.
function verifySelector(prices,slack,machine){
 if(!guard(prices,slack)||!machine||machine.schema!=='tsp004.future-selector.v1'||
  machine.slack!==slack||JSON.stringify(machine.prices)!==JSON.stringify(prices)||
  !Array.isArray(machine.layers)||machine.layers.length!==prices.length+1||
  !Array.isArray(machine.transitions)||machine.transitions.length!==prices.length)
  return {ok:false,reason:'shape'};
 const n=prices.length,all=[[0]];
 for(let j=0;j<n;j++){
  const values=[];
  for(const b of all[j]){
   values.push(b);
   if(b+2*prices[j]<=slack)values.push(b+2*prices[j]);
  }
  all.push([...new Set(values)].sort((a,b)=>a-b));
 }
 const computed=Array(n+1),sig=Array(n+1);
 sig[n]=new Map(all[n].map(b=>[b,'END']));
 computed[n]=new Map(all[n].map(b=>[b,0]));
 for(let j=n-1;j>=0;j--){
  const r=new Map();
  for(const b of all[j]){
   const zero=sig[j+1].get(b),inc=sig[j+1].get(b+2*prices[j]);
   r.set(b,'1:'+zero+(inc===undefined?'':'|2:'+inc));
  }
  sig[j]=r;
  const names=[...new Set(r.values())].sort();
  computed[j]=new Map([...r].map(([b,s])=>[b,names.indexOf(s)]));
 }
 for(let j=0;j<=n;j++){
  const layer=machine.layers[j];
  if(!Array.isArray(layer)||layer.length!==all[j].length)return {ok:false,reason:'raw-states'};
  const actual=new Map();
  for(let i=0;i<layer.length;i++){
   const row=layer[i];
   if(!Array.isArray(row)||row.length!==2||row[0]!==all[j][i]||!Number.isInteger(row[1])||row[1]<0)
    return {ok:false,reason:'raw-state'};
   actual.set(row[0],row[1]);
  }
  for(const b of all[j])for(const c of all[j]){
   const same=actual.get(b)===actual.get(c);
   if(same!==(sig[j].get(b)===sig[j].get(c)))return{ok:false,reason:'future-equivalence'};
  }
  const groups=new Map();
  for(const b of all[j]){const cls=actual.get(b);groups.set(cls,(groups.get(cls)||[]).concat(b));}
  if([...groups.keys()].sort((a,b)=>a-b).some((x,i)=>x!==i))return {ok:false,reason:'class-gap'};
  if(j===n)continue;
  const rows=machine.transitions[j];
  if(!Array.isArray(rows)||rows.length!==groups.size)return {ok:false,reason:'transition-shape'};
  const next=new Map(machine.layers[j+1]);
  for(const [cls,members] of groups){
   const observed=rows[cls];
   if(!Array.isArray(observed)||observed.length!==2)return {ok:false,reason:'transition-row'};
   for(const b of members){
    const expected=[next.get(b),next.get(b+2*prices[j])??null];
    if(observed[0]!==expected[0]||observed[1]!==expected[1])
     return {ok:false,reason:'transition-congruence'};
   }
  }
 }
 const raw=all.reduce((t,a)=>t+a.length,0),
 classes=machine.layers.reduce((t,a)=>t+new Set(a.map(z=>z[1])).size,0);
 if(machine.rawStates!==raw||machine.futureClasses!==classes||
  JSON.stringify(machine.classCounts)!==JSON.stringify(machine.layers.map(a=>new Set(a.map(x=>x[1])).size)))
  return {ok:false,reason:'metrics'};
 return {ok:true,rawStates:raw,futureClasses:classes};
}
function nextClass(machine,step,cls,count){
 if(step===machine.prices.length)return count===1?0:null;
 return machine.transitions[step]?.[cls]?.[count-1]??null;
}
// One layer is a min-plus operator on (unordered path endpoints,
// future-selector class). The original local edge additions are the
// exact coefficients. Duplicate transitions are min-combined.
function compile(s,G,machine,U,M,{maxArcs=1000000}={}){
 const n=G.length,layers=[],allNodes=[];
 M.phase='layer-initialization';
 const [a,b]=G[0],initial=[
  {components:[[a,b]],cost:s.costs[a][b],added:[[a,b]],prev:null,count:1},
  {components:[[a,a],[b,b]],cost:0,added:[],prev:null,count:2}
 ],first=new Map(),q0=machine.layers[0][0][1];
 for(const v of initial){
  const cls=nextClass(machine,0,q0,v.count);
  if(cls===null||v.cost>U)continue;
  const z={components:v.components,cls,cost:v.cost,added:v.added,prev:null,arcs:new Map()};
  first.set(key(v.components,cls),z);
 }
 if(!first.size)throw Error('empty first layer');
 layers.push(first);allNodes.push(...first.values());
 let proposals=0,uniqueArcs=0,peak=first.size;
 for(let step=1;step<n;step++){
  M.phase='min-plus-formation';
  const [a,b]=G[step],last=step===n-1,out=new Map();
  for(const from of layers.at(-1).values())for(const count of last?[1]:[1,2]){
   const cls=nextClass(machine,step,from.cls,count);
   if(cls===null)continue;
   const candidates=P.propose(from.components,a,b,count,M);
   for(const move of candidates){
    M.tick();proposals++;
    let extra=0;for(const [u,v] of move.added){M.tick();extra+=s.costs[u][v];}
    const newCost=from.cost+extra;
    if(newCost>U)continue;
    const toKey=key(move.components,cls);
    let target=out.get(toKey);
    if(!target){target={components:move.components,cls,cost:newCost,added:move.added,prev:from,arcs:new Map()};
     out.set(toKey,target);
    }else if(newCost<target.cost){target.cost=newCost;target.added=move.added;target.prev=from;}
    const prior=from.arcs.get(toKey);
    if(!prior||extra<prior.weight){
     if(!prior)uniqueArcs++;
     from.arcs.set(toKey,{to:toKey,weight:extra});
    }
    if(uniqueArcs>maxArcs)throw Error('arc-cap');
   }
  }
  if(!out.size)throw Error('empty layer');
  layers.push(out);allNodes.push(...out.values());peak=Math.max(peak,out.size);
 }
 M.phase='min-plus-close';
 let winner=null,cost=Infinity;
 for(const node of layers.at(-1).values()){
  const [u,v]=node.components[0];
  if(u===v)continue;
  M.tick();
  const value=node.cost+s.costs[u][v];
  if(value<cost){cost=value;winner=node;}
 }
 if(!winner||cost>U)throw Error('missing exact complete path');
 M.phase='backpointer-lift';
 const tour=P.tourFromRecord(s,winner,M);
 if(T.tourCost(s,tour,M)!==cost)throw Error('tour cost mismatch');
 // Backward Bellman normalization. For every admitted source arc
 // w'(u,v) = w(u,v) + h(v)-h(u) >= 0.
 // It telescopes, and its zero-cost arcs are locally optimal suffix choices.
 M.phase='backward-min-plus';
 const last=layers.at(-1);for(const z of last.values()){
  const [u,v]=z.components[0];z.h=u===v?Infinity:s.costs[u][v];
 }
 for(let i=layers.length-2;i>=0;i--){
  const following=layers[i+1];
  for(const node of layers[i].values()){
   let best=Infinity;
   for(const e of node.arcs.values()){
    M.tick();
    const to=following.get(e.to);
    if(!to)throw Error('unbound operator');
    best=Math.min(best,e.weight+to.h);
   }
   node.h=best;
  }
 }
 let minReduced=Infinity,zeroReduced=0,nonnegative=true,finiteArcs=0;
 for(let i=0;i<layers.length-1;i++)for(const node of layers[i].values())for(const e of node.arcs.values()){
  const target=layers[i+1].get(e.to);
  if(!Number.isFinite(node.h)||!Number.isFinite(target.h))continue;
  M.tick();finiteArcs++;
  const w=e.weight+target.h-node.h;
  if(w<0)nonnegative=false;
  if(w===0)zeroReduced++;
  minReduced=Math.min(minReduced,w);
 }
 let byGauge=Infinity;
 for(const node of layers[0].values()){M.tick();byGauge=Math.min(byGauge,node.cost+node.h);}
 if(!nonnegative||byGauge!==cost)throw Error('bellman gauge mismatch');
 return {cost,tour,operator:{layers:layers.length,states:allNodes.length,peakStates:peak,
  attemptedLocalTransitions:proposals,uniqueArcs,finiteArcs,zeroReducedArcs:zeroReduced,
  minimumReducedCost:minReduced===Infinity?null:minReduced,gaugeRootCost:byGauge,
  forwardMinimum:cost,selectorClassesUsed:[...new Set(allNodes.map(z=>z.cls))].length}};
}
function solve(s,{maxWork=60000000,maxArcs=1000000,forceLayered=false}={}){
 if(!T.valid(s)||typeof forceLayered!=='boolean'||!Number.isSafeInteger(maxArcs)||maxArcs<1)throw Error('source/options');
 const M=meter(maxWork),id=source(s);
 try{
  M.phase='source-cut-construction';
  const prior=C.solve(s,{maxWork:Math.max(0,maxWork-M.work)});
  M.tick(prior.metrics?.work??0);
  if(prior.status==='OPTIMAL'&&!forceLayered)
   return {source:id,status:'OPTIMAL',method:'prior-two-frontier',
    cost:prior.cost,tour:prior.tour,previous:prior,metrics:{work:M.work,phases:M.phases}};
  if(!prior.groups||!prior.prices||!prior.upper)return {source:id,status:'UNKNOWN',reason:'no-price-ground',
    previous:prior,metrics:{work:M.work,phases:M.phases}};
  const slack=prior.upper.cost-prior.lower;
  if(!guard(prior.prices,slack))return {source:id,status:'UNKNOWN',reason:'selector-width',
   lower:prior.lower,upper:prior.upper,groups:prior.groups,prices:prior.prices,slack,
   metrics:{work:M.work,phases:M.phases}};
  M.phase='future-selector-compilation';
  const machine=formSelector(prior.prices,slack);
  M.tick(machine.rawStates+machine.futureClasses);
  const result=compile(s,prior.groups,machine,prior.upper.cost,M,{maxArcs});
  return {source:id,status:'OPTIMAL',method:'layered-min-plus',
   lower:prior.lower,upper:prior.upper,groups:prior.groups,prices:prior.prices,slack,
   selector:machine,cost:result.cost,tour:result.tour,operator:result.operator,
   metrics:{work:M.work,phases:M.phases}};
 }catch(e){
  if(['work','arc-cap','empty layer'].includes(e.message))
   return {source:id,status:'UNKNOWN',reason:e.message,metrics:{work:M.work,phases:M.phases}};
  throw e;
 }
}
function verify(s,r,{maxWork=120000000}={}){
 let M;
 try{
  if(!T.valid(s)||!r||r.source!==source(s)||r.status!=='OPTIMAL')return {ok:false,reason:'source'};
  if(r.method==='prior-two-frontier'){
   if(r.cost!==r.previous?.cost||JSON.stringify(r.tour)!==JSON.stringify(r.previous?.tour))
    return {ok:false,reason:'prior-shape'};
   const v=C.verify(s,r.previous,{maxWork});return {ok:v.ok,reason:v.reason??null,method:r.method,work:v.work};
  }
  if(r.method!=='layered-min-plus'||!r.upper||!Array.isArray(r.groups)||!Array.isArray(r.prices)||
   !r.selector||!r.operator)return {ok:false,reason:'shape'};
  M=meter(maxWork);M.phase='source-prices';
  const bp=C.lowerProof(s,r.groups,r.prices,M);
  const upper=T.tourCost(s,r.upper.tour,M),claimed=T.tourCost(s,r.tour,M);
  if(!bp.ok||r.lower!==bp.lower||upper===null||upper!==r.upper.cost||
     claimed===null||claimed!==r.cost||claimed>upper)return {ok:false,reason:'source-proof'};
  const slack=upper-bp.lower;
  if(slack!==r.slack||!guard(r.prices,slack))return {ok:false,reason:'price-budget'};
  M.phase='selector-independent-admission';
  const selector=verifySelector(r.prices,slack,r.selector);
  if(!selector.ok)return {ok:false,reason:selector.reason};
  M.tick(selector.rawStates);
  M.phase='original-tour-crossings';
  const crossings=C.cutCounts(r.tour,r.groups);
  const spent=crossings.reduce((sum,k,i)=>sum+(k-2)*r.prices[i],0);
  if(crossings.some(x=>x!==2&&x!==4)||crossings.filter(x=>x===4).length>1||spent>slack)
   return {ok:false,reason:'tour-outside-admitted-language'};
  // Independent source-level exactness: BFS-connected edge-mask enumeration,
  // not the producer's union-find/local operators or selector DP table.
  M.phase='independent-exact-interface';
  const exact=P.independentMinimum(s,r.groups,r.prices,upper,slack,M);
  if(exact.cost!==claimed)return {ok:false,reason:'global-optimality',recomputed:exact.cost};
  if(r.operator.forwardMinimum!==claimed||r.operator.gaugeRootCost!==claimed||
   r.operator.minimumReducedCost!==0||r.operator.zeroReducedArcs<1)
   return {ok:false,reason:'gauge-summary'};
  return {ok:true,work:M.work,selector,independentCost:exact.cost,independentPeak:exact.peak,
   examined:exact.examined,method:r.method};
 }catch(e){return {ok:false,reason:e.message,work:M?.work??0};}
}
function verifyRefusal(s,r,{maxWork=10000000}={}){
 let M;
 try{
  if(!T.valid(s)||!r||r.source!==source(s)||r.status!=='UNKNOWN'||
   r.reason!=='selector-width'||!r.upper||!Array.isArray(r.prices))return{ok:false,reason:'shape'};
  M=meter(maxWork);M.phase='refusal-source-price';
  const checked=C.lowerProof(s,r.groups,r.prices,M);
  const U=T.tourCost(s,r.upper.tour,M);
  if(!checked.ok||checked.lower!==r.lower||U===null||U!==r.upper.cost)
   return{ok:false,reason:'source'};
  const S=U-checked.lower;
  if(S!==r.slack||guard(r.prices,S))return{ok:false,reason:'not-refused'};
  return{ok:true,scope:'selector-not-qualified',work:M.work};
 }catch(e){return{ok:false,reason:e.message,work:M?.work??0};}
}
module.exports={solve,verify,verifyRefusal,formSelector,verifySelector,compile,guard};
