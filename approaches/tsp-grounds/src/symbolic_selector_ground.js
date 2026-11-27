// TSP-005 — Symbolic formation of a minimal future-action selector.
// Price-guard theorem compiles directly to two control modes; the producer
// never enumerates historical cumulative budget spends.
'use strict';
const T=require('./tsp_ground.js');
const C=require('./cut_path_ground.js');
const P=require('./exception_frontier_ground.js');
const Q=require('./layered_path_ground.js');
const source=s=>JSON.stringify({kind:s.kind,costs:s.costs});
function meter(limit=60000000){
 if(!Number.isSafeInteger(limit)||limit<0)throw Error('work option');
 return {work:0,phase:'setup',phases:{},tick(n=1){
  if(this.work+n>limit)throw Error('work');
  this.work+=n;this.phases[this.phase]=(this.phases[this.phase]||0)+n;
 }};
}
function qualify(lambda,B){
 return Q.guard(lambda,B)&&BigInt(B)<4n*BigInt(Math.min(...lambda));
}
// Exact symbolic source-guard formation in O(number of cuts).
// States are semantic control modes FREE and SPENT, not raw budget values.
// At layer j these differ in admissible FUTURE words iff:
//   at least one earlier cut could have consumed the exception, AND
//   at least one later-or-current cut could still consume it.
// If either is absent, there is a single future class.
function form(lambda,B){
 if(!qualify(lambda,B))throw Error('selector-width');
 const n=lambda.length,affordable=lambda.map(p=>2*p<=B),
  past=new Array(n+1),future=new Array(n+1),distinct=new Array(n+1);
 past[0]=false;
 for(let j=0;j<n;j++)past[j+1]=past[j]||affordable[j];
 future[n]=false;
 for(let j=n-1;j>=0;j--)future[j]=future[j+1]||affordable[j];
 for(let j=0;j<=n;j++)distinct[j]=past[j]&&future[j];
 const modeId=(j,used)=>distinct[j]?(used?0:1):0;
 const layers=distinct.map(d=>d?[[0,0],[1,1]]:[[0,0]]);
 const transitions=[];
 for(let j=0;j<n;j++){
  if(distinct[j]){
   transitions.push([
    [modeId(j+1,true),null],
    [modeId(j+1,false),affordable[j]?modeId(j+1,true):null]
   ]);
  }else if(past[j]){
   // No future exceptional action remains affordable, so both modes
   // are equivalent and both have only the single-path continuation.
   transitions.push([[modeId(j+1,true),null]]);
  }else{
   transitions.push([[modeId(j+1,false),affordable[j]?modeId(j+1,true):null]]);
  }
 }
 return {schema:'tsp005.symbolic-future-selector.v1',
  slack:B,prices:lambda.slice(),affordable,past,future,distinct,
  layers,transitions,classCounts:layers.map(x=>x.length),
  classNodes:layers.reduce((sum,x)=>sum+x.length,0),
  guardsTested:n,rawSpendsEnumerated:0};
}
// Independent semantic verifier: verifies every declared future class,
// its minimality and transition congruence using prefix/suffix minima.
// Does not call form(), Q.formSelector(), or enumerate historical spend
// states, and does not trust the supplied guard/transition summaries.
function verifySelector(lambda,B,machine,M){
 if(!qualify(lambda,B)||!machine||machine.schema!=='tsp005.symbolic-future-selector.v1'||
  JSON.stringify(machine.prices)!==JSON.stringify(lambda)||machine.slack!==B||
  !Array.isArray(machine.layers)||machine.layers.length!==lambda.length+1||
  !Array.isArray(machine.transitions)||machine.transitions.length!==lambda.length)
  return {ok:false,reason:'shape'};
 const n=lambda.length,available=Array(n),hasPrefix=Array(n+1),
   hasSuffix=Array(n+1),separators=Array(n+1);
 let best=Infinity,work=0;
 hasPrefix[0]=false;
 for(let j=0;j<n;j++){
  M?.tick();work++;available[j]=BigInt(2)*BigInt(lambda[j])<=BigInt(B);
  hasPrefix[j+1]=hasPrefix[j]||available[j];
 }
 hasSuffix[n]=false;
 for(let j=n-1;j>=0;j--){M?.tick();work++;hasSuffix[j]=hasSuffix[j+1]||available[j];}
 for(let j=0;j<=n;j++){
  M?.tick();work++;separators[j]=hasPrefix[j]&&hasSuffix[j];
  const cls=separators[j]?2:1;
  const layer=machine.layers[j];
  if(!Array.isArray(layer)||layer.length!==cls||!layer.every((x,i)=>
   Array.isArray(x)&&x.length===2&&x[0]===i&&x[1]===i))
   return {ok:false,reason:'minimal-future-classes'};
  if(!Array.isArray(machine.classCounts)||machine.classCounts[j]!==cls||
   !Array.isArray(machine.distinct)||machine.distinct[j]!==separators[j]||
   !Array.isArray(machine.past)||machine.past[j]!==hasPrefix[j]||
   !Array.isArray(machine.future)||machine.future[j]!==hasSuffix[j])
   return {ok:false,reason:'congruence-witness'};
 }
 const index=(j,used)=>separators[j]?(used?0:1):0;
 for(let j=0;j<n;j++){
  M?.tick();work++;
  if(!Array.isArray(machine.affordable)||machine.affordable[j]!==available[j])
   return {ok:false,reason:'cut-guard'};
  const modes=separators[j]?[true,false]:[hasPrefix[j]];
  const rows=machine.transitions[j];
  if(!Array.isArray(rows)||rows.length!==modes.length)
   return {ok:false,reason:'transition-shape'};
  for(let i=0;i<modes.length;i++){
   M?.tick();work++;
   const used=modes[i],expect=[
     index(j+1,used),
     !used&&available[j]?index(j+1,true):null
   ];
   if(!Array.isArray(rows[i])||rows[i].length!==2||
      rows[i][0]!==expect[0]||rows[i][1]!==expect[1])
    return {ok:false,reason:'future-action-transition'};
  }
  // If there are two classes, an earlier affordable cut provides a
  // reachable SPENT witness and a future affordable cut distinguishes
  // it from FREE by the one-letter action at that later cut.
  if(separators[j]&&(!hasPrefix[j]||!hasSuffix[j]))
   return {ok:false,reason:'minimality'};
 }
 for(const field of ['classNodes','guardsTested','rawSpendsEnumerated']){
  if(!Number.isSafeInteger(machine[field])||machine[field]<0)return{ok:false,reason:'metric-shape'};
 }
 const classNodes=separators.reduce((s,x)=>s+(x?2:1),0);
 if(machine.classNodes!==classNodes||machine.guardsTested!==n||
   machine.rawSpendsEnumerated!==0)
  return {ok:false,reason:'formation-metrics'};
 return {ok:true,sourceGuardChecks:work,classNodes,rawSpendsEnumerated:0,
  distinguishingLayers:separators.filter(Boolean).length,controls:n};
}
function solve(s,{maxWork=60000000,maxArcs=1000000,forceSymbolic=false}={}){
 if(!T.valid(s)||typeof forceSymbolic!=='boolean'||!Number.isSafeInteger(maxArcs)||maxArcs<1)
  throw Error('source/options');
 const M=meter(maxWork),id=source(s);
 try{
  M.phase='source-priced-ground';
  const prior=C.solve(s,{maxWork:Math.max(0,maxWork-M.work)});
  M.tick(prior.metrics?.work??0);
  if(prior.status==='OPTIMAL'&&!forceSymbolic)
   return {source:id,status:'OPTIMAL',method:'prior-two-frontier',
    tour:prior.tour,cost:prior.cost,previous:prior,metrics:{work:M.work,phases:M.phases}};
  if(!prior.groups||!prior.prices||!prior.upper)
   return {source:id,status:'UNKNOWN',reason:'no-price-ground',previous:prior,
    metrics:{work:M.work,phases:M.phases}};
  const B=prior.upper.cost-prior.lower;
  if(!qualify(prior.prices,B))
   return {source:id,status:'UNKNOWN',reason:'symbolic-width',groups:prior.groups,
    prices:prior.prices,lower:prior.lower,upper:prior.upper,slack:B,
    metrics:{work:M.work,phases:M.phases}};
  M.phase='symbolic-guard-formation';
  const machine=form(prior.prices,B);
  M.tick(machine.guardsTested+machine.classNodes);
  // Reuse exactly the TSP-004 source-cost min-plus operator.
  // It consumes the class transition table but never needs raw spends.
  const result=Q.compile(s,prior.groups,machine,prior.upper.cost,M,{maxArcs});
  return {source:id,status:'OPTIMAL',method:'symbolic-layered-min-plus',
    lower:prior.lower,upper:prior.upper,groups:prior.groups,
    prices:prior.prices,slack:B,selector:machine,
    tour:result.tour,cost:result.cost,operator:result.operator,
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
  if(!T.valid(s)||!r||r.source!==source(s)||r.status!=='OPTIMAL')return{ok:false,reason:'source'};
  if(r.method==='prior-two-frontier'){
   if(!r.previous||r.cost!==r.previous.cost||JSON.stringify(r.tour)!==JSON.stringify(r.previous.tour))
    return {ok:false,reason:'prior-shape'};
   const q=C.verify(s,r.previous,{maxWork});
   return {ok:q.ok,reason:q.reason??null,method:r.method,work:q.work??0};
  }
  if(r.method!=='symbolic-layered-min-plus'||!r.upper||!r.groups||!r.prices||!r.selector||!r.operator)
   return {ok:false,reason:'shape'};
  M=meter(maxWork);M.phase='original-source';
  const bounds=C.lowerProof(s,r.groups,r.prices,M);
  if(!bounds.ok||bounds.lower!==r.lower)return{ok:false,reason:'price'};
  const upper=T.tourCost(s,r.upper.tour,M),tour=T.tourCost(s,r.tour,M);
  if(upper===null||tour===null||upper!==r.upper.cost||tour!==r.cost||tour>upper)
   return {ok:false,reason:'tour'};
  const slack=upper-bounds.lower;
  if(r.slack!==slack||!qualify(r.prices,slack))return{ok:false,reason:'width'};
  M.phase='independent-symbolic-admission';
  const selectors=verifySelector(r.prices,slack,r.selector,M);
  if(!selectors.ok)return{ok:false,reason:selectors.reason};
  M.phase='tour-budget';
  const counts=C.cutCounts(r.tour,r.groups),charged=counts.reduce((v,k,j)=>v+2*(k/2-1)*r.prices[j],0);
  if(counts.some(k=>k!==2&&k!==4)||counts.filter(k=>k===4).length>1||charged>slack)
   return{ok:false,reason:'original-tour-outside-ground'};
  // Independent complete min-cost path-forest evaluator (mask+BFS), not
  // producer's union-find or compiled operator and no Q.verifySelector.
  M.phase='source-optimality-replay';
  const exact=P.independentMinimum(s,r.groups,r.prices,upper,slack,M);
  if(exact.cost!==r.cost)return{ok:false,reason:'independent-global-optimum',minimum:exact.cost};
  if(r.operator.forwardMinimum!==r.cost||r.operator.gaugeRootCost!==r.cost||
    r.operator.minimumReducedCost!==0||r.operator.zeroReducedArcs<1)
   return{ok:false,reason:'gauge-summary'};
  return {ok:true,method:r.method,work:M.work,selector:selectors,
    exactCost:exact.cost,independentPeak:exact.peak,examined:exact.examined};
 }catch(e){return{ok:false,reason:e.message,work:M?.work??0};}
}
function verifyRefusal(s,r,{maxWork=10000000}={}){
 let M;
 try{
  if(!T.valid(s)||!r||r.source!==source(s)||r.status!=='UNKNOWN'||r.reason!=='symbolic-width')
   return{ok:false,reason:'shape'};
  M=meter(maxWork);
  const bounds=C.lowerProof(s,r.groups,r.prices,M);
  const upper=T.tourCost(s,r.upper.tour,M),slack=upper-bounds.lower;
  if(!bounds.ok||upper===null||upper!==r.upper.cost||bounds.lower!==r.lower||
   slack!==r.slack||qualify(r.prices,slack))
   return{ok:false,reason:'unqualified'};
  return {ok:true,work:M.work,scope:'original-price-inequality-insufficient'};
 }catch(e){return{ok:false,reason:e.message,work:M?.work??0};}
}
module.exports={form,verifySelector,solve,verify,verifyRefusal,qualify};
