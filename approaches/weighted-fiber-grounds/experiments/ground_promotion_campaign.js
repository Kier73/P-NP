"use strict";
function campaign(G,O,D){
 const ok=(b,m)=>{if(!b)throw Error(m)};let seed=0x34c1f27b;function next(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
 function source(n,random=true){let clauses=[];for(let i=0;i<(random?Math.floor(4.26*n):next(15));i++){let v=new Set(),w=random?3:next(Math.min(n,4)+1);while(v.size<w)v.add(1+next(n));clauses.push([...v].map(x=>next(2)?x:-x))}return {kind:"cnf",n,clauses}}
 const work=600000,verification=1200000,modelCap=256;
 function setup(s,r,h){let quote=G.quote(s,h,{work,modelCap}),p=G.promote(s,h,{work,verification,modelCap});if(quote.status==="exact"){ok(p.status==="admitted","promotion");ok(String(p.work)===quote.producer&&String(p.verificationWork)===quote.verification,"exact quote "+JSON.stringify({quote,p:p.status,work:p.work,v:p.verificationWork}));}else ok(p.status==="UNKNOWN","cap");return {quote,p}}
 let small=0;for(let j=0;j<40;j++){let s=source(1+next(7),false),r=D.solve(s),h=O.open(s,r),{quote,p}=setup(s,r,h);ok(p.status==="admitted","small");let Q=[];for(let i=0;i<8;i++){let E=[{v:1+next(s.n),mask:next(4)}],a=h.query(E),b=p.query(E);ok(a.count===b.count,"query");Q.push(b)}ok(G.verifyBatch(s,r,p.ground,Q),"verify");small++}
 let rows=[];for(const n of [20,28,36,44,52])for(let trial=0;trial<2;trial++){
  const s=source(n),r=D.solve(s,{work,verification});if(r.status!=="exact"){rows.push({n,trial,status:"UNKNOWN",reason:r.reason});continue}
  const h=O.open(s,r,{work,verification});if(h.status!=="admitted"){rows.push({n,trial,status:"UNKNOWN",reason:h.reason});continue}
  const mask=Array(n+1).fill(3),train=[];let dagEvents=[];
  for(let i=0;i<16;i++){let E=[{v:1+next(n),mask:1+next(3)}];for(const e of E)mask[e.v]=e.mask;let a=h.query(E);ok(a.status==="exact","calibration");train.push(a.work);dagEvents.push(a)}
  const quote=G.quote(s,h,{work,modelCap});if(quote.status!=="exact"){rows.push({n,trial,status:"UNKNOWN",reason:quote.reason,count:r.count,quoteWork:quote.work});continue}
  const H=1024,depth=Math.ceil(Math.log2(n)),k=Number(r.count),sync=mask.flatMap((m,v)=>v&&m!==3?[{v,mask:m}]:[]),bound=2+2*depth+k, syncBound=sync.length*(2+2*depth)+k;
  const formation=Number(BigInt(quote.producer)+BigInt(quote.verification)),mean=train.reduce((a,b)=>a+b,0)/train.length;
  // Predict before constructing the alternative. Upper bound on its charged
  // one-coordinate event work; observed mean DAG work is only a forecast.
  const chosen=mean>bound&&formation+syncBound+quote.work+H*bound<H*mean?"geometry":"dag";
  // Counterfactual arm forms the alternative even if policy rejected it.
  const p=G.promote(s,h,{work,verification,modelCap});ok(p.status==="admitted"&&String(p.work)===quote.producer&&String(p.verificationWork)===quote.verification,"quote");
  const init=p.query(sync);ok(init.status==="exact"&&init.count===h.count()&&init.work<=syncBound,"sync");
  let qEvents=[init],dagTotal=0,geometryTotal=0,breakEven=null,dagWins=0;
  for(let i=0;i<H;i++){let E=[{v:1+next(n),mask:1+next(3)}],a=h.query(E),b=p.query(E);ok(a.status==="exact"&&b.status==="exact"&&a.count===b.count&&b.work<=bound,"heldout");dagEvents.push(a);qEvents.push(b);dagTotal+=a.work;geometryTotal+=b.work;if(a.work<b.work)dagWins++;if(breakEven===null&&formation+quote.work+init.work+geometryTotal<dagTotal)breakEven=i+1;}
  const geomTotal=formation+quote.work+init.work+geometryTotal,policyTotal=quote.work+(chosen==="geometry"?formation+init.work+geometryTotal:dagTotal);
  let a={work:0};ok(G.verifyBatch(s,r,p.ground,qEvents,{verification:20000000,telemetry:a}),"external replay");
  rows.push({n,trial,status:"exact",count:r.count,calibrationMean:mean,quoteWork:quote.work,formation,producer:p.work,verification:p.verificationWork,syncWork:init.work,eventUpperBound:bound,horizon:H,chosen,dagTotal,geometryEventTotal:geometryTotal,geometryTotal:geomTotal,policyTotal,breakEven,dagWins,externalGeometryVerification:a.work});
 }
 const s={kind:"cnf",n:4,clauses:[[1,2],[-2,3]]},r=D.solve(s),h=O.open(s,r),{p}=setup(s,r,h);
 ok(G.promote(s,{...h}).reason==="authority","forged handle");
 ok(G.promote({...s,clauses:[...s.clauses,[4]]},h).reason==="authority","wrong source");
 const old=h.unrank;h.unrank=()=>({status:"exact",witness:[0,0,0,0],work:0});ok(G.promote(s,h).status==="admitted","private rank authority");h.unrank=old;
 let q=p.query([{v:1,mask:1}]);p.ground.models[0]="0000";ok(p.query([{v:1,mask:3}]).count===r.count,"detached");
 ok(G.promote(s,h,{work:0}).status==="UNKNOWN","budget");ok(G.promote(s,h,{verification:0}).status==="UNKNOWN","verification");
 return {study:"DGN-015",smallExactQuotes:small,controls:6,rows};
}
console.log(JSON.stringify(campaign(require('../src/model_geometry.js'),require('../src/computation_observer.js'),require('../../adaptive-interpreter/src/dense_count.js')),null,2));
