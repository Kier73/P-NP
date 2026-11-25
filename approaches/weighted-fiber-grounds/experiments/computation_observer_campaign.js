"use strict";
function campaign(O,D){
 const ok=(b,m)=>{if(!b)throw Error(m)},copy=x=>JSON.parse(JSON.stringify(x));
 let seed=0x4c5a883d;function next(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
 function source(n,random=true){let clauses=[];for(let i=0;i<(random?Math.floor(4.26*n):next(15));i++){let v=new Set();const w=random?3:next(Math.min(n,4)+1);while(v.size<w)v.add(1+next(n));clauses.push([...v].map(x=>next(2)?x:-x))}return {kind:"cnf",n,clauses}}
 function conditioned(s,m){let clauses=s.clauses.slice();for(let v=1;v<=s.n;v++){if(!(m[v]&1))clauses.push([v]);if(!(m[v]&2))clauses.push([-v])}return {...s,clauses}}
 function brute(s){let c=0;for(let x=0;x<2**s.n;x++)if(s.clauses.every(q=>q.some(l=>((x>>(Math.abs(l)-1))&1)===Number(l>0))))c++;return String(c)}
 let small=0,smallEvents=0;for(let j=0;j<48;j++){let s=source(1+next(8),false),r=D.solve(s),h=O.open(s,r),m=Array(s.n+1).fill(3),events=[];ok(h.status==="admitted","small admission");
  for(let i=0;i<12;i++){let v=1+next(s.n),mask=next(4);m[v]=mask;let q=h.query([{v,mask}]);ok(q.status==="exact"&&q.count===brute(conditioned(s,m)),"small query");events.push(q);smallEvents++}
  ok(O.verifyBatch(s,r,events),"small replay");small++;
 }
 const work=600000,verification=1200000;let rows=[];
 for(const n of [20,28,36,44,52])for(let trial=0;trial<2;trial++){
  const s=source(n),r=D.solve(s,{work,verification});
  if(r.status!=="exact"){rows.push({n,trial,status:"UNKNOWN",reason:r.reason,acquisitionProducer:r.metrics?.work??0});continue}
  const h=O.open(s,r,{work,verification});if(h.status!=="admitted"){rows.push({n,trial,status:"UNKNOWN",reason:h.reason,acquisitionProducer:r.metrics.work,admission:h});continue}
  const acquisition=r.metrics.work+r.verificationWork+h.work+h.verificationWork;
  let events=[],m=Array(n+1).fill(3),nativeTotal=0,eventTotal=0,breakeven=null,matched=0,baselineUnknown=0,firstEight=[],costs=[];
  // Distinct intentions: alternate an assumption with its removal and change
  // coordinates; include contradictory observations only in small controls.
  for(let i=0;i<24;i++){let E;if(i%2===0){let v=1+next(n),mask=1+next(2);E=[{v,mask}]}else E=[{v:events.at(-1).events[0].v,mask:3}];
   for(let e of E)m[e.v]=e.mask;let q=h.query(E,{work});ok(q.status==="exact","event");events.push(q);
   const b=D.solve(conditioned(s,m),{work,verification});if(b.status==="exact"){ok(q.count===b.count&&D.verify(conditioned(s,m),b,verification),"native agreement");matched++}else baselineUnknown++;
   const native=b.metrics?.work??0,nv=b.verificationWork??0;nativeTotal+=native+nv;eventTotal+=q.work;
   if(breakeven===null&&acquisition+eventTotal<nativeTotal)breakeven=i+1;
   costs.push({event:i+1,observer:q.work,native:native+nv,nativeStatus:b.status});if(i<8)firstEight.push(q.count);
  }
  let audit={work:0};ok(O.verifyBatch(s,r,events,{verification:20000000,telemetry:audit}),"batch replay");
  rows.push({n,trial,status:"exact",count:r.count,proofNodes:r.nodes.length,observerNodes:h.nodes,acquisition:{producer:r.metrics.work,nativeVerification:r.verificationWork,compile:h.work,admission:h.verificationWork,total:acquisition},queryCount:events.length,matched,baselineUnknown,eventTotal,nativeTotal,breakeven,externalBatchVerification:audit.work,firstEight,costs,retainedProofBytes:JSON.stringify(r).length});
 }
 let s={kind:"cnf",n:4,clauses:[[1,2],[-2,3],[4]]},r=D.solve(s),h=O.open(s,r),q=h.query([{v:1,mask:1}]),z=h.query([{v:1,mask:3}]);ok(O.verifyBatch(s,r,[q,z]),"fixture");
 let tamper=0;for(const edit of [a=>a[0].count="999",a=>a[0].events[0].mask=2,a=>a[1].baseRevision=99,a=>a[0].events[0].v=99]){let a=copy([q,z]);edit(a);ok(!O.verifyBatch(s,r,a),"tamper");tamper++}
 let old=h.count(),rev=h.revision();ok(h.query([{v:2,mask:1}],{work:0}).status==="UNKNOWN"&&h.count()===old&&h.revision()===rev,"atomic");
 ok(h.query([{v:2,mask:1}],{expectedRevision:0}).reason==="stale-revision","stale");ok(O.open(s,r,{verification:0}).status==="UNKNOWN","admission");ok(!O.verifyBatch(s,r,[q,z],{verification:0}),"verify cap");
 return {study:"DGN-013",small,smallEvents,tamperRejected:tamper,controls:4,workCap:work,verificationCap:verification,rows};
}
console.log(JSON.stringify(campaign(require('../src/computation_observer.js'),require('../../adaptive-interpreter/src/dense_count.js')),null,2));
