"use strict";
function campaign(G,O,D){
const ok=(b,m)=>{if(!b)throw Error(m)},copy=x=>JSON.parse(JSON.stringify(x));
let seed=0xbab73c19;function next(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function source(n,random=true){let clauses=[];for(let i=0;i<(random?Math.floor(4.26*n):next(15));i++){let v=new Set(),w=random?3:next(Math.min(n,4)+1);while(v.size<w)v.add(1+next(n));clauses.push([...v].map(x=>next(2)?x:-x))}return {kind:"cnf",n,clauses}}
let small=0,smallEvents=0;for(let j=0;j<36;j++){let s=source(1+next(7),false),r=D.solve(s),h=O.open(s,r),b=G.build(s,r,h),g=G.open(s,r,b.ground),Q=[],m=Array(s.n+1).fill(3);ok(b.status==="exact"&&g.status==="admitted","small admission");
 for(let i=0;i<10;i++){let E=[{v:1+next(s.n),mask:next(4)}];m[E[0].v]=E[0].mask;let q=g.query(E),p=h.query(E),c=0;for(let x=0;x<2**s.n;x++)if(s.clauses.every(cl=>cl.some(l=>((x>>(Math.abs(l)-1))&1)===Number(l>0)))&&Array.from({length:s.n},(_,v)=>v+1).every(v=>m[v]&(1<<((x>>(v-1))&1))))c++;ok(q.status==="exact"&&p.count===q.count&&q.count===String(c),"small event");Q.push(q);smallEvents++}
 ok(G.verifyBatch(s,r,b.ground,Q),"small replay");small++;
}
let rows=[];const work=600000,verification=1200000;
for(const n of [20,28,36,44,52])for(let trial=0;trial<2;trial++){
 const s=source(n),r=D.solve(s,{work,verification});if(r.status!=="exact"){rows.push({n,trial,status:"UNKNOWN",reason:r.reason});continue}
 const h=O.open(s,r,{work,verification});if(h.status!=="admitted"){rows.push({n,trial,status:"UNKNOWN",reason:h.reason});continue}
 const b=G.build(s,r,h,{work,verification,modelCap:256});if(b.status!=="exact"){rows.push({n,trial,status:"UNKNOWN",reason:b.reason,count:r.count,buildWork:b.work,buildVerification:b.verificationWork});continue}
 const g=G.open(s,r,b.ground,{work,verification});ok(g.status==="admitted","geometry");
 const setup=b.work+b.verificationWork+g.work+g.verificationWork;
 let train=[],test=[],Q=[],pQ=[],breakeven=null,sumD=0,sumG=0,chosen;
 for(let i=0;i<160;i++){let v=1+next(n),mask=next(3)+1;let E=[{v,mask}];if(i%8===0)E=[{v,mask},{v:v%n+1,mask:3}];let p=h.query(E),q=g.query(E);ok(p.status==="exact"&&q.status==="exact"&&p.count===q.count,"agreement");Q.push(q);pQ.push(p);let c={dag:p.work,geometry:q.work};(i<16?train:test).push(c);sumD+=p.work;sumG+=q.work;if(breakeven===null&&setup+sumG<sumD)breakeven=i+1;
 }
 // Select for a declared 144-event future horizon from 16 calibration events.
 // Acquisition is fully charged even if the candidate loses. No claim that
 // calibration or forecast guarantees optimality.
 const sum=(a,k)=>a.reduce((z,x)=>z+x[k],0),td=sum(train,"dag"),tg=sum(train,"geometry"),hd=sum(test,"dag"),hg=sum(test,"geometry");
 chosen=setup+9*tg<9*td?"geometry":"dag";
 let a={work:0},v={work:0};ok(O.verifyBatch(s,r,pQ,{verification:20000000,telemetry:a})&&G.verifyBatch(s,r,b.ground,Q,{verification:20000000,telemetry:v}),"batch");
 rows.push({n,trial,status:"exact",count:r.count,setup,build:{work:b.work,verification:b.verificationWork},admission:{work:g.work,verification:g.verificationWork},train:{events:16,dag:td,geometry:tg},heldOut:{events:144,dag:hd,geometry:hg},chosen,chosenHeldOut:chosen==="geometry"?hg:hd,breakeven,totalDag:sumD,totalGeometry:sumG,external:{dag:a.work,geometry:v.work},modelBytes:JSON.stringify(b.ground).length});
}
let s={kind:"cnf",n:3,clauses:[[1,2]]},r=D.solve(s),h=O.open(s,r),b=G.build(s,r,h),g=G.open(s,r,b.ground),q=g.query([{v:1,mask:1}]);let tamper=0;
for(const edit of [x=>x.models.pop(),x=>x.models[0]=x.models[1],x=>x.models[0]="000",x=>x.count="99"]){let x=copy(b.ground);edit(x);ok(!G.verifyBatch(s,r,x,[q]),"tamper");tamper++}
let bad=copy(q);bad.count="99";ok(!G.verifyBatch(s,r,b.ground,[bad]),"event tamper");tamper++;
let rev=g.revision(),count=g.count();ok(g.query([{v:2,mask:1}],{work:0}).status==="UNKNOWN"&&g.revision()===rev&&g.count()===count,"atomic");ok(g.query([],{expectedRevision:0}).reason==="stale-revision","stale");ok(G.build(s,r,h,{modelCap:1}).reason==="model-cap","cap");ok(!G.verifyBatch(s,r,b.ground,[q],{verification:0}),"check cap");
return {study:"DGN-014",small,smallEvents,tamperRejected:tamper,controls:4,rows};
}
console.log(JSON.stringify(campaign(require('../src/model_geometry.js'),require('../src/computation_observer.js'),require('../../adaptive-interpreter/src/dense_count.js')),null,2));
