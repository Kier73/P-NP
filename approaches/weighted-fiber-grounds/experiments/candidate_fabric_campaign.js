"use strict";
function campaign(F,D){
const ok=(b,m)=>{if(!b)throw Error(m)},copy=x=>JSON.parse(JSON.stringify(x));
let seed=0x73d15649;function next(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function source(n,random=true){let clauses=[];for(let i=0;i<(random?Math.floor(4.26*n):next(15));i++){let v=new Set(),w=random?3:next(Math.min(n,4)+1);while(v.size<w)v.add(1+next(n));clauses.push([...v].map(x=>next(2)?x:-x))}return {kind:"cnf",n,clauses}}
function oracle(s){let c=0;for(let x=0;x<2**s.n;x++)if(s.clauses.every(q=>q.some(l=>((x>>(Math.abs(l)-1))&1)===Number(l>0))))c++;return String(c)}
let small=0,partial=0;for(let j=0;j<48;j++){let s=source(1+next(8),false),K=Array.from({length:Math.min(2,s.n)},(_,i)=>i+1),f=F.open(s,K);for(let i=0;i<2**K.length;i++){ok(f.run(i,i%2?"cpu-b":"cpu-a",["dense","affine","overlap"][i%3]=== "overlap"&&i%2===0?"dense":["dense","affine","overlap"][i%3]==="affine"&&i%2===1?"dense":["dense","affine","overlap"][i%3],100000,200000).status==="exact","small lane");let r=f.snapshot();ok(F.verify(s,r),"partial");if(i+1<2**K.length){ok(r.status==="UNKNOWN"&&r.count===null,"not complete");partial++}}
 let r=f.snapshot();ok(r.count===oracle(s),"oracle");small++}
const rows=[],work=1200000,verification=3200000;
for(const n of [36,44,52,60,72])for(let trial=0;trial<2;trial++){
 const s=source(n),degree=Array(n+1).fill(0);for(const c of s.clauses)for(const l of c)degree[Math.abs(l)]++;
 const K=Array.from({length:n},(_,i)=>i+1).sort((a,b)=>degree[b]-degree[a]||a-b).slice(0,3).sort((a,b)=>a-b);
 const f=F.open(s,K,{work,verification});
 // First frontier: eight independently assigned dense candidates.
 for(let i=0;i<8;i++)f.run(i,i%2?"cpu-b":"cpu-a","dense",70000,140000);
 const first=f.snapshot();ok(F.verify(s,first),"first");
 // Rehome unresolved lanes only. Alternate a bounded alternative-language
 // offer and a larger dense attempt, charging all abandoned/refused work.
 for(const i of first.missing)f.run(i,i%2?"cpu-a":"cpu-b",i%2?"affine":"overlap",20000,40000);
 let middle=f.snapshot();for(const i of middle.missing)f.run(i,i%2?"cpu-a":"cpu-b","dense",150000,300000);
 const last=f.snapshot(),audit={work:0};ok(F.verify(s,last,{telemetry:audit}),"final");
 ok(first.receipts.every(x=>last.receipts.some(y=>same(x,y))),"retention");
 let native=D.solve(s,{work,verification});if(native.status==="exact"){ok(D.verify(s,native,verification),"native");if(last.status==="exact")ok(last.count===native.count,"count");else ok(BigInt(last.lowerBound)<=BigInt(native.count),"lower bound")}
 const lane=last.receipts.find(x=>x.request.mode==="dense"&&x.count!=="0");let observation=null;if(lane){let h=f.observe(lane.request.lane);if(h.status==="admitted"){let v=Array.from({length:n},(_,i)=>i+1).find(v=>!K.includes(v)),a=h.query([{v,mask:1}]),b=h.query([{v,mask:2}]);ok(a.status==="exact"&&b.status==="exact"&&BigInt(a.count)+BigInt(b.count)===BigInt(lane.count),"partial observation");observation={lane:lane.request.lane,initialCount:lane.count,zero:a.count,one:b.count,formation:h.work+h.verificationWork,queryWork:a.work+b.work}}}
 rows.push({n,trial,coordinates:K,firstCommitted:first.receipts.length,middleCommitted:middle.receipts.length,finalCommitted:last.receipts.length,status:last.status,count:last.count,lowerBound:last.lowerBound,producer:last.metrics.producer,verification:last.metrics.verification,attempts:last.metrics.attempts,externalReplay:audit.work,baseline:{status:native.status,count:native.count??null,producer:native.metrics?.work??0,verification:native.verificationWork??0},observation});
}
function same(a,b){return JSON.stringify(a)===JSON.stringify(b)}
const s={kind:"cnf",n:4,clauses:[[1,2],[-2,3],[4]]},f=F.open(s,[1],{work:1000000,verification:2000000});
ok(f.assign(0,"cpu-a","overlap",10000,20000).reason==="admission","role");
const a=f.assign(0,"cpu-a","dense",10000,20000),late=f.execute(a.request);ok(f.abandon(a.request).status==="abandoned","loss");
const b=f.assign(0,"cpu-b","dense",10000,20000);ok(f.accept(late).status==="REFUSED","late");ok(f.accept(f.execute(b.request)).status==="exact","rehome");ok(f.accept(late).status==="REFUSED","duplicate");
let p=f.snapshot();ok(p.status==="UNKNOWN"&&F.verify(s,p),"partial verified");ok(f.run(1,"cpu-a","affine",10000,20000).status==="exact","finish");let r=f.snapshot();ok(r.count===oracle(s)&&F.verify(s,r),"recovered count");
let tamper=0;for(const edit of [x=>x.receipts.pop(),x=>x.receipts.push(copy(x.receipts[0])),x=>x.receipts[0].count="999",x=>x.receipts[0].request.lane=1,x=>x.frontier.coordinates=[2],x=>x.lowerBound="999"]){let x=copy(r);edit(x);ok(!F.verify(s,x),"tamper");tamper++}
ok(F.open(s,[1],{work:0}).assign(0,"cpu-a","dense",1,1).reason==="budget","budget");
return {study:"DGN-016",small,partialCertificates:partial,tamperRejected:tamper,controls:7,workCap:work,verificationCap:verification,rows};
}
console.log(JSON.stringify(campaign(require('../src/candidate_fabric.js'),require('../../adaptive-interpreter/src/dense_count.js')),null,2));
