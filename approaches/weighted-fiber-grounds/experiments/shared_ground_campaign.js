"use strict";
function campaign(F,D,G){
const ok=(b,m)=>{if(!b)throw Error(m)},copy=x=>JSON.parse(JSON.stringify(x)),bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses});
let seed=0x91ac73e5;function next(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
const hosts=[{id:"alpha",modes:["dense","shared-dense"]},{id:"beta",modes:["dense","shared-dense"]}];
function source(n){let clauses=[];for(let i=0;i<Math.floor(n*4.26);i++){let v=new Set();while(v.size<3)v.add(1+next(n));clauses.push([...v].map(x=>next(2)?x:-x))}return {kind:"cnf",n,clauses}}
function oracle(s){let c=0;for(let x=0;x<2**s.n;x++)if(s.clauses.every(q=>q.some(l=>((x>>(Math.abs(l)-1))&1)===Number(l>0))))c++;return String(c)}
const work=1200000,verification=4000000;
function experiment(s,K){
 const plain=F.open(s,K,{work,verification,hosts}),shared=F.open(s,K,{work,verification,hosts});
 // Same total caps, eight fixed lane allocations; charge a separate
 // acquisition allowance from the shared arm before dispatch.
 const L=2**K.length,quota=Math.floor(work/L),vq=Math.floor(verification/(2*L));
 const learn=shared.learn(0,"alpha",40000,120000,{cap:64}),ledger=shared.ledger();
 ok(G.verifyLedger(s,ledger),"ledger");
 for(let i=0;i<L;i++){plain.run(i,i%2?"beta":"alpha","dense",quota,vq);shared.run(i,i%2?"beta":"alpha","shared-dense",Math.floor((work-40000)/L),Math.floor((verification-240000)/(2*L)))}
 const p=plain.snapshot(),q=shared.snapshot();let pv={work:0},qv={work:0};ok(F.verify(s,p,{telemetry:pv})&&F.verify(s,q,{telemetry:qv}),"frontier");
 if(p.status==="exact"&&q.status==="exact")ok(p.count===q.count,"global");
 for(const r of q.receipts){let z=p.receipts.find(x=>x.request.lane===r.request.lane);if(z)ok(z.count===r.count,"lane")}
 const d=D.solve(s,{work,verification});if(d.status==="exact"){ok(D.verify(s,d,verification),"native");for(const r of [p,q])if(r.status==="exact")ok(r.count===d.count,"native agreement");else ok(BigInt(r.lowerBound)<=BigInt(d.count),"lower")}
 const sum=r=>({status:r.status,count:r.count,lowerBound:r.lowerBound,covered:r.receipts.length,producer:r.metrics.producer,verification:r.metrics.verification});
 return {n:s.n,clauses:s.clauses.length,coordinates:K,learn,ledgerBytes:JSON.stringify(ledger).length,shared:sum(q),plain:sum(p),plainReplay:pv.work,sharedReplay:qv.work,direct:{status:d.status,count:d.count??null,producer:d.metrics?.work??0,verification:d.verificationWork??0},lanes:q.metrics.attempts.filter(x=>x.mode==="shared-dense").map(x=>({lane:x.lane,status:x.status,producer:x.producer,verification:x.verification,baseline:p.metrics.attempts.find(y=>y.lane===x.lane)?.producer??null}))};
}
let rows=[];for(let n of [28,36,44,52,60])for(let trial=0;trial<2;trial++){const s=source(n),d=Array(n+1).fill(0);for(const c of s.clauses)for(const l of c)d[Math.abs(l)]++;let K=Array.from({length:n},(_,i)=>i+1).sort((a,b)=>d[b]-d[a]||a-b).slice(0,3).sort((a,b)=>a-b);rows.push({trial,...experiment(s,K)})}
// Free split coordinates expose the same difficult random core to several
// observers, intentionally measuring a worst-case duplicate-work geometry.
let duplicate=[];for(let n of [24,32,40]){let s=source(n);s.n+=3;duplicate.push(experiment(s,[n+1,n+2,n+3]))}
let small=0;for(let j=0;j<32;j++){let n=3+next(5),s=source(n),f=F.open(s,[1,2],{hosts});let l=f.learn(0,"alpha",10000,40000);ok(l.status==="exact","small learn");for(let i=0;i<4;i++)ok(f.run(i,"beta","shared-dense",100000,200000).status==="exact","small lane");let r=f.snapshot();ok(r.count===oracle(s)&&F.verify(s,r),"small");small++}
// A forced negative bit is learned by CDCL's initially positive decision.
const s={kind:"cnf",n:5,clauses:[[-1,2],[-1,-2],[-1,3],[-1,-3],[4,5]]},f=F.open(s,[4,5],{hosts});
const l=f.learn(3,"alpha",10000,40000);ok(l.added>0&&f.ledger().clauses.some(c=>JSON.stringify(c)==="[-1]"),"global consequence");
const a=f.assign(0,"beta","shared-dense",10000,40000),x=f.execute(a.request);ok(x.status==="exact","lane");
let forged=copy(x);forged.request.ledger.clauses.push([1]);ok(f.accept(forged).status==="REFUSED","stale ledger");
ok(f.accept(x).status==="exact","qualified");for(let i=1;i<4;i++)ok(f.run(i,"beta","shared-dense",10000,40000).status==="exact","rest");const r=f.snapshot();ok(r.count===oracle(s)&&F.verify(s,r),"global");
let tamper=0;for(const edit of [z=>z.receipts[0].request.ledger.clauses.push([1]),z=>z.receipts[0].request.ledger.source="bad",z=>z.receipts[0].request.ledger.clauses=[],z=>z.receipts[0].count="999"]){let z=copy(r);edit(z);ok(!F.verify(s,z),"tamper");tamper++}
const initial={source:bind(s),revision:0,clauses:[]},bad=G.qualifyCandidates(s,initial,[[1]],[],{work:10000});ok(bad.status==="exact"&&bad.added===0,"invalid candidate");
const limited=G.qualifyCandidates(s,initial,[[-1]],[],{work:0});ok(limited.status==="UNKNOWN","budget");ok(f.learn(0,"other",100,100).status==="REFUSED","role");
return {study:"DGN-017",small,tamperRejected:tamper,controls:4,workCap:work,verificationCap:verification,rows,duplicate,fixture:{learn:l,ledger:f.ledger().clauses,count:r.count}};
}
console.log(JSON.stringify(campaign(require('../src/candidate_fabric.js'),require('../../adaptive-interpreter/src/dense_count.js'),require('../../adaptive-interpreter/src/ground_memory.js')),null,2));
