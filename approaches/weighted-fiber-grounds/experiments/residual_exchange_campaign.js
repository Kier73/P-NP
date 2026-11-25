"use strict";
function campaign(F,D){
const ok=(b,m)=>{if(!b)throw Error(m)},copy=x=>JSON.parse(JSON.stringify(x));
let seed=0xda193b21;function next(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
const hosts=[{id:"alpha",modes:["dense","residual-dense"]},{id:"beta",modes:["dense","residual-dense"]}];
function random(n){let clauses=[];for(let i=0;i<Math.floor(n*4.26);i++){let v=new Set();while(v.size<3)v.add(1+next(n));clauses.push([...v].map(x=>next(2)?x:-x))}return {kind:"cnf",n,clauses}}
function brute(s){let c=0;for(let x=0;x<2**s.n;x++)if(s.clauses.every(q=>q.some(l=>((x>>(Math.abs(l)-1))&1)===Number(l>0))))c++;return String(c)}
function experiment(s,K,work,verification,expected=null){
 const p=F.open(s,K,{work,verification,hosts}),q=F.open(s,K,{work,verification,hosts}),L=2**K.length,quota=Math.floor(work/L),v=Math.floor(verification/(2*L));
 for(let i=0;i<L;i++){p.run(i,i%2?"beta":"alpha","dense",quota,v);q.run(i,i%2?"beta":"alpha","residual-dense",quota,v)}
 const a=p.snapshot(),b=q.snapshot(),av={work:0},bv={work:0};
 ok(F.verify(s,a,{telemetry:av})&&F.verify(s,b,{telemetry:bv}),"replay");
 for(const x of a.receipts){let y=b.receipts.find(z=>z.request.lane===x.request.lane);if(y)ok(x.count===y.count,"lane agreement")}
 const native=D.solve(s,{work,verification});
 if(native.status==="exact"){ok(D.verify(s,native,verification),"native");if(expected!==null)ok(native.count===expected,"native oracle");for(const x of [a,b])if(x.status==="exact")ok(x.count===native.count,"global");else ok(BigInt(x.lowerBound)<=BigInt(native.count),"lower")}
 if(expected!==null&&b.status==="exact")ok(b.count===expected,"expected count");
 const metrics=x=>({status:x.status,count:x.count,lowerBound:x.lowerBound,covered:x.receipts.length,producer:x.metrics.producer,verification:x.metrics.verification,bytes:JSON.stringify(x).length});
 return {n:s.n,clauses:s.clauses.length,coordinates:K,work,verification,expected,plain:metrics(a),residual:metrics(b),reused:b.metrics.attempts.filter(x=>x.status==="exact"&&x.reused).length,plainReplay:av.work,residualReplay:bv.work,direct:{status:native.status,count:native.count??null,producer:native.metrics?.work??0,verification:native.verificationWork??0}};
}
let small=0;for(let i=0;i<40;i++){let n=1+next(8),s={kind:"cnf",n,clauses:Array.from({length:next(15)},()=>Array.from({length:next(4)},()=>{let v=1+next(n);return next(2)?v:-v}))},K=Array.from({length:Math.min(n,3)},(_,i)=>i+1),r=experiment(s,K,1200000,4000000,brute(s));ok(r.residual.status==="exact","small exact");small++}
let duplicate=[];for(let n of [20,28,36,44]){
 const s=random(n),ref=D.solve(s,{work:4000000,verification:12000000});ok(ref.status==="exact"&&D.verify(s,ref,12000000),"core");
 const K=[n+1,n+2,n+3],clauses=s.clauses.slice(3);for(let i=0;i<3;i++)clauses.push([...s.clauses[i],K[i]],[...s.clauses[i],-K[i]]);
 const full={kind:"cnf",n:n+3,clauses},expected=String(BigInt(ref.count)*8n);
 const low=experiment(full,K,1200000,4000000,expected),high=experiment(full,K,4000000,12000000,expected);
 if(high.residual.status==="exact")ok(high.reused===7,"share");duplicate.push({low,high});
}
ok(duplicate.filter(x=>x.high.residual.status==="exact").length>=3,"coverage");
let rows=[];for(let n of [28,36,44,52,60]){let s=random(n),d=Array(n+1).fill(0);for(const c of s.clauses)for(const l of c)d[Math.abs(l)]++;let K=Array.from({length:n},(_,i)=>i+1).sort((a,b)=>d[b]-d[a]||a-b).slice(0,3).sort((a,b)=>a-b);rows.push(experiment(s,K,1200000,4000000))}
const s={kind:"cnf",n:4,clauses:[[1,3],[-1,3],[2,4],[-2,4]]},q=F.open(s,[1,2],{hosts});for(let i=0;i<4;i++)ok(q.run(i,i%2?"beta":"alpha","residual-dense",10000,20000).status==="exact","fixture");
let r=q.snapshot();ok(r.count==="4"&&r.metrics.attempts.filter(x=>x.reused).length===3,"fixture count");
let tamper=0;for(const edit of [a=>a.receipts[1].proof.count="99",a=>a.receipts[1].proof.source="bad",a=>a.receipts[1].count="0",a=>a.receipts[1].request.lane=0]){let a=copy(r);edit(a);ok(!F.verify(s,a),"tamper");tamper++}
return {study:"DGN-018",small,tamperRejected:tamper,duplicate,rows};
}
console.log(JSON.stringify(campaign(require('../src/candidate_fabric.js'),require('../../adaptive-interpreter/src/dense_count.js')),null,2));
