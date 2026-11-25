"use strict";
function campaign(P,F,D){
const ok=(b,m)=>{if(!b)throw Error(m)},copy=x=>JSON.parse(JSON.stringify(x));
let seed=0x5a1c034d;function next(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function random(n){let clauses=[];for(let i=0;i<Math.floor(n*4.26);i++){let v=new Set();while(v.size<3)v.add(1+next(n));clauses.push([...v].map(x=>next(2)?x:-x))}return {kind:"cnf",n,clauses}}
function brute(s){let count=0;for(let x=0;x<2**s.n;x++)if(s.clauses.every(c=>c.some(l=>((x>>(Math.abs(l)-1))&1)===Number(l>0))))count++;return String(count)}
let small=0;for(let j=0;j<48;j++){let n=1+next(8),s={kind:"cnf",n,clauses:Array.from({length:next(16)},()=>Array.from({length:next(5)},()=>{let v=1+next(n);return next(2)?v:-v}))},r=P.run(s);ok(r.status==="exact"&&r.count===brute(s)&&P.verify(s,r),"small");small++}
const work=1200000,verification=4000000;
function metrics(r){return {status:r.status,count:r.count??null,covered:r.covered??null,producer:r.metrics.producer,verification:r.metrics.verification,planning:r.metrics.planning??0,distinct:r.metrics.distinct??null,lanes:r.metrics.lanes??null,executed:r.metrics.executed??null,coordinates:r.frontier?.frontier?.coordinates??null,bytes:JSON.stringify(r).length}}
function experiment(s,expected){
 const chosen=P.run(s,{work,verification}),direct=D.solve(s,{work,verification}),empty=P.run(s,{work,verification,fixed:[]}),deg=Array(s.n+1).fill(0);
 for(const c of s.clauses)for(const l of c)deg[Math.abs(l)]++;
 const K=Array.from({length:s.n},(_,i)=>i+1).sort((a,b)=>deg[b]-deg[a]||a-b).slice(0,3).sort((a,b)=>a-b);
 const fixed=P.run(s,{work,verification,fixed:K});
 const rows=[chosen,empty,fixed];if(direct.status==="exact"){ok(D.verify(s,direct,verification),"native");if(expected!==null)ok(direct.count===expected,"oracle");expected=direct.count}
 for(const r of rows){if(r.version){ok(P.verify(s,r),"verify");if(expected!==null){if(r.status==="exact")ok(r.count===expected,"count");else ok(BigInt(r.lowerBound)<=BigInt(expected),"lower")}}}
 let ext={work:0};if(chosen.version)ok(P.verify(s,chosen,{telemetry:ext}),"external");
 return {n:s.n,clauses:s.clauses.length,expected,chosen:metrics(chosen),empty:metrics(empty),fixed:metrics(fixed),direct:{status:direct.status,count:direct.count??null,producer:direct.metrics?.work??0,verification:direct.verificationWork??0},candidates:chosen.plan?.candidates??[],external:ext.work};
}
let guarded=[];for(const n of [20,28,36,44,52]){
 const core=random(n),r=D.solve(core,{work,verification});ok(r.status==="exact","core");
 const K=[n+1,n+2,n+3],clauses=core.clauses.slice(3);for(let i=0;i<3;i++)clauses.push([...core.clauses[i],K[i]],[...core.clauses[i],-K[i]]);
 const a=experiment({kind:"cnf",n:n+3,clauses},String(BigInt(r.count)*8n));ok(a.chosen.status==="exact"&&a.chosen.distinct===1&&a.chosen.lanes===8&&a.chosen.executed===1,"guarded selection");guarded.push(a)
}
let ordinary=[];for(const n of [28,36,44,52,60,68])ordinary.push(experiment(random(n),null));
const s={kind:"cnf",n:4,clauses:[[1,3],[-1,3],[2,4],[-2,4]]},r=P.run(s,{fixed:[1,2]});ok(r.count==="4"&&r.groups.length===1,"fixture");
let tamper=0;for(const edit of [q=>q.groups[0].lanes.pop(),q=>q.groups[0].lanes.push(0),q=>q.groups[0].representative=1,q=>q.count="9",q=>q.frontier.receipts[0].proof.count="9",q=>q.covered=3]){let q=copy(r);edit(q);ok(!P.verify(s,q),"tamper");tamper++}
ok(P.run(s,{planning:0}).reason==="planning-budget","planning");ok(!P.verify(s,r,{verification:0}),"verification");ok(P.run(s,{work:0}).status==="UNKNOWN","work");
return {study:"DGN-019",small,tamperRejected:tamper,budgetControls:3,workCap:work,verificationCap:verification,guarded,ordinary};
}
console.log(JSON.stringify(campaign(require('../src/intention_partition.js'),require('../src/candidate_fabric.js'),require('../../adaptive-interpreter/src/dense_count.js')),null,2));
