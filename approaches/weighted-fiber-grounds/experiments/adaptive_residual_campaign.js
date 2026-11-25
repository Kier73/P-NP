"use strict";
function campaign(N,F,D){
const ok=(b,m)=>{if(!b)throw Error(m)};let seed=0x1234abcd;function next(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function random(n){let clauses=[];for(let i=0;i<Math.floor(n*4.26);i++){let q=new Set();while(q.size<3)q.add(1+next(n));clauses.push([...q].map(v=>next(2)?v:-v))}return {kind:"cnf",n,clauses}}
function inflate(s){let n=s.n,clauses=s.clauses.map(c=>c.slice());for(let i=1;i<=s.n;i++)for(let j=i+1;j<=s.n;j++){let y=++n;clauses.push([-y,i],[-y,j],[y,-i,-j])}return {kind:"cnf",n,clauses}}
const work=600000,verification=1200000;
function native(s){let r=D.solve(s,{work,verification});if(r.status==="exact")ok(D.verify(s,r,verification),"native");return {status:r.status,count:r.count??null,producer:r.metrics?.work??0,verification:r.verificationWork??0}}
function summarize(r){return {status:r.status,count:r.count??null,mode:r.mode??null,...r.metrics}}
let small=0;for(let n=1;n<=9;n++)for(let j=0;j<6;j++){let s={kind:"cnf",n,clauses:Array.from({length:next(16)},()=>Array.from({length:next(4)},()=>{let v=1+next(n);return next(2)?v:-v}))},r=N.bank().run(s,[]);let count=0;for(let x=0;x<2**n;x++)if(s.clauses.every(c=>c.some(l=>((x>>(Math.abs(l)-1))&1)===Number(l>0))))count++;ok(r.status==="exact"&&r.count===String(count)&&N.verify(s,r),"oracle");small++}
let rows=[];for(const n of [20,28,36,44,52])for(let trial=0;trial<2;trial++){
 const s=random(n),a=N.bank().run(s,[],{work,verification}),b=native(s);if(a.status==="exact")ok(N.verify(s,a,{verification}),"adaptive verify");if(a.status==="exact"&&b.status==="exact")ok(a.count===b.count,"agreement");
 rows.push({n,trial,clauses:s.clauses.length,adaptive:summarize(a),native:b});
}
let lifted=[];for(const n of [16,20,24,28,30]){const core=random(n),reference=native(core),s=inflate(core),a=N.bank().run(s,[],{work,verification}),b=native(s);if(a.status==="exact"){ok(N.verify(s,a,{verification}),"lift verify");if(reference.status==="exact")ok(a.count===reference.count,"core oracle");if(b.status==="exact")ok(a.count===b.count,"native agreement")}
 lifted.push({core:n,n:s.n,clauses:s.clauses.length,reference,adaptive:summarize(a),native:b});
}
let s=random(20),r=N.bank().run(s,[]),tamper=0;ok(r.status==="exact","tamper fixture");for(const edit of [q=>q.count=String(BigInt(q.count)+1n),q=>q.reduction.scale="3",q=>q.mode=q.mode==="dense"?"prepared":"dense",q=>q.receipt.count="999999"]){let q=JSON.parse(JSON.stringify(r));edit(q);ok(!N.verify(s,q),"tamper");tamper++}
ok(N.bank().run(s,[],{work:0}).status==="UNKNOWN","work");ok(!N.verify(s,r,{verification:0}),"verify cap");
return {study:"DGN-010",small,tamperRejected:tamper,budgetControls:2,workCap:work,verificationCap:verification,rows,lifted,randomExact:rows.filter(x=>x.adaptive.status==="exact").length,nativeRandomExact:rows.filter(x=>x.native.status==="exact").length,liftedExact:lifted.filter(x=>x.adaptive.status==="exact").length,nativeLiftedExact:lifted.filter(x=>x.native.status==="exact").length};
}
console.log(JSON.stringify(campaign(require('../src/adaptive_residual.js'),require('../src/functional_transport.js'),require('../../adaptive-interpreter/src/dense_count.js')),null,2));
