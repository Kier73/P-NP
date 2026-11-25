"use strict";
function campaign(F,P,M,D,B){
const ok=(b,m)=>{if(!b)throw Error(m)},clone=x=>JSON.parse(JSON.stringify(x));
let seed=1399321;function next(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n}
function oracle(s){let c=0;for(let x=0;x<2**s.n;x++)if(s.clauses.every(q=>q.some(l=>((x>>(Math.abs(l)-1))&1)===Number(l>0))))c++;return String(c)}
let small=0;for(let j=0;j<96;j++){let n=1+next(9),clauses=[];for(let i=0,m=next(16);i<m;i++){let c=[];for(let k=0,w=next(4);k<w;k++){let v=1+next(n);c.push(next(2)?v:-v)}clauses.push(c)}let s={kind:"cnf",n,clauses},K=Array.from({length:n},(_,i)=>i+1).filter(()=>next(3)===0),r=F.bank().run(s,K);ok(r.status==="exact"&&r.count===oracle(s)&&F.verify(s,r),"small "+j);small++}
function fib(n){let a=1n,b=2n;for(let i=0;i<n;i++)[a,b]=[b,a+b];return a}
function fixture(k,kind){let n=k,clauses=Array.from({length:k-1},(_,i)=>[i+1,i+2]);for(let i=1;i<=k;i++)for(let j=i+1;j<=k;j++){let y=++n;if(kind==="and")clauses.push([-y,i],[-y,j],[y,-i,-j]);else clauses.push([y,-i],[y,-j],[-y,i,j])}return {kind:"cnf",n,clauses}}
function baseline(s,mode,work,verification,expected){
 let r,check,producer,v;
 if(mode==="dense"){r=D.solve(s,{work,verification});producer=r.metrics?.work??0;v=r.verificationWork??0;check=()=>D.verify(s,r,verification)}
 else if(mode==="prepared"){r=B.bank().run(s,[],{work,verification});producer=r.metrics.producer;v=r.metrics.verification;check=()=>B.verify(s,r,{verification})}
 else{let Q=mode==="portfolio"?P:M;r=Q.run(s,"count",{work,verification,width:16,cells:65536});producer=r.attempts.reduce((a,b)=>a+b.work,0);v=r.attempts.reduce((a,b)=>a+(b.verificationWork??0),0);check=()=>Q.verify(s,"count",r,verification)}
 let count=r.status==="exact"?(r.count??r.value):null;if(count!==null){ok(check(),"baseline verify "+mode);if(expected!==null)ok(count===expected,"baseline count "+mode)}
 return {status:r.status,count,producer,verification:v,reason:r.reason??null};
}
const work=600000,verification=1200000,rows=[];
for(let k of [12,18,24,30]){
 const s=fixture(k,"and"),t=fixture(k,"or"),bank=F.bank(),r=bank.run(s,[],{work,verification}),q=bank.run(t,[],{work,verification}),expected=String(fib(k));ok(r.status==="exact"&&r.count===expected&&F.verify(s,r,{verification}),"AND "+k);ok(q.status==="exact"&&q.count===expected&&F.verify(t,q,{verification}),"OR "+k);ok(q.metrics.reused===1,"reuse");ok(r.metrics.eliminated===k*(k-1)/2&&r.metrics.residualN===k,"reduction");
 let native={};for(const mode of ["portfolio","mixed","dense","prepared"])native[mode]=baseline(s,mode,work,verification,expected);
 rows.push({core:k,n:s.n,clauses:s.clauses.length,cliqueLowerBound:k-1,count:expected,cold:r.metrics,changedGateFamily:q.metrics,native});
}
let random=[];for(let n of [20,28,36])for(let trial=0;trial<2;trial++){let clauses=[];for(let j=0;j<Math.floor(n*4.26);j++){let v=new Set();while(v.size<3)v.add(1+next(n));clauses.push([...v].map(x=>next(2)?x:-x))}let s={kind:"cnf",n,clauses},r=F.bank().run(s,[],{work,verification}),ref=r.status==="exact"?r.count:null;if(ref!==null)ok(F.verify(s,r,{verification}),"random verify");
 let native={};for(const mode of ["portfolio","mixed","dense"])native[mode]=baseline(s,mode,work,verification,ref);
 const exact=[ref,...Object.values(native).map(x=>x.count)].filter(x=>x!==null);ok(new Set(exact).size<=1,"cross agreement");random.push({n,trial,clauses:clauses.length,ours:{status:r.status,count:ref,...r.metrics},native});
}
const s=fixture(12,"and"),r=F.bank().run(s,[]);let tamper=0;for(const edit of [q=>q.reduction.steps[0].ids.pop(),q=>q.reduction.steps[0].multiplicity=2,q=>q.reduction.steps[0].neighbors.pop(),q=>q.reduction.steps[0].v=1,q=>q.reduction.scale="2",q=>q.reduction.residual.source.clauses.pop(),q=>q.count="0"]){let q=clone(r);edit(q);ok(!F.verify(s,q),"tamper");tamper++}
let free={kind:"cnf",n:120,clauses:[]},z=F.bank().run(free,[]);ok(z.status==="exact"&&z.count===String(2n**120n)&&F.verify(free,z),"free scale");let dependent={kind:"cnf",n:2,clauses:[[1,2]]},d=F.prepare(dependent,[1]);ok(d.steps.length===0,"nonconstant fiber");
ok(F.bank().run(s,[],{work:0}).status==="UNKNOWN","work");ok(F.bank().run(s,[],{verification:0}).status==="UNKNOWN","verify");ok(!F.verify(s,r,{verification:0}),"replay");
return {study:"DGN-009",small,tamperRejected:tamper,budgetControls:3,workCap:work,verificationCap:verification,rows,random,freeScale:z.count};
}
console.log(JSON.stringify(campaign(require('../src/functional_transport.js'),require('../../adaptive-interpreter/src/portfolio.js'),require('../../adaptive-interpreter/src/mixed.js'),require('../../adaptive-interpreter/src/dense_count.js'),require('../src/persistent_regions.js')),null,2));
