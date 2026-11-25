"use strict";
function campaign(S,C,P,M){
const ok=(b,m)=>{if(!b)throw Error(m)};
let seed=622013;function next(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n}
function permute(s){let p=Array.from({length:s.n},(_,i)=>i+1);for(let i=p.length-1;i>0;i--){let j=next(i+1);[p[i],p[j]]=[p[j],p[i]]}return {source:{...s,clauses:s.clauses.map(c=>c.map(l=>Math.sign(l)*p[Math.abs(l)-1]))},hub:p[0]}}
function xor(v,b){let cs=[];for(let x=0;x<2**v.length;x++){let p=0;for(let j=0;j<v.length;j++)p^=(x>>j)&1;if(p!==b)cs.push(v.map((a,j)=>((x>>j)&1)?-a:a))}return cs}
function fib(n){let a=1n,b=2n;for(let i=0;i<n;i++)[a,b]=[b,a+b];return a}
function fixture(k){
 let clauses=[],n=1;
 let a=Array.from({length:2*k},()=>++n);for(let i=1;i<a.length;i++)clauses.push(...xor([a[i-1],a[i]],0));clauses.push([1,a[0]]);
 let b=Array.from({length:2*k},()=>++n);for(let i=1;i<b.length;i++)clauses.push([b[i-1],b[i]]);clauses.push([1,b[0]]);
 let z=++n,first;for(let i=0;i<k;i++){let x=++n,y=++n;if(!i)first=[x,y];clauses.push(...xor([z,x,y],0))}clauses.push(first,[1,z]);n+=2;
 const count=String(4n*fib(2*k-1)*2n**BigInt(k)+8n*fib(2*k)*(2n**BigInt(k)+2n**BigInt(k-1)));
 return {s:{kind:"cnf",n,clauses},count};
}
function baseline(s,backend,count){let r=backend.run(s,"count",{work:5000000,verification:10000000,width:16,cells:65536});if(r.status==="exact")ok(r.value===count&&backend.verify(s,"count",r),"baseline");
 return {status:r.status,count:r.value??null,method:r.method??null,producer:r.attempts.reduce((n,a)=>n+a.work,0),verification:r.attempts.reduce((n,a)=>n+(a.verificationWork??0),0)}}
let rows=[];for(const k of [9,16,28,50]){let {s,count}=fixture(k),{source,hub}=permute(s),r=S.run(source),p=S.plan(source);ok(r.status==="exact"&&r.count===count&&S.verify(source,r),"auto");ok(p.best.K[0]===hub&&r.interface[0]===hub,"articulation");
 const d=baseline(source,P,count),m=baseline(source,M,count),fixed=C.run(source,[hub]);ok(fixed.status==="exact"&&fixed.count===count&&C.verify(source,fixed),"fixed");
 rows.push({n:source.n,count,selected:r.interface,hub,candidates:p.candidateCount,largestBefore:p.largest,largestAfter:p.best.largest,selection:p.work,auto:{producer:r.selectionMetrics.producer,verification:r.selectionMetrics.verification},fixed:{producer:fixed.metrics.producerWork,verification:fixed.metrics.verificationWork},wholePortfolio:d,wholeMixed:m});
}
let random=0;for(let j=0;j<48;j++){let n=1+next(8),clauses=[];for(let i=0,m=next(13);i<m;i++){let c=[];for(let k=0,w=next(4);k<w;k++){let v=1+next(n);c.push(next(2)?v:-v)}clauses.push(c)}let s={kind:"cnf",n,clauses},expected=0;for(let x=0;x<2**n;x++)if(clauses.every(c=>c.some(l=>((x>>(Math.abs(l)-1))&1)===Number(l>0))))expected++;let r=S.run(s);ok(r.status==="exact"&&r.count===String(expected)&&S.verify(s,r),"random");random++}
let {s}=fixture(9);ok(S.run(s,{work:0}).status==="UNKNOWN","work");ok(S.run(s,{verification:0}).status==="UNKNOWN","verification");ok(S.plan(s,{work:0}).status==="UNKNOWN","selection");
return {study:"DGN-006",small:random,controls:3,rows};
}
console.log(JSON.stringify(campaign(require('../src/articulation_navigation.js'),require('../src/heterogeneous_ground.js'),require('../../adaptive-interpreter/src/portfolio.js'),require('../../adaptive-interpreter/src/mixed.js')),null,2));
