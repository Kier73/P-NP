"use strict";
function campaign(P,N){
const ok=(b,m)=>{if(!b)throw Error(m)};
const rows=[];let seed=79231;
function next(n){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return (seed>>>8)%n}
function permute(s){let p=Array.from({length:s.n},(_,i)=>i+1);for(let i=p.length-1;i>0;i--){let j=next(i+1);[p[i],p[j]]=[p[j],p[i]]}return {kind:"cnf",n:s.n,clauses:s.clauses.map(c=>c.map(l=>Math.sign(l)*p[Math.abs(l)-1]))}}
function chainCount(n){let a=1n,b=2n;for(let i=0;i<n;i++)[a,b]=[b,a+b];return String(a)}
for(const n of [40,72,120,180])for(const family of ["star","chain","pairs","ring"]){
 let clauses,count;if(family==="star"){clauses=Array.from({length:n-1},(_,i)=>[1,i+2]);count=String(1n+2n**BigInt(n-1))}
 if(family==="chain"){clauses=Array.from({length:n-1},(_,i)=>[i+1,i+2]);count=chainCount(n)}
 if(family==="pairs"){clauses=Array.from({length:n/2},(_,i)=>[2*i+1,2*i+2]);count=String(3n**BigInt(n/2))}
 if(family==="ring"){clauses=Array.from({length:n},(_,i)=>[i+1,(i+1)%n+1]);count=String(BigInt(chainCount(n-1))+BigInt(chainCount(n-3)))}
 let s=permute({kind:"cnf",n,clauses}),a=P.run(s),b=N.run(s),c=N.run(s,{fixed:Array.from({length:n},(_,i)=>i+1)});
 for(const r of [a,b,c])ok(r.status==="exact"&&r.count===count&&N.verify(s,r),family+" "+n);
 rows.push({family,n,selected:a.ground.interface.length,policyWork:a.policyMetrics.work,policyVerify:a.policyMetrics.verificationWork,policySelection:a.policyMetrics.selectionWork,portfolioWork:b.metrics.work,portfolioVerify:b.metrics.verificationWork,fullWork:c.metrics.work,fullVerify:c.metrics.verificationWork});
}
let dense={kind:"cnf",n:24,clauses:[]};for(let i=1;i<=24;i++)for(let j=i+1;j<=24;j++)dense.clauses.push([i,j]);ok(P.run(dense,{residualWidth:5}).status==="UNKNOWN","dense refused");
ok(P.run(dense,{work:0}).status==="UNKNOWN","zero budget");ok(P.run(dense,{verification:0}).status==="UNKNOWN","zero verify");
return {study:"DGN-004",cases:rows,policyWinsVsPortfolio:rows.filter(x=>x.policyWork+x.policyVerify<x.portfolioWork+x.portfolioVerify).length,policyWinsVsFull:rows.filter(x=>x.policyWork+x.policyVerify<x.fullWork+x.fullVerify).length,controls:3};
}
console.log(JSON.stringify(campaign(require('../src/interface_policy.js'),require('../src/interface_navigation.js')),null,2));
