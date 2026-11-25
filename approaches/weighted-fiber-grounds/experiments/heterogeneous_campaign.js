"use strict";
function campaign(C,G){
const ok=(b,m)=>{if(!b)throw Error(m)},copy=x=>JSON.parse(JSON.stringify(x));
function brute(s){let n=0;for(let x=0;x<2**s.n;x++)if(s.clauses.every(c=>c.some(l=>((x>>(Math.abs(l)-1))&1)===Number(l>0))))n++;return String(n)}
let seed=95321;function next(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n}
let small=0;for(let i=0;i<64;i++){let n=1+next(8),clauses=[];for(let j=0,m=next(17);j<m;j++){let c=[];for(let k=0,w=next(4);k<w;k++){let v=1+next(n);c.push(next(2)?v:-v)}clauses.push(c)}let K=Array.from({length:n},(_,i)=>i+1).filter(()=>next(3)===0),s={kind:"cnf",n,clauses},r=C.run(s,K);ok(r.status==="exact"&&r.count===brute(s)&&C.verify(s,r),"small "+i);small++}
function xor(v,b){let clauses=[];for(let x=0;x<2**v.length;x++){let p=0;for(let j=0;j<v.length;j++)p^=(x>>j)&1;if(p!==b)clauses.push(v.map((a,j)=>((x>>j)&1)?-a:a))}return clauses}
function fibCount(n){let a=1n,b=2n;for(let i=0;i<n;i++)[a,b]=[b,a+b];return a}
function fixture(k){
 let clauses=[],n=1;
 let a=Array.from({length:2*k},()=>++n);for(let i=1;i<a.length;i++)clauses.push(...xor([a[i-1],a[i]],0));clauses.push([1,a[0]]);
 let b=Array.from({length:2*k},()=>++n);for(let i=1;i<b.length;i++)clauses.push([b[i-1],b[i]]);clauses.push([1,b[0]]);
 let z=++n;let first;for(let i=0;i<k;i++){let x=++n,y=++n;if(!i)first=[x,y];clauses.push(...xor([z,x,y],0))}clauses.push(first,[1,z]);
 // Free variables are a separate exact component.
 n+=2;
 let zero=1n*fibCount(2*k-1)*(2n**BigInt(k))*4n;
 let one=2n*fibCount(2*k)*(2n**BigInt(k)+2n**BigInt(k-1))*4n;
 return {s:{kind:"cnf",n,clauses},count:String(zero+one),zero:String(zero),one:String(one)};
}
let cases=[];for(let k of [12,20,40]){let {s,count,zero,one}=fixture(k),r=C.run(s,[1]);ok(r.status==="exact"&&r.count===count&&C.verify(s,r),"hetero "+k+" "+JSON.stringify(r.metrics));
 for(let x=0;x<2;x++){let product=r.groups.reduce((a,g)=>a*BigInt(g.rows[g.interface.length?x:0].count),1n);ok(String(product)===(x?one:zero),"fiber")}
 let old=G.prepare(s,[1]);ok(old.status==="UNKNOWN","old bounded enumeration");
 let methods={};for(const g of r.groups)for(const row of g.rows){let m=row.mode+":"+(row.receipt?.method??"finite");methods[m]=(methods[m]||0)+1}
 cases.push({n:s.n,clauses:s.clauses.length,count,groups:r.groups.length,rows:r.metrics.rows,methods,producer:r.metrics.producerWork,verification:r.metrics.verificationWork,old:old.status});
}
let {s}=fixture(12),r=C.run(s,[1]),tamper=0;
for(const edit of [q=>q.groups.pop(),q=>q.groups[0].rows[0].count="0",q=>q.groups[0].rows[0].receipt.value="0",q=>q.groups[1].ids.push(q.groups[0].ids[0]),q=>q.scale="2",q=>q.residual.value="0",q=>q.count="0",q=>q.source="bad"]){let q=copy(r);edit(q);ok(!C.verify(s,q),"tamper");tamper++}
let z=1,clauses=[];for(let i=0;i<140;i++)clauses.push(...xor([z,2*i+2,2*i+3],0));let big={kind:"cnf",n:281,clauses},q=C.run(big,[]);ok(q.status==="exact"&&q.count===String(2n**141n)&&C.verify(big,q),"large scale");ok(q.scale===q.count,"scale");
ok(C.run(s,[1],{work:0}).status==="UNKNOWN","work");ok(C.run(s,[1],{verification:0}).status==="UNKNOWN","verification");ok(C.run(s,[1],{boundaryCap:0}).status==="UNKNOWN","boundary");ok(!C.verify(s,r,{verification:0}),"checker");
return {study:"DGN-005",small,tamperRejected:tamper,budgetControls:4,cases,largeScale:{n:big.n,count:q.count,scale:q.scale,method:q.groups[0].rows[0].receipt.method}};
}
console.log(JSON.stringify(campaign(require('../src/heterogeneous_ground.js'),require('../src/weighted_fiber.js')),null,2));
