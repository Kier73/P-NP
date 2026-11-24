"use strict";
function campaign(G){
const ok=(b,m)=>{if(!b)throw Error(m)};
const clone=x=>JSON.parse(JSON.stringify(x));
function oracle(s,K,values){let count=0;for(let x=0;x<2**s.n;x++){if(K.some((v,i)=>((x>>(v-1))&1)!==values[i]))continue;if(s.clauses.every(c=>c.some(l=>((x>>(Math.abs(l)-1))&1)===Number(l>0))))count++}return String(count)}
let sources=0,fibers=0,tamper=0,seed=123456789;
function next(n){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return (seed>>>8)%n}
for(let z=0;z<80;z++){let n=1+next(7),K=Array.from({length:n},(_,i)=>i+1).filter(()=>next(3)===0),clauses=[];
 for(let j=0,m=next(15);j<m;j++){let c=[];for(let k=0,w=next(4);k<w;k++){let v=1+next(n);c.push(next(2)?v:-v)}clauses.push(c)}
 let s={kind:"cnf",n,clauses},r=G.prepare(s,K);ok(r.status==="exact"&&G.verify(s,r),"source");let h=G.admit(s,r),sum=0n;
 for(let x=0;x<2**K.length;x++){let a=K.map((_,i)=>(x>>i)&1),q=h.observe(a);ok(q.status==="exact"&&q.count===oracle(s,K,a),"fiber");if(q.count!=="0"){ok(q.witness.length===n&&K.every((v,i)=>q.witness[v-1]===a[i])&&clauses.every(c=>c.some(l=>q.witness[Math.abs(l)-1]===Number(l>0))),"witness")}else ok(q.witness===null,"zero witness");sum+=BigInt(q.count);fibers++}
 ok(h.total().count===String(sum),"total");sources++;
}
let s={kind:"cnf",n:81,clauses:Array.from({length:80},(_,i)=>[1,i+2])},r=G.prepare(s,[1]),h=G.admit(s,r);
ok(h.observe([0]).count==="1"&&h.observe([1]).count===String(2n**80n),"shared interface");
ok(h.total().count===String(1n+2n**80n),"large exact count");
for(const edit of [p=>p.groups.pop(),p=>p.groups[0].rows[0].count="2",p=>p.groups[0].rows[1].witness=1,p=>p.groups[0].ids.push(1),p=>p.groups[0].interface=[],p=>p.source="bad"]){let q=clone(r);edit(q);ok(!G.verify(s,q),"tamper");tamper++}
ok(G.prepare(s,[1],{work:0}).status==="UNKNOWN","producer budget");ok(!G.verify(s,r,0),"verifier budget");ok(h.observe([1],{work:0}).status==="UNKNOWN","query budget");ok(G.prepare(s,[],{width:4}).status==="UNKNOWN","width refusal");
let isolated={kind:"cnf",n:100,clauses:[]},a=G.admit(isolated,G.prepare(isolated,[]));ok(a.total().count===String(2n**100n),"free variables");
let empty={kind:"cnf",n:2,clauses:[[]]},b=G.admit(empty,G.prepare(empty,[1]));ok(b.total().count==="0","empty clause");
return {study:"DGN-002",randomSources:sources,checkedFibers:fibers,tamperRejected:tamper,large:{variables:s.n,groups:r.groups.length,rows:r.metrics.rows,zeroFiber:h.observe([0]).count,oneFiber:h.observe([1]).count,total:h.total().count,metrics:r.metrics},freeVariableCount:a.total().count,budgetControls:4};
}
console.log(JSON.stringify(campaign(require('../src/weighted_fiber.js')),null,2));
