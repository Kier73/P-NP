"use strict";
function campaign(N,G){
const ok=(b,m)=>{if(!b)throw Error(m)},clone=x=>JSON.parse(JSON.stringify(x));
function brute(s){let c=0;for(let x=0;x<2**s.n;x++)if(s.clauses.every(q=>q.some(l=>((x>>(Math.abs(l)-1))&1)===Number(l>0))))c++;return String(c)}
let seed=314159,random=0;function next(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n}
for(let j=0;j<50;j++){let n=1+next(8),clauses=[];for(let k=0,m=next(15);k<m;k++){let c=[];for(let l=0,w=next(4);l<w;l++){let v=1+next(n);c.push(next(2)?v:-v)}clauses.push(c)}
 let s={kind:"cnf",n,clauses},r=N.run(s);ok(r.status==="exact"&&r.count===brute(s)&&N.verify(s,r),"random "+j);random++}
const star={kind:"cnf",n:81,clauses:Array.from({length:80},(_,i)=>[1,i+2])};
const chain={kind:"cnf",n:96,clauses:Array.from({length:95},(_,i)=>[i+1,i+2])};let a=1n,b=2n;for(let i=1;i<=96;i++)[a,b]=[b,a+b];const chainCount=String(a);
const disjoint={kind:"cnf",n:96,clauses:Array.from({length:48},(_,i)=>[2*i+1,2*i+2])};
const cases=[[star,String(1n+2n**80n),"star"],[chain,chainCount,"chain"],[disjoint,String(3n**48n),"disjoint"]],rows=[];
for(const [s,count,label] of cases){const r=N.run(s),empty=N.run(s,{fixed:[]}),full=N.run(s,{fixed:Array.from({length:s.n},(_,i)=>i+1)});ok(r.status==="exact"&&N.verify(s,r)&&r.count===count,"auto "+label);for(const x of [empty,full])if(x.status==="exact")ok(x.count===count&&N.verify(s,x),"fixed "+label);
 let summarize=x=>({status:x.status,count:x.count??null,interface:x.ground?.interface.length??null,work:x.metrics?.work??null,verification:x.metrics?.verificationWork??null,selection:x.metrics?.selectionWork??null});
 rows.push({label,n:s.n,auto:summarize(r),empty:summarize(empty),full:summarize(full)});
}
let large=N.run(chain,{fixed:Array.from({length:chain.n},(_,i)=>i+1)});ok(G.admit(chain,large.ground).total().status==="UNKNOWN"&&large.status==="exact","beyond enumeration");
let r=N.run(star,{fixed:[1]}),tamper=0;ok(N.verify(star,r),"fixed hub");for(const edit of [x=>x.count="0",x=>x.ground.groups[0].rows[0].count="2",x=>x.residual.value="0",x=>x.residual.proof.order.pop(),x=>x.source="bad"]){let q=clone(r);edit(q);ok(!N.verify(star,q),"tamper");tamper++}
ok(N.run(star,{work:0}).status==="UNKNOWN","zero work");ok(N.run(star,{verification:0}).status==="UNKNOWN","zero verification");ok(!N.verify(star,r,{verification:0}),"replay refusal");
return {study:"DGN-003",randomSources:random,tamperRejected:tamper,budgetControls:3,cases:rows,largeInterfaceBeyondEnumeration:large.ground.interface.length};
}
console.log(JSON.stringify(campaign(require('../src/interface_navigation.js'),require('../src/weighted_fiber.js')),null,2));
