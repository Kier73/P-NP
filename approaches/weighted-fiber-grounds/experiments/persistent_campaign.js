"use strict";
function campaign(B,C){
 const ok=(b,m)=>{if(!b)throw Error(m)},clone=x=>JSON.parse(JSON.stringify(x));
 let seed=33857;function next(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n}
 let small=0;for(let j=0;j<60;j++){let n=1+next(8),clauses=[];for(let i=0,m=next(14);i<m;i++){let c=[];for(let k=0,w=next(4);k<w;k++){let v=1+next(n);c.push(next(2)?v:-v)}clauses.push(c)}let s={kind:"cnf",n,clauses},K=Array.from({length:n},(_,i)=>i+1).filter(()=>next(3)===0),expected=0;for(let x=0;x<2**n;x++)if(clauses.every(c=>c.some(l=>((x>>(Math.abs(l)-1))&1)===Number(l>0))))expected++;let r=B.bank().run(s,K);ok(r.status==="exact"&&r.count===String(expected)&&B.verify(s,r),"small "+j+" "+JSON.stringify(r.metrics));small++}
 function xor(v,b){let cs=[];for(let x=0;x<2**v.length;x++){let p=0;for(let j=0;j<v.length;j++)p^=(x>>j)&1;if(p!==b)cs.push(v.map((a,j)=>((x>>j)&1)?-a:a))}return cs}
 function fixture(k){let n=1,clauses=[];for(let i=0;i<k;i++){let x=++n,y=++n,z=++n;clauses.push(...xor([1,x,y],0),[y,z])}return {kind:"cnf",n,clauses}}
 let rows=[];for(let k of [8,24,80,150]){let s=fixture(k),bank=B.bank(),a=bank.run(s,[1]),b=bank.run(s,[1]),fresh=C.run(s,[1]),expected=String(2n*3n**BigInt(k));for(let r of [a,b])ok(r.status==="exact"&&r.count===expected&&B.verify(s,r),"repeated");ok(fresh.status==="exact"&&fresh.count===expected&&C.verify(s,fresh),"baseline");ok(a.metrics.prepared===1&&a.metrics.shared===k-1&&b.metrics.reused===1,"sharing");
 let changed=clone(s);changed.clauses.push([2]);let c=bank.run(changed,[1]);ok(c.status==="exact"&&c.count===String(3n**BigInt(k))&&B.verify(changed,c),"edit");ok(c.metrics.prepared===1&&c.metrics.reused===1,"edit reuse");
 rows.push({n:s.n,regions:k,count:expected,cold:a.metrics,warm:b.metrics,edited:c.metrics,fresh:{producer:fresh.metrics.producerWork,verification:fresh.metrics.verificationWork},templates:a.templates.length,receiptBytes:JSON.stringify(a).length});
 }
 const s=fixture(8),bank=B.bank(),r=bank.run(s,[1]);let tamper=0;for(const edit of [q=>q.groups.pop(),q=>q.templates[0].receipt.weights[0]="0",q=>q.templates[0].receipt.observation.values[0]="0",q=>q.templates[0].receipt.plan.order.pop(),q=>q.groups[0].template=99,q=>q.count="0",q=>q.scale="2"]){let z=clone(r);edit(z);ok(!B.verify(s,z),"tamper");tamper++}
 let damaged=bank.run(s,[1]);damaged.templates[0].receipt.weights[0]="0";ok(bank.run(s,[1]).count===r.count,"private bank");
 let dep={kind:"cnf",n:3,clauses:[...xor([1,3],0),...xor([2,3],0)]},d=B.bank().run(dep,[1,2]);ok(d.status==="exact"&&d.count==="2"&&d.templates[0].receipt.mode==="literal"&&B.verify(dep,d),"dependent boundary");
 ok(B.bank().run(s,[1],{work:0}).status==="UNKNOWN","work");ok(B.bank().run(s,[1],{verification:0}).status==="UNKNOWN","verification");ok(B.bank().run(s,[1],{boundaryCap:0}).status==="UNKNOWN","boundary");
 return {study:"DGN-007",small,tamperRejected:tamper,budgetControls:3,dependentBoundaryFallback:true,privateBankMutationRejected:true,rows};
}
console.log(JSON.stringify(campaign(require('../src/persistent_regions.js'),require('../src/heterogeneous_ground.js')),null,2));
