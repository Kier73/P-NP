"use strict";
function campaign(B,D){
 const ok=(b,m)=>{if(!b)throw Error(m)},copy=x=>JSON.parse(JSON.stringify(x));
 let seed=0x392abf71;function next(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
 function brute(s){let z=0;for(let x=0;x<2**s.n;x++)if(s.clauses.every(c=>c.some(l=>((x>>(Math.abs(l)-1))&1)===Number(l>0))))z++;return String(z)}
 function random(n,small=false){let clauses=[];for(let i=0;i<(small?next(18):Math.floor(4.26*n));i++){let c=[],w=small?next(5):3;if(small){for(let j=0;j<w;j++){let v=1+next(n);c.push(next(2)?v:-v)}}else{let v=new Set();while(v.size<w)v.add(1+next(n));c=[...v].map(v=>next(2)?v:-v)}clauses.push(c)}return {kind:"cnf",n,clauses}}
 let small=0;for(let i=0;i<96;i++){let s=random(1+next(8),true),r=B.run(s);ok(r.status==="exact"&&r.count===brute(s)&&B.verify(s,r),"small "+i);small++}
 function fixture(k){let p;do{p=Array.from({length:k},(_,i)=>i+1);for(let i=k-1;i>0;i--){let j=next(i+1);[p[i],p[j]]=[p[j],p[i]]}}while(p.some((v,i)=>i&&Math.abs(v-p[i-1])===1));
  const clauses=[];for(let i=1;i<k;i++){const a=p[i-1],b=p[i],v=[a,a+1,b,b+1];for(let x=0;x<16;x++)if(((x&1)^((x>>1)&1))===0&&(((x>>2)&1)^((x>>3)&1))===0)clauses.push(v.map((z,j)=>(x>>j)&1?-z:z))}
  let a=1n,b=1n;for(let i=1;i<k;i++){const z=a;a=b;b=z+b}
  return {s:{kind:"cnf",n:k+1,clauses},expected:String(2n*(a+b)),order:p}
 }
 const work=1200000,verification=4000000,cells=65536,rows=[];
 function met(r){return {status:r.status,reason:r.reason??null,count:r.count??null,...r.metrics}}
 for(let k of [8,16,24,32,48,64,96,128]){
  const {s,expected,order}=fixture(k),a=B.run(s,{work,verification,cells}),b=B.run(s,{work,verification,cells,plain:true}),d=D.solve(s,{work,verification}),audit={work:0};
  ok(a.status==="exact"&&a.count===expected&&B.verify(s,a,{verification,telemetry:audit}),"latent "+k);
  if(b.status==="exact")ok(b.count===expected&&B.verify(s,b,{verification}),"plain");
  if(d.status==="exact")ok(d.count===expected&&D.verify(s,d,verification),"native");
  rows.push({k,n:s.n,clauses:s.clauses.length,order,expected,quotient:met(a),plain:met(b),native:{status:d.status,count:d.count??null,producer:d.metrics?.work??0,verification:d.verificationWork??0},external:audit.work});
 }
 const ordinary=[];for(let n of [20,28,36,44]){let s=random(n),a=B.run(s,{work,verification,cells}),b=B.run(s,{work,verification,cells,plain:true}),d=D.solve(s,{work,verification});for(const r of [a,b])if(r.status==="exact"){ok(B.verify(s,r,{verification}),"random proof");if(d.status==="exact")ok(d.count===r.count,"random count")}if(d.status==="exact")ok(D.verify(s,d,verification),"random native");ordinary.push({n,quotient:met(a),plain:met(b),native:{status:d.status,count:d.count??null,producer:d.metrics?.work??0,verification:d.verificationWork??0}})}
 const {s}=fixture(8),r=B.run(s);let tamper=0;for(const edit of [q=>q.basis[0]=q.basis[1],q=>q.groups[0].forms[0]^=1,q=>q.groups[0].coeff[0]="0",q=>q.groups[0].forms.pop(),q=>q.count="999",q=>q.receipt.value="999"]){let q=copy(r);edit(q);ok(!B.verify(s,q),"tamper");tamper++}
 ok(B.run(s,{work:0}).status==="UNKNOWN","work");ok(B.run(s,{verification:0}).status==="UNKNOWN","verification");ok(B.run(s,{cells:1}).status==="UNKNOWN","width");ok(!B.verify(s,r,{verification:0}),"replay");
 return {study:"DGN-025",small,tamperRejected:tamper,controls:4,workCap:work,verificationCap:verification,rows,ordinary};
}
console.log(JSON.stringify(campaign(require('../src/parity_basis_ground.js'),require('../../adaptive-interpreter/src/dense_count.js')),null,2));
