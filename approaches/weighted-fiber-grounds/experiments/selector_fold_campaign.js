"use strict";
function campaign(B,P,D){
 const ok=(b,m)=>{if(!b)throw Error(m)},copy=x=>JSON.parse(JSON.stringify(x));
 let seed=0x786cba21;function next(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
 function random(n){let clauses=[];for(let i=0;i<Math.floor(n*4.26);i++){let v=new Set();while(v.size<3)v.add(1+next(n));clauses.push([...v].map(x=>next(2)?x:-x))}return {kind:"cnf",n,clauses}}
 function brute(s){let count=0;for(let x=0;x<2**s.n;x++)if(s.clauses.every(c=>c.some(l=>((x>>(Math.abs(l)-1))&1)===Number(l>0))))count++;return String(count)}
 let small=0;for(let j=0;j<64;j++){let n=1+next(9),s={kind:"cnf",n,clauses:Array.from({length:next(18)},()=>Array.from({length:next(5)},()=>{let v=1+next(n);return next(2)?v:-v}))},r=B.run(s);ok(r.status==="exact"&&r.count===brute(s)&&B.verify(s,r),"small "+j);small++}
 const work=1200000,verification=4000000;
 function test(s,expected=null){
  const r=B.run(s,{work,verification}),p=P.run(s,{work,verification}),d=D.solve(s,{work,verification}),a={work:0};
  if(d.status==="exact"){ok(D.verify(s,d,verification),"native");if(expected!==null)ok(expected===d.count,"direct");expected=d.count}
  if(r.status==="exact"){ok(B.verify(s,r,{telemetry:a}),"fold");if(expected!==null)ok(r.count===expected,"fold count")}
  if(p.version){ok(P.verify(s,p),"plan");if(p.status==="exact"&&expected!==null)ok(p.count===expected,"plan count")}
  const m=x=>({status:x.status,count:x.count??null,...x.metrics,bytes:JSON.stringify(x).length});
  return {n:s.n,clauses:s.clauses.length,expected,fold:m(r),quotient:m(p),direct:{status:d.status,count:d.count??null,producer:d.metrics?.work??0,verification:d.verificationWork??0},external:a.work}
 }
 let guarded=[];for(let n of [20,28,36,44,52]){
  const c=random(n),d=D.solve(c,{work,verification});ok(d.status==="exact"&&D.verify(c,d,verification),"core");let K=[n+1,n+2,n+3],clauses=c.clauses.slice(3);for(let i=0;i<3;i++)clauses.push([...c.clauses[i],K[i]],[...c.clauses[i],-K[i]]);
  let x=test({kind:"cnf",n:n+3,clauses},String(BigInt(d.count)*8n));ok(x.fold.status==="exact"&&x.fold.eliminated===3,"guarded");guarded.push(x)
 }
 // A nested selector pair is invisible to the three-coordinate plan until
 // the outer pair is collapsed. Eight selectors encode 256 equal lanes.
 let nested=[];for(let n of [20,36,44]){const c=random(n),d=D.solve(c,{work,verification});ok(d.status==="exact","nested core");let clauses=c.clauses.slice(1),outer=[c.clauses[0]];
  for(let i=1;i<=5;i++)outer=outer.flatMap(q=>[[...q,n+i],[...q,-(n+i)]]);
  const s={kind:"cnf",n:n+8,clauses:[...clauses,...outer]},x=test(s,String(BigInt(d.count)*256n));ok(x.fold.status==="exact"&&x.fold.eliminated===8,"nested");nested.push(x)
 }
 let ordinary=[];for(let n of [28,36,44,52,60,68])ordinary.push(test(random(n)));
 let s={kind:"cnf",n:3,clauses:[[1,3],[-1,3],[2,3],[-2,3]]},r=B.run(s),tamper=0;ok(r.count==="4","fixture");
 for(const edit of [q=>q.ground.steps.push(3),q=>q.ground.scale="1",q=>q.ground.source.clauses=[],q=>q.count="7",q=>q.receipt.count="7"]){let q=copy(r);edit(q);ok(!B.verify(s,q),"tamper");tamper++}
 ok(B.run(s,{discovery:0}).status==="UNKNOWN","discovery cap");ok(!B.verify(s,r,{verification:0}),"verify cap");ok(B.run(s,{work:0}).status==="UNKNOWN","work");
 return {study:"DGN-020",small,tamperRejected:tamper,budgetControls:3,workCap:work,verificationCap:verification,guarded,nested,ordinary}
}
console.log(JSON.stringify(campaign(require('../src/selector_fold.js'),require('../src/intention_partition.js'),require('../../adaptive-interpreter/src/dense_count.js')),null,2));
