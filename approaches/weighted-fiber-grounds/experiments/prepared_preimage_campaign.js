"use strict";
function campaign(S,F,D){
const ok=(b,m)=>{if(!b)throw Error(m)},copy=x=>JSON.parse(JSON.stringify(x));
let seed=0x2a5d9e3b;function next(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function and(c,y,a,b){c.push([-y,a],[-y,b],[y,-a,-b])}
function graph(s,k,extra){
 const c=s.clauses.map(x=>x.slice()),n=s.n;for(let i=0;i<k;i++)and(c,n+1+i,2*i+1,2*i+2);for(let i=0;i<extra;i++)and(c,n+k+1+i,1+i%n,1+(i+1)%n);
 const a={kind:"cnf",n:n+k+extra+2,clauses:c},red=F.prepare(a,Array.from({length:n},(_,i)=>i+1),{work:600000});
 ok(red.status==="exact"&&red.residual.variables.length===n,"reduction");
 return {g:{version:"DGN-022-network-v1",root:0,sources:[red.residual.source,a],edges:[{kind:"projection",from:1,to:0,proof:red}]},formation:red.metrics.work};
}
function cond(s,E){return {...s,clauses:[...s.clauses,...E.map(e=>[e.mask===2?e.v:-e.v])]}}
function brute(s){let count=0;for(let x=0;x<2**s.n;x++)if(s.clauses.every(c=>c.some(l=>((x>>(Math.abs(l)-1))&1)===Number(l>0))))count++;return String(count)}
function expected(E){let a=0n,b=1n;for(const e of E){let A=0n,B=0n;for(const [x,y] of e.mask===1?[[0,1],[1,0]]:[[1,1]]){let z=(x?a:0n)+b;if(y)B+=z;else A+=z}a=A;b=B}return String(4n*(a+b))}
let small=0,observations=0;for(let j=0;j<32;j++){
 const n=2+2*next(3),k=n/2,s={kind:"cnf",n,clauses:Array.from({length:next(9)},()=>Array.from({length:next(4)},()=>{let v=1+next(n);return next(2)?v:-v}))},{g}=graph(s,k,0),h=S.openPrepared(g),Q=[];
 for(let i=0;i<8;i++){let E=Array.from({length:k},(_,j)=>({v:n+1+j,mask:1+next(2)}));let q=h.query(1,E);ok(q.status==="exact"&&q.count===brute(cond(g.sources[1],E)),"small "+j+"/"+i);Q.push(q);observations++}
 ok(S.verifyPrepared(g,Q),"small verify");small++;
}
const work=1200000,verification=4000000,rows=[];
for(const k of [4,8,16,24,32,48]){
 const n=2*k,s={kind:"cnf",n,clauses:Array.from({length:n-1},(_,i)=>[i+1,i+2])},{g,formation}=graph(s,k,2*k),h=S.openPrepared(g,{verification}),cold=S.open(g,{verification});
 let Q=[],p=0,v=0,c=0,cv=0,reused=0,computed=0,first=null,changes=[],native=0,nativeMatches=0,peak=0;
 let E=Array.from({length:k},(_,i)=>({v:n+1+i,mask:1}));
 for(let i=0;i<16;i++){
  if(i){let j=next(k);E=E.map((e,l)=>l===j?{v:e.v,mask:3-e.mask}:e)}
  let a=h.query(1,E,{work,verification}),b=cold.query(1,E,{work,verification});
  ok(a.status==="exact"&&a.mode==="prepared"&&b.status==="exact"&&a.count===b.count&&a.count===expected(E),"structured "+k+"/"+i);
  Q.push(a);p+=a.metrics.producer;v+=a.metrics.verification;c+=b.metrics.producer;cv+=b.metrics.verification;reused+=a.metrics.reused;computed+=a.metrics.computed;peak=Math.max(peak,a.metrics.peak);
  if(!i)first={producer:a.metrics.producer,verification:a.metrics.verification,prepare:a.metrics.prepared,computed:a.metrics.computed};
  else changes.push({producer:a.metrics.producer,reused:a.metrics.reused,computed:a.metrics.computed});
  if(i<2){let d=D.solve(cond(g.sources[1],E),{work,verification});native+=(d.metrics?.work??0)+(d.verificationWork??0);if(d.status==="exact"){ok(d.count===a.count&&D.verify(cond(g.sources[1],E),d,verification),"native");nativeMatches++}}
 }
 let audit={work:0};ok(S.verifyPrepared(g,Q,{verification:20000000,telemetry:audit}),"batch");
 rows.push({k,sourceN:g.sources[1].n,queries:Q.length,formation,edgeVerification:h.verificationWork,prepared:{producer:p,verification:v,total:p+v+formation+h.verificationWork,first,meanWarm:changes.reduce((z,x)=>z+x.producer,0)/changes.length,reused,computed,peak,external:audit.work,templates:h.size()},cold:{producer:c,verification:cv,total:c+cv+formation+cold.verificationWork},nativeFirstTwo:{work:native,exact:nativeMatches}});
}
const random=[];for(let n of [20,28,36,44]){
 const c=[];for(let i=0;i<Math.floor(n*4.26);i++){let v=new Set();while(v.size<3)v.add(1+next(n));c.push([...v].map(v=>next(2)?v:-v))}
 const {g,formation}=graph({kind:"cnf",n,clauses:c},6,0),h=S.openPrepared(g,{verification}),Q=[];let total=0,exact=0,nativeTotal=0,nativeExact=0,dense=0,prepared=0,attempts=[];
 let E=Array.from({length:6},(_,i)=>({v:n+1+i,mask:1}));
 for(let i=0;i<8;i++){if(i){let j=next(6);E=E.map((e,l)=>l===j?{v:e.v,mask:3-e.mask}:e)}
  const a=h.query(1,E,{work,verification}),d=D.solve(cond(g.sources[1],E),{work,verification});total+=a.metrics.producer+a.metrics.verification;nativeTotal+=(d.metrics?.work??0)+(d.verificationWork??0);
  if(a.status==="exact"){Q.push(a);exact++;if(a.mode==="dense")dense++;else prepared++;if(d.status==="exact")ok(a.count===d.count,"random match")}
  if(d.status==="exact"){nativeExact++;ok(D.verify(cond(g.sources[1],E),d,verification),"native")}
  attempts.push({status:a.status,mode:a.mode??null,attempts:a.metrics.attempts,producer:a.metrics.producer,verification:a.metrics.verification});
 }
 let audit={work:0};ok(S.verifyPrepared(g,Q,{verification:20000000,telemetry:audit}),"random verify");
 random.push({n,sourceN:g.sources[1].n,queries:8,exact,dense,prepared,nativeExact,total:total+formation+h.verificationWork,nativeTotal,formation,edgeVerification:h.verificationWork,external:audit.work,attempts});
}
const {g}=graph({kind:"cnf",n:2,clauses:[[1,2]]},1,0),h=S.openPrepared(g),E=[{v:3,mask:1}],q=h.query(1,E);ok(q.count==="8"&&q.mode==="prepared"&&S.verifyPrepared(g,[q]),"fixture");
let tamper=0;for(const edit of [a=>a.count="99",a=>a.scale="1",a=>a.plan.order.pop(),a=>a.receipt.values[0]="99",a=>a.assumptions[0].mask=2]){let a=copy(q);edit(a);ok(!S.verifyPrepared(g,[a]),"tamper");tamper++}
ok(h.query(1,E,{work:0}).status==="UNKNOWN","budget");ok(h.query(1,E).count==="8","recovery");ok(!S.verifyPrepared(g,[q],{verification:0}),"verify budget");
const noCache=S.openPrepared(g,{maxTemplates:0});ok(noCache.query(1,E).status==="exact"&&noCache.size()===0,"no cache");
const forced=S.openPrepared(g,{cells:1}),z=forced.query(1,E);ok(z.status==="exact"&&z.mode==="dense"&&S.verifyPrepared(g,[z],{cells:1}),"fallback");
return {study:"DGN-024",small,observations,tamperRejected:tamper,controls:5,workCap:work,verificationCap:verification,rows,random};
}
console.log(JSON.stringify(campaign(require('../src/symbolic_preimage.js'),require('../src/functional_transport.js'),require('../../adaptive-interpreter/src/dense_count.js')),null,2));
