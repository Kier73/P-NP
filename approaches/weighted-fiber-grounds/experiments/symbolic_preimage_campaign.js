"use strict";
function campaign(S,N,F,X,D,O){
 const ok=(b,m)=>{if(!b)throw Error(m)},copy=x=>JSON.parse(JSON.stringify(x));
 let seed=0x238a91cf;function next(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
 function and(c,y,a,b){c.push([-y,a],[-y,b],[y,-a,-b])}
 function cond(s,E){return {...s,clauses:[...s.clauses,...E.map(e=>[e.mask===2?e.v:-e.v])]}}
 function brute(s){let count=0;for(let x=0;x<2**s.n;x++)if(s.clauses.every(c=>c.some(l=>((x>>(Math.abs(l)-1))&1)===Number(l>0))))count++;return String(count)}
 function graph(s,c,n,p=null){
  const a={kind:"cnf",n,clauses:c},red=F.prepare(a,Array.from({length:s.n},(_,i)=>i+1),{work:600000,support:4});ok(red.status==="exact"&&red.residual.variables.length===s.n,"reduction");
  const g={version:"DGN-022-network-v1",root:0,sources:[s,red.residual.source,a],edges:[{kind:"projection",from:2,to:1,proof:red},{kind:"signed",from:1,to:0,map:p?X.inverse(p):Array.from({length:s.n},(_,i)=>i+1)}]};
  return {g,formation:red.metrics.work}
 }
 let small=0,observations=0;for(let j=0;j<48;j++){
  const n=2+next(4),s={kind:"cnf",n,clauses:Array.from({length:next(9)},()=>Array.from({length:next(4)},()=>{let v=1+next(n);return next(2)?v:-v}))};
  const p=Array.from({length:n},(_,i)=>i+1);for(let i=n-1;i>0;i--){let k=next(i+1);[p[i],p[k]]=[p[k],p[i]]}for(let i=0;i<n;i++)if(next(2))p[i]*=-1;
  const c=s.clauses.map(q=>q.map(l=>Math.sign(l)*p[Math.abs(l)-1]));and(c,n+1,n+2,2);and(c,n+2,1,2);
  const {g}=graph(s,c,n+3,p),h=S.open(g),Q=[];ok(h.status==="admitted","small admission");
  for(let i=0;i<8;i++){let E=[],vars=new Set();for(let j=0;j<1+next(4);j++)vars.add(1+next(n+3));for(const v of vars)E.push({v,mask:1+next(2)});let q=h.query(2,E);ok(q.status==="exact"&&q.count===brute(cond(g.sources[2],E)),"oracle "+JSON.stringify({n,j,i,E,q}));Q.push(q);observations++}
  ok(S.verify(g,Q),"small replay");small++;
 }
 const work=1200000,verification=4000000,rows=[];
 // Path OR constraints with each pair additionally observed via an AND
 // output. Independent two-state DP counts the conditioned original core.
 function oracle(k){let a=1n,b=1n;for(let i=1;i<2*k;i++){if(i%2===1){const z=a;a=b;b=z}else{const z=a;a=b;b=z+b}}return String(a+b)}
 for(const k of [4,6,8,12,20,32,48]){
  const n=2*k,s={kind:"cnf",n,clauses:Array.from({length:n-1},(_,i)=>[i+1,i+2])},c=s.clauses.map(x=>x.slice());
  for(let i=0;i<k;i++)and(c,n+1+i,2*i+1,2*i+2);
  // Irrelevant deterministic outputs and free coordinates are present but
  // excluded from the formed predicate. Their multiplicity is retained.
  for(let i=0;i<2*k;i++)and(c,n+k+1+i,1+i%n,1+(i+1)%n);
  const fullN=5*k+2,{g,formation}=graph(s,c,fullN),E=Array.from({length:k},(_,i)=>({v:n+1+i,mask:1})),expected=String(4n*BigInt(oracle(k)));
  const h=S.open(g,{verification}),r=h.query(2,E,{work,verification}),a={work:0};ok(r.status==="exact"&&r.count===expected&&S.verify(g,[r],{verification,telemetry:a}),"structured "+k);
  const d=D.solve(s,{work,verification}),old=N.open(g,d,{work,verification}),q=old.status==="admitted"?old.query(2,E,{work}):old;
  if(q.status==="exact")ok(q.count===expected&&N.verify(g,d,[q],{verification}),"row");
  const direct=D.solve(cond(g.sources[2],E),{work,verification});if(direct.status==="exact")ok(direct.count===expected&&D.verify(cond(g.sources[2],E),direct,verification),"native");
  rows.push({pairs:k,sourceN:fullN,rootN:n,expected,theoreticalUnmergedRows:String(3n**BigInt(k)),formation,symbolic:{status:r.status,variables:r.plan.cnf.n,clauses:r.plan.cnf.clauses.length,kept:r.plan.kept,dropped:r.plan.dropped,scale:r.plan.scale,edgeVerification:h.verificationWork,...r.metrics,total:formation+h.verificationWork+r.metrics.producer+r.metrics.verification,external:a.work,receiptBytes:JSON.stringify(r).length},row:{status:q.status,reason:q.reason??null,rows:q.rows?.length??null,query:q.work??0,total:formation+(d.metrics?.work??0)+(d.verificationWork??0)+(old.work??0)+(old.verificationWork??0)+(q.work??0)},direct:{status:direct.status,producer:direct.metrics?.work??0,verification:direct.verificationWork??0}});
 }
 const random=[];for(let n of [20,28,36,44]){
  const c=[];for(let i=0;i<Math.floor(4.26*n);i++){let v=new Set();while(v.size<3)v.add(1+next(n));c.push([...v].map(v=>next(2)?v:-v))}
  const s={kind:"cnf",n,clauses:c.slice()};for(let i=0;i<6;i++)and(c,n+i+1,2*i+1,2*i+2);
  const {g,formation}=graph(s,c,n+6),h=S.open(g,{verification}),E=Array.from({length:6},(_,i)=>({v:n+i+1,mask:1})),r=h.query(2,E,{work,verification}),d=D.solve(cond(g.sources[2],E),{work,verification});
  if(r.status==="exact"){ok(S.verify(g,[r],{verification:12000000}),"random replay");if(d.status==="exact")ok(d.count===r.count,"random agreement")}
  if(d.status==="exact")ok(D.verify(cond(g.sources[2],E),d,verification),"random native");
  random.push({n,formation,edgeVerification:h.verificationWork,symbolic:{status:r.status,reason:r.reason??null,count:r.count??null,...r.metrics},direct:{status:d.status,count:d.count??null,producer:d.metrics?.work??0,verification:d.verificationWork??0}});
 }
 const s={kind:"cnf",n:2,clauses:[]},c=[];and(c,3,1,2);const {g}=graph(s,c,4),h=S.open(g),E=[{v:3,mask:1}],r=h.query(2,E);ok(r.count==="6"&&S.verify(g,[r]),"fixture");
 let tamper=0;for(const edit of [q=>q.count="99",q=>q.plan.scale="1",q=>q.plan.cnf.clauses.pop(),q=>q.receipt.value="99",q=>q.path.pop()]){let q=copy(r);edit(q);ok(!S.verify(g,[q]),"tamper");tamper++}
 ok(h.query(2,E,{work:0}).status==="UNKNOWN","work");ok(h.query(2,E,{verification:0}).status==="UNKNOWN","verification");ok(!S.verify(g,[r],{verification:0}),"replay cap");
 let bad=copy(g);bad.edges[0].proof.scale="99";ok(S.open(bad).status==="UNKNOWN","bad edge");
 bad=copy(g);bad.edges=[];ok(S.open(bad).query(2,E).reason==="no-path","path");ok(h.query(2,E).count==="6","retry");
 return {study:"DGN-023",small,observations,tamperRejected:tamper,controls:6,workCap:work,verificationCap:verification,rows,random};
}
console.log(JSON.stringify(campaign(require('../src/symbolic_preimage.js'),require('../src/heterogeneous_network.js'),require('../src/functional_transport.js'),require('../src/coordinate_transport.js').transport,require('../../adaptive-interpreter/src/dense_count.js'),require('../src/computation_observer.js')),null,2));
