"use strict";
function campaign(N,F,X,D,O){
 const ok=(b,m)=>{if(!b)throw Error(m)},copy=x=>JSON.parse(JSON.stringify(x));
 let seed=0x614b9e72;function next(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
 function random(n,small=false){let clauses=[];for(let i=0;i<(small?next(10):Math.floor(n*4.26));i++){let v=new Set(),w=small?next(Math.min(n,4)+1):3;while(v.size<w)v.add(1+next(n));clauses.push([...v].map(x=>next(2)?x:-x))}return {kind:"cnf",n,clauses}}
 function cond(s,E){return {...s,clauses:[...s.clauses,...E.map(e=>[e.mask===1?-e.v:e.v])]}}
 function brute(s){let count=0;for(let x=0;x<2**s.n;x++)if(s.clauses.every(c=>c.some(l=>((x>>(Math.abs(l)-1))&1)===Number(l>0))))count++;return String(count)}
 function and(clauses,y,a,b){clauses.push([-y,a],[-y,b],[y,-a,-b])}
 function graph(s,variants,extra){
  const sources=[s],edges=[],offers=[];let formation=0;
  for(let i=0;i<variants;i++){
   let p=Array.from({length:s.n},(_,j)=>j+1);for(let j=p.length-1;j>0;j--){let l=next(j+1);[p[j],p[l]]=[p[l],p[j]]}p=p.map(v=>next(2)?v:-v);
   const clauses=s.clauses.map(c=>c.map(l=>Math.sign(l)*p[Math.abs(l)-1])),k=s.n;let n=k;
   // Eliminate a dependent output before its own inputs (forward projection
   // order); this exercises preimage propagation across eliminated coordinates.
   if(k>=2){and(clauses,++n,k+2,2);and(clauses,++n,1,2)}
   else clauses.push([++n,-1],[-n,1]);
   for(let j=0;j<extra;j++)and(clauses,++n,1+j%k,1+(j+1)%k);
   n++;const source={kind:"cnf",n,clauses},proof=F.prepare(source,Array.from({length:k},(_,j)=>j+1),{work:600000,support:4});
   ok(proof.status==="exact"&&proof.residual.variables.length===k,"projection formation");formation+=proof.metrics.work;
   let from=sources.length,to=from+1;sources.push(source,proof.residual.source);edges.push({kind:"projection",from,to,proof},{kind:"signed",from:to,to:0,map:X.inverse(p)});offers.push({from,n,k});
  }
  return {g:{version:"DGN-022-network-v1",root:0,sources,edges},offers,formation};
 }
 function request(o,j){let v=j%4===0?o.n:j%4===1?o.k+1:j%4===2?o.k+2:1+next(o.k);return [{v,mask:1+next(2)}]}
 let small=0,observations=0,refined=0;
 for(let i=0;i<40;i++){let s=random(2+next(4),true),{g,offers}=graph(s,2,1),r=D.solve(s),h=N.open(g,r),Q=[];ok(h.status==="admitted","small admission "+i);
  for(let j=0;j<12;j++){let o=offers[j%2],E=request(o,j);if(j%3===0&&!E.some(e=>e.v===1))E.push({v:1,mask:1+next(2)});let q=h.query(o.from,E);ok(q.status==="exact"&&q.count===brute(cond(g.sources[o.from],E)),"small oracle "+i+"/"+j);Q.push(q);observations++;if(q.rows.length>1)refined++}
  ok(N.verify(g,r,Q),"small replay");small++;
 }
 const rows=[],work=1200000,verification=8000000;
 for(let n of [20,28,36,44]){
  const s=random(n),{g,offers,formation}=graph(s,3,n*2),r=D.solve(s,{work,verification});
  if(r.status!=="exact"){rows.push({n,status:"UNKNOWN",reason:r.reason});continue}
  const h=N.open(g,r,{work,verification});if(h.status!=="admitted"){rows.push({n,status:"UNKNOWN",reason:h.reason});continue}
  let Q=[],nativeWork=0,queryWork=0,matched=0,unknown=0,maxRows=0,refinements=0;
  for(let j=0;j<24;j++){let o=offers[j%3],E=request(o,j);if(j%3===0&&!E.some(e=>e.v===1))E.push({v:1,mask:1+next(2)});let q=h.query(o.from,E,{work});ok(q.status==="exact","network");Q.push(q);queryWork+=q.work;maxRows=Math.max(maxRows,q.rows.length);if(q.rows.length>1)refinements++;
   const b=D.solve(cond(g.sources[o.from],E),{work,verification});nativeWork+=(b.metrics?.work??0)+(b.verificationWork??0);if(b.status==="exact"){ok(q.count===b.count&&D.verify(cond(g.sources[o.from],E),b,verification),"native");matched++}else unknown++;
  }
  let audit={work:0};ok(N.verify(g,r,Q,{verification:20000000,telemetry:audit}),"replay");
  const acquisition=formation+r.metrics.work+r.verificationWork+h.work+h.verificationWork;
  rows.push({n,sourceN:offers[0].n,rootCount:r.count,status:"exact",queries:Q.length,matched,unknown,maxRows,refinements,formation,edgeVerification:h.edgeVerification,acquisition,queryWork,total:acquisition+queryWork,nativeWork,externalReplay:audit.work,networkBytes:JSON.stringify(g).length});
 }
 const s={kind:"cnf",n:2,clauses:[]},{g,offers}=graph(s,1,0),r=D.solve(s),h=N.open(g,r),o=offers[0],E=[{v:3,mask:1}],q=h.query(o.from,E);ok(q.status==="exact"&&N.verify(g,r,[q]),"fixture");
 let tamper=0;for(const edit of [x=>x[0].count="999",x=>x[0].rows[0].weight="99",x=>x[0].rows[0].count="99",x=>x[0].rows.pop(),x=>x[0].path.pop()]){let a=copy([q]);edit(a);ok(!N.verify(g,r,a),"tamper");tamper++}
 let bad=copy(g);bad.edges[0].proof.steps[0].multiplicity=2;ok(N.open(bad,r).status==="UNKNOWN","bad reduction");
 bad=copy(g);bad.edges[1].map=[1,1];ok(N.open(bad,r).status==="UNKNOWN","bad map");
 const limited=N.open(g,r,{rowCap:1});ok(limited.query(o.from,E).reason==="row-cap","row cap");ok(limited.query(0,[]).count==="4","failure leaves observer intact");
 ok(h.query(o.from,E,{work:0}).status==="UNKNOWN","query budget");ok(!N.verify(g,r,[q],{verification:0}),"verify budget");
 bad=copy(g);bad.edges=[];ok(N.open(bad,r).query(o.from,E).reason==="no-path","no path");
 const peek=O.open(s,r);ok(peek.query([{v:1,mask:1}]).count==="2"&&peek.peek([]).count==="4"&&peek.count()==="2"&&peek.revision()===1,"absolute peek");
 return {study:"DGN-022",small,observations,refined,tamperRejected:tamper,controls:8,rows};
}
console.log(JSON.stringify(campaign(require('../src/heterogeneous_network.js'),require('../src/functional_transport.js'),require('../src/coordinate_transport.js').transport,require('../../adaptive-interpreter/src/dense_count.js'),require('../src/computation_observer.js')),null,2));
