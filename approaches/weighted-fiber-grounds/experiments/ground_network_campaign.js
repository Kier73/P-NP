"use strict";
function campaign(N,X,D,O){
const ok=(b,m)=>{if(!b)throw Error(m)},copy=x=>JSON.parse(JSON.stringify(x));
let seed=0x51f9b0a3;function next(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function random(n,small=false){let clauses=[];for(let i=0;i<(small?next(14):Math.floor(n*4.26));i++){let v=new Set(),w=small?next(Math.min(n,4)+1):3;while(v.size<w)v.add(1+next(n));clauses.push([...v].map(x=>next(2)?x:-x))}return {kind:"cnf",n,clauses}}
function graph(s,k){
 const sources=[s],edges=[];
 for(let i=1;i<k;i++){let p=Array.from({length:s.n},(_,j)=>j+1);for(let j=p.length-1;j>0;j--){let l=next(j+1);[p[j],p[l]]=[p[l],p[j]]}p=p.map(v=>next(2)?v:-v);
  let clauses=sources[i-1].clauses.map(c=>c.map(l=>Math.sign(l)*p[Math.abs(l)-1]).reverse()).reverse();
  clauses.push([1,-1]);if(clauses.length>1)clauses.push(clauses[0].slice());
  sources.push({kind:"cnf",n:s.n,clauses});edges.push({from:i,to:i-1,map:X.inverse(p)});
 }return {version:"DGN-021-network-v1",root:0,sources,edges};
}
function cond(s,E){return {...s,clauses:[...s.clauses,...E.map(e=>[e.mask===1?-e.v:e.v])]}}
function brute(s){let count=0;for(let x=0;x<2**s.n;x++)if(s.clauses.every(c=>c.some(l=>((x>>(Math.abs(l)-1))&1)===Number(l>0))))count++;return String(count)}
function intent(n){let v=1+next(n),E=[{v,mask:1+next(2)}];if(n>1&&next(2))E.push({v:v%n+1,mask:1+next(2)});return E}
let small=0,observations=0;
for(let i=0;i<32;i++){let s=random(1+next(8),true),g=graph(s,4),r=D.solve(s),h=N.open(g,r),Q=[];ok(h.status==="admitted","small open");for(let j=0;j<12;j++){let from=next(4),E=intent(s.n),q=h.query(from,E);ok(q.status==="exact"&&q.count===brute(cond(g.sources[from],E)),"small oracle");Q.push(q);observations++}ok(N.verify(g,r,Q),"small replay");small++}
let rows=[];const work=1200000,verification=8000000;
for(let n of [20,28,36,44,52]){
 const s=random(n),g=graph(s,6),r=D.solve(s,{work,verification});
 if(r.status!=="exact"){rows.push({n,status:"UNKNOWN",reason:r.reason});continue}
 const h=N.open(g,r,{work,verification});if(h.status!=="admitted"){rows.push({n,status:"UNKNOWN",reason:h.reason});continue}
 const cost=r.metrics.work+r.verificationWork+h.work+h.verificationWork,handles=[];
 let baseCost=0,baselineUnknown=0;
 for(let i=0;i<g.sources.length;i++){const p=D.solve(g.sources[i],{work,verification});baseCost+=(p.metrics?.work??0)+(p.verificationWork??0);if(p.status!=="exact"){handles.push(null);continue}ok(p.count===r.count,"root count");const a=O.open(g.sources[i],p,{work,verification});baseCost+=a.work+a.verificationWork;handles.push(a.status==="admitted"?{h:a,last:new Map()}:null)}
 let Q=[],nativeWork=0,queryWork=0,matched=0,localWork=0,localMatches=0,maxPath=0;
 for(let j=0;j<36;j++){let from=j%6,E=intent(n),q=h.query(from,E);ok(q.status==="exact","network query");Q.push(q);queryWork+=q.work;maxPath=Math.max(maxPath,q.path.length);
  const b=D.solve(cond(g.sources[from],E),{work,verification});nativeWork+=(b.metrics?.work??0)+(b.verificationWork??0);if(b.status==="exact"){ok(q.count===b.count&&D.verify(cond(g.sources[from],E),b,verification),"native");matched++}else baselineUnknown++;
  const a=handles[from];if(a){let next=new Map(E.map(e=>[e.v,e.mask])),changes=[];for(const v of new Set([...a.last.keys(),...next.keys()]))if((a.last.get(v)??3)!==(next.get(v)??3))changes.push({v,mask:next.get(v)??3});const z=a.h.query(changes);ok(z.status==="exact"&&z.count===q.count,"local");a.last=next;localWork+=z.work;localMatches++}
 }
 let audit={work:0};ok(N.verify(g,r,Q,{verification:20000000,telemetry:audit}),"network replay");
 rows.push({n,status:"exact",sources:6,edges:5,maxPath,count:r.count,queries:Q.length,matched,baselineUnknown,localMatches,network:{acquisition:cost,edgeVerification:h.edgeVerification,queryWork,total:cost+queryWork,externalReplay:audit.work},separate:{acquisition:baseCost,queryWork:localWork,total:baseCost+localWork},fresh:{total:nativeWork},networkBytes:JSON.stringify(g).length,proofBytes:JSON.stringify(r).length});
}
const g=graph({kind:"cnf",n:3,clauses:[[1],[-2,3]]},3),r=D.solve(g.sources[0]),h=N.open(g,r),q=h.query(2,[{v:1,mask:1}]);ok(q.status==="exact"&&N.verify(g,r,[q]),"fixture");
let tamper=0;for(const edit of [a=>a[0].count="999",a=>a[0].map[0]*=-1,a=>a[0].path.pop(),a=>a[0].event.events.push({v:3,mask:0}),a=>a[0].from=0]){let a=copy([q]);edit(a);ok(!N.verify(g,r,a),"tamper");tamper++}
const bad=copy(g);bad.edges[0].map=[1,1,3];ok(N.open(bad,r).status==="UNKNOWN","bad map");
const disconnected=copy(g);disconnected.edges=[];const k=N.open(disconnected,r);ok(k.query(2,[]).reason==="no-path","unresolved");
ok(h.query(1,[],{expectedRevision:0}).reason==="stale","stale");ok(h.query(0,[],{work:0}).status==="UNKNOWN","budget");ok(!N.verify(g,r,[q],{verification:0}),"verify budget");
return {study:"DGN-021",small,observations,tamperRejected:tamper,controls:5,rows};
}
console.log(JSON.stringify(campaign(require('../src/ground_network.js'),require('../src/coordinate_transport.js').transport,require('../../adaptive-interpreter/src/dense_count.js'),require('../src/computation_observer.js')),null,2));
