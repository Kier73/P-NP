"use strict";
function campaign(F,D,A){
 const ok=(b,m)=>{if(!b)throw Error(m)};
 let seed=0xc0c513d5;function next(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
 function graph(n){
  let edges=Array.from({length:n},(_,i)=>[i,(i+1)%n]),p;do{p=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=next(i+1);[p[i],p[j]]=[p[j],p[i]]}}while(p.some((u,i)=>i%2===0&&[1,n-1].includes(Math.abs(u-p[i+1]))));
  for(let i=0;i<n;i+=2)edges.push([p[i],p[i+1]]);
  let inc=Array.from({length:n},()=>[]);edges.forEach(([u,v],i)=>{inc[u].push(i+1);inc[v].push(i+1)});
  let clauses=[];for(let i=0;i<n;i++){let v=inc[i],b=Number(i===0),allowed=[];for(let x=0;x<8;x++)if(((x&1)^((x>>1)&1)^((x>>2)&1))===b)allowed.push(x);let f=allowed[next(allowed.length)];
   for(let x=0;x<8;x++)if(((x&1)^((x>>1)&1)^((x>>2)&1))!==b||x===f)clauses.push(v.map((e,j)=>(x>>j)&1?-e:e));
  }
  return {kind:"cnf",n:edges.length,clauses};
 }
 const work=1200000,verification=3200000,graphs=[];
 for(const n of [32,64,128,256]){
  const s=graph(n),f=F.open(s,[1,2],{work,verification});for(let i=0;i<4;i++)f.run(i,i%2?"cpu-b":"cpu-a","dense",20000,40000);
  const before=f.snapshot();ok(F.verify(s,before),"partial");for(const i of before.missing)f.run(i,"cpu-a","affine",110000,220000);
  const r=f.snapshot();ok(r.status==="exact"&&r.count==="0"&&F.verify(s,r),"graph exact");
  let a=A.run(s,{work,verification}),d=D.solve(s,{work,verification});ok(a.status==="exact"&&a.count==="0"&&A.verify(s,a,{verification}),"affine native");
  if(d.status==="exact")ok(d.count==="0"&&D.verify(s,d,verification),"dense native");
  graphs.push({variables:s.n,clauses:s.clauses.length,initialCommitted:before.receipts.length,finalCommitted:r.receipts.length,affineAccepted:r.receipts.filter(x=>x.request.mode==="affine").length,producer:r.metrics.producer,verification:r.metrics.verification,affineDirect:{producer:a.metrics.producer,verification:a.metrics.verification},denseDirect:{status:d.status,producer:d.metrics?.work??0,verification:d.verificationWork??0}});
 }
 // A positive, independently known partial observation while the parent
 // is deliberately left incomplete. Split x1 in a 25-variable OR path.
 const n=25,s={kind:"cnf",n,clauses:Array.from({length:n-1},(_,i)=>[i+1,i+2])},f=F.open(s,[1],{work,verification});
 const a=f.assign(0,"cpu-a","dense",200000,400000);ok(a.status==="assigned","assign");
 ok(f.execute({...a.request,epoch:99}).reason==="execution-admission","unadmitted execution");
 const x=f.execute(a.request);ok(f.execute(a.request).reason==="execution-admission","duplicate execution");ok(f.accept(x).status==="exact","lane");
 const partial=f.snapshot();ok(partial.status==="UNKNOWN"&&BigInt(partial.lowerBound)>0n&&F.verify(s,partial),"positive partial");
 const h=f.observe(0);ok(h.status==="admitted","partial Ground");
 const q=h.query([{v:3,mask:1}]),b=h.query([{v:3,mask:2}]);ok(q.status==="exact"&&b.status==="exact"&&BigInt(q.count)+BigInt(b.count)===BigInt(partial.lowerBound),"partition");
 ok(f.run(1,"cpu-b","dense",200000,400000).status==="exact","remaining");
 const r=f.snapshot();let fib=[0n,1n];for(let i=2;i<=n+2;i++)fib.push(fib[i-1]+fib[i-2]);ok(r.count===String(fib[n+2])&&partial.lowerBound===String(fib[n])&&F.verify(s,r),"path oracle");
 return {study:"DGN-016-extension",graphs,positivePartial:{variables:n,parentStatus:partial.status,lowerBound:partial.lowerBound,observations:{zero:q.count,one:b.count,work:q.work+b.work},finalCount:r.count,admissionWork:h.work+h.verificationWork},executionAdmissionControls:2};
}
console.log(JSON.stringify(campaign(require('../src/candidate_fabric.js'),require('../../adaptive-interpreter/src/dense_count.js'),require('../src/affine_hull_ground.js')),null,2));
