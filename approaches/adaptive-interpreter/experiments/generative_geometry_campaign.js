const H=require('../src/generative_geometry.js'),G=require('../src/solution_geometry.js'),saved=require('../evidence/projection-residuals.json');
function campaign(H,G,saved){
 const ok=(b,m)=>{if(!b)throw Error(m)},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),clone=x=>JSON.parse(JSON.stringify(x));
 const sat=(s,w)=>s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0)));
 const witness=(n,k)=>Array.from({length:n},(_,i)=>k>>i&1);
 const stats=r=>({status:r.status,reason:r.reason??null,count:r.count??null,lower:r.lower??null,upper:r.upper??null,free:r.free?.length??null,definitions:r.gates?.length??null,residual:r.residual?.clauses.length??null,cubes:r.cover?.geometry.cubes.length??null,work:r.metrics?.work??null,coverWork:r.cover?.metrics.work??null,verification:r.verificationWork??null});
 const plain=r=>({status:r.status,count:r.geometry?.count??null,lower:r.geometry?.lower??null,cubes:r.geometry?.cubes.length??null,work:r.metrics?.work??null,verification:r.verificationWork??null});
 const and=(s,a,b,z)=>s.clauses.push([-a,-b,z],[a,-z],[b,-z]);
 const xor=(s,a,b,z)=>s.clauses.push([a,b,-z],[a,-b,z],[-a,b,z],[-a,-b,-z]);
 const equal=(s,a,b)=>s.clauses.push([-a,b],[a,-b]);
 let seed=27027,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const permute=s=>{let P=Array.from({length:s.n},(_,i)=>i+1);for(let i=P.length-1;i>0;i--){let j=rnd(i+1);[P[i],P[j]]=[P[j],P[i]];}return {kind:"cnf",n:s.n,clauses:s.clauses.map(c=>c.map(l=>Math.sign(l)*P[Math.abs(l)-1]))};};
 let diff={sources:0,witnesses:0,definitions:0,tamper:0};
 for(let i=0;i<120;i++){
  let n=3+rnd(6),s={kind:"cnf",n,clauses:[]};
  if(i%3===0){and(s,1,2,3);for(let k=4;k<=n;k++)if(rnd(2))and(s,k-2,k-1,k);else xor(s,k-2,k-1,k);if(i%6===0)s.clauses.push([rnd(n)+1]);s=permute(s);}
  else if(i%3===1){for(let j=0;j<n*2;j++){let c=[];for(let k=0;k<3;k++)c.push((rnd(2)?1:-1)*(1+rnd(n)));s.clauses.push(c)}}
  else {for(let j=1;j<n;j+=2)equal(s,j,j+1);if(i%5===0)s.clauses.push([]);}
  const E=[];for(let j=0;j<2**n;j++){const w=witness(n,j);if(sat(s,w))E.push(w.join(""));}
  const r=H.discover(s);ok(r.status==="exact"&&H.verify(s,r)&&r.count===String(E.length),"differential "+i);
  const h=H.admit(s,r),seen=new Set();ok(h.status==="admitted","admit");
  for(let j=0;j<E.length;j++){const w=h.unrank(String(j));ok(w&&sat(s,w)&&h.rank(w)===String(j),"navigation");seen.add(w.join(""));diff.witnesses++;}
  ok(seen.size===E.length&&E.every(w=>seen.has(w))&&h.unrank(String(E.length))===null,"exact image");
  const bad=clone(r);bad.count=String(BigInt(r.count)+1n);ok(!H.verify(s,bad),"count corruption");diff.tamper++;
  if(r.gates.length){const bad=clone(r);bad.gates[0].table[0]^=1;ok(!H.verify(s,bad),"forged relation");diff.tamper++;}
  diff.sources++;diff.definitions+=r.gates.length;
 }
 const tests=[];
 function measure(name,s,count,dim,compare=true){
  const r=H.discover(s);ok(r.status==="exact"&&H.verify(s,r)&&r.count===String(count),"control "+name+" "+JSON.stringify(stats(r)));
  if(dim!==null)ok(r.free.length===dim,"dimension "+name+" "+JSON.stringify(stats(r)));
  const h=H.admit(s,r),ranks=[0n,count/2n,count-1n].filter(x=>x>=0n&&x<count);
  for(const k of ranks){const w=h.unrank(String(k));ok(w&&sat(s,w)&&h.rank(w)===String(k),"large rank "+name);}
  const q=compare?G.discover(s,{work:1000000,nodeCap:10000}):null;
  if(q){ok(G.verify(s,q),"plain cover");ok(BigInt(q.geometry.lower)<=count&&BigInt(q.geometry.upper)>=count,"bounds");}
  tests.push({name,n:s.n,clauses:s.clauses.length,chart:stats(r),coordinate:q?plain(q):null,navigation:ranks.map(String)});
  return r;
 }
 for(let m of [8,16,64,128]){let s={kind:"cnf",n:2*m,clauses:[]};for(let j=1;j<=m;j++)equal(s,j,m+j);measure("equality-"+m,s,1n<<BigInt(m),m);}
 for(let m of [8,16,64,128]){let s={kind:"cnf",n:3*m,clauses:[]};for(let j=1;j<=m;j++)and(s,2*j-1,2*j,2*m+j);measure("and-product-"+m,s,1n<<BigInt(2*m),2*m);}
 for(let m of [8,32,128]){let s={kind:"cnf",n:2*m-1,clauses:[]};let a=1;for(let j=2;j<=m;j++){let z=m+j-1;and(s,a,j,z);a=z;}measure("shuffled-and-chain-"+m,permute(s),1n<<BigInt(m),m);}
 for(let m of [8,32]){let s={kind:"cnf",n:2*m-1,clauses:[]};let a=1;for(let j=2;j<=m;j++){let z=m+j-1;xor(s,a,j,z);a=z;}measure("xor-chain-"+m,s,1n<<BigInt(m),m);}
 const mixed={kind:"cnf",n:5,clauses:[]};and(mixed,1,2,3);xor(mixed,3,4,5);mixed.clauses.push([5],[-1,4]);const mc=Array.from({length:32},(_,j)=>witness(5,j)).filter(w=>sat(mixed,w)).length;const mr=measure("nonlinear-residual",mixed,BigInt(mc),null);
 const zero={kind:"cnf",n:3,clauses:[[1],[-2],[3]]};measure("zero-dimensional",zero,1n,0);
 const unsat={kind:"cnf",n:2,clauses:[[1],[-1]]};measure("contradiction",unsat,0n,null);
 let bad=clone(mr);bad.residual.clauses.push([]);ok(!H.verify(mixed,bad),"residual forgery");diff.tamper++;
 bad=clone(mr);bad.free.reverse();ok(!H.verify(mixed,bad),"coordinate forgery");diff.tamper++;
 const widthSource={kind:"cnf",n:19,clauses:[]};let a=1;for(let j=2;j<=10;j++){let z=10+j-1;and(widthSource,a,j,z);a=z;}widthSource.clauses.push([a,1]);
 const width=H.discover(widthSource,{residualWidth:2});ok(width.status==="UNKNOWN"&&width.reason==="residual-width","width refusal");
 const partial=H.discover({kind:"cnf",n:4,clauses:[[1,2,3,4]]},{coverWork:0});ok(partial.status==="partial"&&H.verify({kind:"cnf",n:4,clauses:[[1,2,3,4]]},partial),"partial");
 const dense=[];for(let i=0;i<saved.records.length;i++){const s=saved.records[i].source,r=H.discover(s,{work:1000000,coverWork:1000000,nodeCap:10000});if(r.cover)ok(H.verify(s,r),"dense replay");dense.push({index:i,n:s.n,...stats(r)});}
 return {diff,tests,refusals:{width:stats(width),partial:stats(partial)},dense};
}
console.log(JSON.stringify(campaign(H,G,saved),null,2));
