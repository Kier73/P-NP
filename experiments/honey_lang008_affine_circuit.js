// HONEY-LANG-008: exact affine support compression of common-update circuits.
// Run: node experiments/honey_lang008_affine_circuit.js
// GF(2). Translate one slice to zero, restrict candidate updates to
// joint column/row spaces of differences via rank-nonincreasing
// projections. Exhaustive reduced-space minimization, early stop on
// certified lower bound. Pair, joint-span and four-slice matching bounds.
// Sample embedded low-dimensional differences with arbitrary common
// offsets. Independently enumerate full ambient space for small cases.
// Synthetic circuits, not full MM ranks. No runtime claim.
function run(){
 const rg=n=>Array.from({length:n},(_,i)=>i);
 function rank(M){let p=new Map();for(let v of M){for(let [b,x] of p)if(v>>b&1)v^=x;if(v)p.set(31-Math.clz32(v),v);}return p.size;}
 function xor(A,B){return A.map((x,i)=>x^B[i]);}
 function transpose(A,n){return rg(n).map(j=>A.reduce((v,x,i)=>v|((x>>j&1)<<i),0));}
 function basis(vs){let out=[],p=new Map();for(let x of vs){let v=x;for(let [b,y] of p)if(v>>b&1)v^=y;if(v){p.set(31-Math.clz32(v),v);out.push(x);}}return out;}
 function span(B){let a=[0];for(let b of B)a=a.concat(a.map(x=>x^b));return a;}
 function encode(v,B){let p=new Map();for(let i=0;i<B.length;i++){let x=B[i],c=1<<i;for(let [b,[y,z]] of p)if(x>>b&1){x^=y;c^=z;}p.set(31-Math.clz32(x),[x,c]);}let c=0;for(let [b,[y,z]] of p)if(v>>b&1){v^=y;c^=z;}if(v)throw Error("not in span");return c;}
 function reduce(A,n){
  let anchor=A[0],D=A.map(M=>xor(M,anchor)),U=basis(D.flatMap(M=>transpose(M,n))),V=basis(D.flat());
  let r=U.length,c=V.length;
  let small=D.map(M=>transpose(transpose(M,n).map(u=>encode(u,U)),r).map(v=>encode(v,V)));
  function lift(X){let mid=X.map(v=>span(V)[v]);return rg(anchor.length).map(i=>mid.reduce((v,x,j)=>v^((U[j]>>i&1)?x:0),0));}
  if(small.some((M,i)=>xor(lift(M),D[i]).some(Boolean)))throw Error("lift");
  return {anchor,D,U,V,r,c,small,lift};
 }
 function bounds(D,n){
  let s=D.length,dist=[];for(let i=0;i<s;i++)for(let j=i+1;j<s;j++)dist.push(rank(xor(D[i],D[j])));
  let pair=Math.ceil(dist.reduce((a,b)=>a+b,0)/(s-1));
  let joint=Math.max(rank(D.flat()),rank(D.flatMap(M=>transpose(M,n))));
  let even=0;if(s===4){let [a,b,c,d,e,f]=dist;even=Math.max(a+f,b+e,c+d,rank(D.reduce(xor)));}
  return {pair,joint,even,L:Math.max(pair,joint,even)};
 }
 function exact(A,n,cap){
  let z=reduce(A,n),{r,c,small}=z,b=bounds(z.D,n),start=A.reduce((s,M)=>s+rank(M),0);
  if(r*c>cap)return {r,c,b,start,skipped:true};
  let N=2**(r*c),best=Infinity,choice=null,evals=0;
  for(let mask=0;mask<N;mask++){
   let X=rg(r).map(i=>(mask>>>(i*c))&((1<<c)-1)),cost=small.reduce((s,M)=>s+rank(xor(M,X)),0);evals++;
   if(cost<best){best=cost;choice=X;}
   if(best===b.L)break;
  }
  let update=xor(z.lift(choice),z.anchor),actual=A.reduce((s,M)=>s+rank(xor(M,update)),0);
  if(actual!==best||best<b.L||best>start)throw Error("optimum");
  return {r,c,b,start,best,update,evals,fullSpace:N};
 }
 let state=918273,rand=n=>{state^=state<<13;state^=state>>>17;state^=state<<5;return (state>>>0)%n;};
 let rows=[],examples=[];
 for(let s of [3,4])for(let [m,n,r,c,count] of [[2,2,2,2,256],[3,3,3,3,512],[8,8,2,3,512],[12,16,3,3,512],[16,16,3,4,256]]){
  let stats={s,m,n,r,c,count,evals:0,possible:0,tight:0,stronger:0,strict:0,rankOneTraps:0,higherRankEscapes:0,ambientBits:m*n,maxReducedBits:0,bruteChecks:0};
  for(let t=0;t<count;t++){
   let U=basis(rg(r).map(()=>rand(1<<m))),V=basis(rg(c).map(()=>rand(1<<n))),vspan=span(V);
   const lift=small=>rg(m).map(i=>small.reduce((v,x,j)=>v^((U[j]>>i&1)?vspan[x]:0),0));
   let anchor=rg(m).map(()=>rand(1<<n)),A=rg(s).map(i=>xor(anchor,lift(rg(U.length).map(()=>rand(vspan.length)))));
   // Alternate generic common offset and zero offset; local trap tests
   // use arbitrary-rank common updates, not necessarily in the original spans.
   if(t%2===0)A=A.map(M=>xor(M,anchor));
   let z=exact(A,n,16);if(z.skipped)throw Error("cap");
   stats.evals+=z.evals;stats.possible+=z.fullSpace;stats.tight+=+(z.best===z.b.L);stats.stronger+=+(z.b.L>z.b.pair);stats.strict+=+(z.best<z.start);stats.maxReducedBits=Math.max(stats.maxReducedBits,z.r*z.c);
   if(m*n<=9){let best=Infinity;for(let x=0;x<2**(m*n);x++){let X=rg(m).map(i=>(x>>>(i*n))&((1<<n)-1));best=Math.min(best,A.reduce((s,M)=>s+rank(xor(M,X)),0));}if(best!==z.best)throw Error("ambient brute");stats.bruteChecks++;}
   if(z.best<z.start&&m*n<=9){let improves=false;for(let u=1;u<1<<m;u++)for(let v=1;v<1<<n;v++){let X=rg(m).map(i=>(u>>i&1)?v:0);if(A.reduce((s,M)=>s+rank(xor(M,X)),0)<z.start)improves=true;}
    if(!improves){stats.rankOneTraps++;if(rank(z.update)>1)stats.higherRankEscapes++;if(examples.length<5)examples.push({s,A,best:z.best,start:z.start,update:z.update,rank:rank(z.update)});}}
  }
  rows.push(stats);
 }
 return {rows,examples};
}
console.log(JSON.stringify(run(),null,2));
