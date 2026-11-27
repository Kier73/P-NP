// HONEY-LANG-017: procedural rank-geodesic interval generator.
// Run: node experiments/honey_lang017_interval_generator.js
// B-A=UV (full rank factorization). Every interval site is A+UPV
// for an idempotent P on the rank-r intrinsic coordinates. Generate
// P from complementary image/kernel subspaces, audit vs all binary
// matrices for r<=4. Exact query and witness, exhaustive small ambient
// controls. Large fixtures have intentionally low-rank differences.
// Exponential in center rank, not a general polynomial rank median.
function run(){
 const rg=n=>Array.from({length:n},(_,i)=>i),xor=(a,b)=>a.map((x,i)=>x^b[i]),zero=n=>Array(n).fill(0);
 function factor(M){let p=new Map(),U=[],V=[];for(let i=0;i<M.length;i++){let v=M[i],a=0;for(let [j,k] of p)if(v>>j&1){v^=V[k];a^=1<<k;}if(v){p.set(31-Math.clz32(v),V.length);a^=1<<V.length;V.push(v);U.push(0);}for(let j=0;j<U.length;j++)if(a>>j&1)U[j]|=1<<i;}return {U,V};}
 const rank=M=>factor(M).V.length;
 function apply(A,B){return A.map(a=>B.reduce((s,b,i)=>s^((a>>i&1)?b:0),0));}
 function unpack(x,r,c){return rg(r).map(i=>(x>>>(i*c))&((1<<c)-1));}
 function idempotents(r){let out=[];for(let x=0;x<2**(r*r);x++){let P=unpack(x,r,r);if(!xor(apply(P,P),P).some(Boolean))out.push(P);}return out;}
 // Generate projections by splitting the vector space into image and
 // kernel. Enumerate independent subspaces using canonical row bases.
 function subspaces(r){
  let levels=[[[]]],seen=new Set([""]);for(let k=0;k<r;k++){let next=[];for(let B of levels[k])for(let v=1;v<1<<r;v++){let a=[...B,v];for(let i=0,j=0;j<r;j++){let p=i;while(p<a.length&&!(a[p]>>j&1))p++;if(p===a.length)continue;[a[i],a[p]]=[a[p],a[i]];for(let l=0;l<a.length;l++)if(l!==i&&(a[l]>>j&1))a[l]^=a[i];i++;}a=a.filter(Boolean);if(a.length!==k+1)continue;let key=a.join(",");if(!seen.has(key)){seen.add(key);next.push(a);}}levels.push(next);}return levels;
 }
 function projections(r){
  let S=subspaces(r),out=[],pairs=0;
  for(let k=0;k<=r;k++)for(let U of S[k])for(let V of S[r-k]){
   pairs++;let B=[...U,...V];if(rank(B)!==r)continue;
   // Coordinates by full span enumeration, then map standard column
   // basis to its U component; return row masks of projection.
   let pts=[0];for(let b of B)pts=pts.concat(pts.map(x=>x^b));
   let P=zero(r);for(let j=0;j<r;j++){let a=pts.indexOf(1<<j),u=U.reduce((s,v,i)=>s^((a>>i&1)?v:0),0);for(let i=0;i<r;i++)P[i]|=(u>>i&1)<<j;}
   if(xor(apply(P,P),P).some(Boolean))throw Error("projection");out.push(P);
  }
  if(new Set(out.map(x=>x.join(","))).size!==out.length)throw Error("duplicate");
  return {out,pairs,subspaces:S.map(x=>x.length)};
 }
 const cache=new Map();let counts=[];
 for(let r=0;r<=5;r++){let z=projections(r);if(r<=4){let a=idempotents(r).map(x=>x.join(",")).sort(),b=z.out.map(x=>x.join(",")).sort();if(a.join(";")!==b.join(";"))throw Error("idempotents");}cache.set(r,z.out);counts.push({r,sites:z.out.length,pairs:z.pairs,subspaces:z.subspaces});}
 function make(A,B){
  let {U,V}=factor(xor(A,B)),r=V.length,UR=rg(A.length).map(i=>U.reduce((s,u,j)=>s|((u>>i&1)<<j),0));
  let Ps=cache.get(r);if(!Ps)throw Error("rank cap");
  let sites=Ps.map(P=>xor(A,apply(apply(UR,P),V)));
  for(let X of sites)if(rank(xor(A,X))+rank(xor(B,X))!==r)throw Error("interval");
  return {r,sites,query(Y){let best=Infinity,witness;for(let X of sites){let c=r+rank(xor(X,Y));if(c<best){best=c;witness=X;}}return {best,witness};}};
 }
 let seed=261126,rand=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n;},rows=[];
 for(let [m,n,r,trials,queries] of [[2,2,2,32,16],[3,3,3,32,16],[8,8,2,64,16],[16,16,3,64,16],[16,16,4,16,8],[16,16,5,4,4]]){
  let stats={m,n,r,trials,queries:0,siteEvaluations:0,ambientChecks:0,witnessChecks:0,lowerTight:0,maxGap:0};
  for(let t=0;t<trials;t++){
   let A=rg(m).map(()=>rand(1<<n)),U=rg(m).map(()=>rand(1<<r)),V=rg(r).map(()=>rand(1<<n)),B=xor(A,apply(U,V)),G=make(A,B);
   for(let q=0;q<queries;q++){
    let Y=rg(m).map(()=>rand(1<<n)),z=G.query(Y);stats.queries++;stats.siteEvaluations+=G.sites.length;
    let actual=rank(xor(A,z.witness))+rank(xor(B,z.witness))+rank(xor(Y,z.witness));if(actual!==z.best)throw Error("witness");stats.witnessChecks++;
    let L=Math.ceil((G.r+rank(xor(A,Y))+rank(xor(B,Y)))/2);if(z.best<L)throw Error("bound");stats.lowerTight+=+(z.best===L);stats.maxGap=Math.max(stats.maxGap,z.best-L);
    if(m*n<=9){let best=Infinity;for(let i=0;i<2**(m*n);i++){let X=unpack(i,m,n);best=Math.min(best,rank(xor(A,X))+rank(xor(B,X))+rank(xor(Y,X)));}if(best!==z.best)throw Error("brute");stats.ambientChecks++;}
   }
  }rows.push(stats);
 }
 return {counts,rows};
}
console.log(JSON.stringify(run(),null,2));
