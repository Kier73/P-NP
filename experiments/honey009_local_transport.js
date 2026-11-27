// HONEY-009: explicit nearest-neighbor transport of shared cancellation.
// Run: node experiments/honey009_local_transport.js
// Dense 2x2 blocks on axial tile lattice (i,j), inner tile k is vertical
// layer. A travels along j, B along i, partial outputs along k. Each copy
// transmits one scalar per channel over ONE lattice edge. Inputs are
// assumed placed at injection edges; charge scalar arithmetic and hops,
// not physical elapsed time, bandwidth contention, initial/final I/O,
// memory, or compiler cost. Direct and independent Strassen use 4 raw
// channels; shared Strassen uses 7 encoded channels, so communication
// can erase arithmetic savings. This is a fixed 2x2 tiling, not recursive
// asymptotic compression. Standalone negation counted as one addition.
// Exact comparison against independent scalar dense MM, over 4 fields.
function run(){
 const rg=n=>Array.from({length:n},(_,i)=>i),mod=(x,p)=>(x%p+p)%p;
 const U=[[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]],V=[[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]],D=[[1,0,0,1,-1,0,1],[0,0,1,0,1,0,0],[0,1,0,1,0,0,0],[1,-1,1,0,0,1,0]];
 function execute(A,B,r,s,t,p,mode){
  const count={mul:0,add:0,hops:0},add=(a,b)=>{count.add++;return mod(a+b,p);},mul=(a,b)=>{count.mul++;return mod(a*b,p);};
  function lin(x,M){return M.map(row=>{let v=0,first=true;for(let i=0;i<row.length;i++)if(row[i]){let a=row[i]*x[i];if(first){v=a;first=false;if(row[i]<0)count.add++;}else v=add(v,a);}return mod(v,p);});}
  const copy=x=>{count.hops+=x.length;return x.slice();};
  const plus=(a,b)=>a.map((v,i)=>add(v,b[i]));
  let C=Array(r*t),depth=mode==="shared"?7:4;
  for(let k=s-1;k>=0;k--){
   // Each A block/form is injected at j=0, B at i=0. Explicit
   // one-neighbor forwarding along axial e_j/e_i directions.
   let a=rg(r).map(i=>mode==="shared"?lin(A[i*s+k],U):A[i*s+k]);
   let b=rg(t).map(j=>mode==="shared"?lin(B[k*t+j],V):B[k*t+j]);
   let next=Array(r*t);
   for(let i=0;i<r;i++)for(let j=0;j<t;j++){
    let x=a[i],y=b[j],z;
    if(mode==="direct")z=[add(mul(x[0],y[0]),mul(x[1],y[2])),add(mul(x[0],y[1]),mul(x[1],y[3])),add(mul(x[2],y[0]),mul(x[3],y[2])),add(mul(x[2],y[1]),mul(x[3],y[3]))];
    else {if(mode==="independent"){x=lin(x,U);y=lin(y,V);}z=x.map((u,h)=>mul(u,y[h]));if(mode==="independent")z=lin(z,D);}
    if(j+1<t)a[i]=copy(a[i]);if(i+1<r)b[j]=copy(b[j]);
    let pos=i*t+j;next[pos]=k===s-1?z:plus(z,copy(C[pos])); // vertical neighbor
   }
   C=next;
  }
  if(mode==="shared")C=C.map(x=>lin(x,D));
  const broadcast=r*s*(t-1)+s*t*(r-1),reduce=r*t*(s-1);
  if(count.hops!==depth*(broadcast+reduce))throw Error("hops");
  return {C,count};
 }
 let rows=[],checks=0,executions=0;
 for(let [r,s,t] of [[1,1,1],[1,2,1],[2,1,2],[2,2,2],[2,3,4],[3,5,2],[5,3,7],[4,4,4],[8,8,8],[12,12,12],[16,16,16],[24,24,24]]){
  let counts={},seed=20261126,rand=p=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%p;};
  for(let p of [2,7,101,65521])for(let trial=0;trial<5;trial++){
   let A=rg(r*s).map(()=>rg(4).map(()=>rand(p))),B=rg(s*t).map(()=>rg(4).map(()=>rand(p)));
   let ref=rg(r*t).map(pos=>rg(4).map(o=>{let i=Math.floor(pos/t),j=pos%t;return mod(rg(s).reduce((v,k)=>v+rg(2).reduce((z,q)=>mod(z+A[i*s+k][2*(o>>1)+q]*B[k*t+j][2*q+(o&1)],p),0),0),p);}));
   for(let mode of ["direct","independent","shared"]){let out=execute(A,B,r,s,t,p,mode);if(out.C.some((v,i)=>v.some((x,j)=>x!==ref[i][j])))throw Error("reference");checks+=4*r*t;executions++;counts[mode]=out.count;}
  }
  // Exact counts: every mode uses same geometry and local scalar-hop model.
  let cross=[];
  for(let w of [1,4,16])for(let h of [0,0.25,1,4]){
    let c=Object.fromEntries(Object.entries(counts).map(([mode,v])=>[mode,w*v.mul+v.add+h*v.hops]));
    cross.push({w,h,best:Object.keys(c).reduce((a,b)=>c[a]<=c[b]?a:b),costs:c});
  }
  rows.push({r,s,t,counts,cross});
 }
 return {rows,checks,executions};
}
console.log(JSON.stringify(run(),null,2));
