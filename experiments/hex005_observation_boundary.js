// HEX-005: intention-compiled observations of arbitrary dense matrix products.
// Run: node experiments/hex005_observation_boundary.js
// For each of three hexagonal axes, Fourier projectors P_l have rank 1.
// Query y=tr(P_l AB) by (v^T A)(B u) with P_l=u v^T, costing n
// variable-variable products; linear transforms and additions separate.
// All n observations along an axis recover its Weyl coefficients by DFT.
// Three axes span 3n-2 independent observations; the kernel dimension
// n^2-3n+2 is the exact affine solution-fiber dimension. A non-axis Weyl
// element supplies an explicit invisible perturbation, not a full product.
// Negative controls change a requested value and are rejected against
// direct reference multiplication. This is a deterministic reference
// test, not a cheap proof of an untrusted product. Arbitrary dense A,B.
// Single observer tr(P AB) has exact bilinear rank n rank(P).
function run(){
 const rg=n=>Array.from({length:n},(_,i)=>i),results=[];
 for(const [n,p] of [[5,31],[7,43],[11,67],[17,103],[31,373]]){
  const mod=(x,m=p)=>(x%m+m)%m,pow=(a,k)=>{k=mod(k,p-1);let v=1;while(k){if(k&1)v=mod(v*a);a=mod(a*a);k>>=1;}return v;};
  let z=2;while(pow(z,n)!==1)z++;const ph=k=>pow(z,mod(k,n)),half=(n+1)/2,ni=pow(n,-1);
  const M=(f)=>rg(n).map(i=>rg(n).map(j=>mod(f(i,j)))),mm=(A,B)=>A.map(r=>rg(B[0].length).map(j=>mod(r.reduce((s,x,k)=>s+x*B[k][j],0))));
  const eq=(A,B)=>A.every((r,i)=>r.every((x,j)=>x===B[i][j]));
  const W=(a,b)=>M((i,j)=>i===mod(j+a,n)?ph(b*j+half*a*b):0);
  const tr=(A,B)=>mod(A.reduce((s,row,i)=>s+row.reduce((v,x,j)=>v+x*B[j][i],0),0));
  function rank(A){let a=A.map(r=>r.slice()),r=0;for(let j=0;j<a[0].length&&r<a.length;j++){let k=r;while(k<a.length&&!a[k][j])k++;if(k===a.length)continue;[a[r],a[k]]=[a[k],a[r]];let q=pow(a[r][j],-1);a[r]=a[r].map(x=>mod(x*q));for(let i=r+1;i<a.length;i++){let x=a[i][j];if(x)a[i]=a[i].map((v,k)=>mod(v-x*a[r][k]));}r++;}return r;}
  function factor(P){
    let i=P.findIndex(r=>r.some(Boolean)),j=P[i].findIndex(Boolean),u=P.map(r=>r[j]),v=P[i].map(x=>mod(x*pow(P[i][j],-1)));
    if(!eq(P,M((i,j)=>u[i]*v[j])))throw Error("rank one");
    return {u,v};
  }
  const dirs=[[1,0],[0,1],[-1,1]],sets=dirs.map(([a,b])=>rg(n).map(l=>{
    let terms=rg(n).map(t=>W(t*a,t*b));
    return M((i,j)=>ni*terms.reduce((s,T,t)=>s+ph(-l*t)*T[i][j],0));
  }));
  let checks=0;
  for(const P of sets){for(let l=0;l<n;l++){if(rank(P[l])!==1||!eq(mm(P[l],P[l]),P[l]))throw Error("projector");for(let k=0;k<n;k++)if(l!==k&&mm(P[l],P[k]).some(r=>r.some(Boolean)))throw Error("orthogonal");checks++;}}
  const observationRank=rank(sets.flat().map(P=>P.flat()));
  if(observationRank!==3*n-2)throw Error("boundary rank");
  let seed=20261126,rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%p;};
  let denseTrials=12,observations=0,reconstructions=0,negativeControls=0,blindChecks=0;
  // A nonzero Weyl element outside the three axes is invisible to all line projectors.
  const blind=W(1,1);
  if(sets.flat().some(P=>tr(P,blind)!==0))throw Error("blind direction");
  for(let trial=0;trial<denseTrials;trial++){
    const A=M(rand),B=M(rand),C=mm(A,B),Cbad=C.map((r,i)=>r.map((v,j)=>mod(v+blind[i][j])));
    if(eq(C,Cbad))throw Error("blind not distinct");
    for(let d=0;d<3;d++){
      const ys=sets[d].map(P=>{
        const {u,v}=factor(P);
        const x=rg(n).map(k=>mod(v.reduce((s,x,i)=>s+x*A[i][k],0)));
        const y=rg(n).map(k=>mod(B[k].reduce((s,x,j)=>s+x*u[j],0)));
        const answer=mod(x.reduce((s,v,k)=>s+v*y[k],0));
        if(answer!==tr(P,C))throw Error("observation");observations++;
        if(answer!==tr(P,Cbad))throw Error("fiber");blindChecks++;
        if(mod(answer+1)===tr(P,C))throw Error("negative");negativeControls++;
        return answer;
      });
      const [a,b]=dirs[d];
      for(let t=0;t<n;t++){
        let ct=mod(ni*ys.reduce((s,y,l)=>s+y*ph(-l*t),0));
        if(ct!==mod(ni*tr(W(-t*a,-t*b),C)))throw Error("directional reconstruction");reconstructions++;
      }
    }
  }
  // For trace(P AB), bilinear flattening is n copies of P^T up to ordering.
  // Test actual coefficient matrices at small n; also verify full-rank Weyl observer.
  const flatRank=[];
  if(n<=7){
    for(const P of [sets[0][0],W(1,1),M((i,j)=>+(i===j&&i<2))]){
      const F=rg(n*n).map(a=>rg(n*n).map(b=>a%n===Math.floor(b/n)?P[b%n][Math.floor(a/n)]:0));
      let r=rank(P),actual=rank(F);if(actual!==n*r)throw Error("bilinear rank");flatRank.push({observerRank:r,bilinearRank:actual});
    }
  }
  results.push({n,p,z,projectors:checks,observationRank,fiberDimension:n*n-observationRank,denseTrials,observations,reconstructions,blindChecks,negativeControls,flatRank,variableProductsOne:n,variableProductsThreeAxes:3*n*n,conventional:n**3});
 }
 return results;
}
console.log(JSON.stringify(run(),null,2));
