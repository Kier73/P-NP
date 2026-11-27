// PACK-004B: moment-filtered pole cancellation, exact coefficient basis sweep.
// Run: node experiments/pack004_moment_filtration.js
// For an exact scalar same-left model with D E = I and H_r = D diag(s^r) E,
// m is safe for all inputs iff every off-diagonal H_r vanishes for
// 1 <= r <= floor((w-1)/m). Necessity: at target i, block j=0,
// choose A(z)=(z-x_i)^r and B'_k(z)=epsilon^-mr (z-x_k)^mr.
// Sufficiency: diagonal terms retain B_i at its own node; off-diagonal
// terms start at order mr-h>0 for h<=w-1.
// Fixture uses finite difference weights to force first r0-1 moments to zero.
// Costs r0 extra source slots, so this is an algebraic test, not a rank gain.
// Repeated shifts across distinct source coordinates are permitted here;
// actual Pass inner-layer encoding and source symmetries remain to be checked.
function run(){
  const mod=(x,p)=>((x%p)+p)%p;
  const choose=(n,k)=>{let v=1;for(let i=1;i<=k;i++)v=v*(n-i+1)/i;return v};
  const mul=(a,b,p)=>{let c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=mod(c[i+j]+a[i]*b[j],p);return c};
  const power=(a,n,p)=>{let b=[1];while(n--)b=mul(a,b,p);return b};
  function fixture(w,r0,p){
    const n=w+r0;
    const E=Array.from({length:n},(_,b)=>Array.from({length:w},(_,k)=>+(k===(b<w?b:0))));
    const D=Array.from({length:w},(_,i)=>Array.from({length:n},(_,b)=>+(i===b)));
    const s=Array.from({length:n},(_,b)=>b<w?b:b-w+1);
    for(let l=0;l<=r0;l++)D[1][l===0?0:w+l-1]=mod((-1)**(r0-l)*choose(r0,l),p);
    return {E,D,s};
  }
  function inspect(w,r0,p,m){
    const {E,D,s}=fixture(w,r0,p),n=s.length;
    const H=Array.from({length:w},(_,r)=>Array.from({length:w},(_,i)=>Array.from({length:w},(_,k)=>mod(s.reduce((v,sb,b)=>v+D[i][b]*E[b][k]*power([sb],r,p)[0],0),p))));
    if(H[0].some((row,i)=>row.some((v,k)=>v!==+(i===k))))throw Error("not a left inverse");
    const lead=H.findIndex((M,r)=>r>0&&M.some((row,i)=>row.some((v,k)=>i!==k&&v!==0)));
    if(lead!==r0)throw Error("wrong leading moment");
    let cases=0,wrong=0,poles=0;
    for(let a=0;a<w;a++)for(let k=0;k<w;k++)for(let h=0;h<w;h++)for(let i=0;i<w;i++)for(let j=0;j<w;j++){
      let x=i+1,Q=power([x-k-1,j],h,p),out=Array(m*a+a+h+1).fill(0);
      for(let r=0;r<=a;r++){
        const weight=mod(choose(a,r)*H[r][i][k],p);if(!weight)continue;
        const P=mul(power([x,j],a-r,p),Q,p);
        for(let t=0;t<P.length;t++)out[t+m*r]=mod(out[t+m*r]+weight*P[t],p);
      }
      const expected=i===k?mod(power([x],a,p)[0]*power([j],h,p)[0],p):0;
      cases++;wrong+=+(out[h]!==expected);poles+=+out.slice(0,h).some(Boolean);
    }
    const safe=m*r0>w-1;
    if(safe?(wrong||poles):!(wrong||poles))throw Error(JSON.stringify({w,r0,p,m,wrong,poles}));
    return {w,r0,p,m,safe,cases,wrong,poles,source_slots:n};
  }
  const rows=[];
  for(const p of [17,47])for(let w=3;w<=6;w++)for(let r=1;r<w;r++){
    const m=Math.floor((w-1)/r)+1;
    rows.push(inspect(w,r,p,m-1),inspect(w,r,p,m));
  }
  return rows;
}
console.log(JSON.stringify(run(),null,2));
