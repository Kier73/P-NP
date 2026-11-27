// PACK-004: decoder-compatible composition, exact finite-field coefficient test.
// Run: node experiments/pack004_decoder_compatible.js
// Scope: scalar same-left model with invertible right-coordinate mixing E.
// A(z)=z^a, B'_k(z)=epsilon^-h (z-x_k)^h. Test all input monomial pairs,
// every cluster i and block j, in GF(p). Gauge alignment replaces E^-1 diag(A) E
// by diag(A); in the scalar model arbitrary right basis changes commute with
// scalar multiplication. This is NOT a test of Pass's actual T_d or cube tensor.
// depth counts coherent left translations, not composed independent-left layers.
// m=w is the conservative pole bound. m=1 aligned is exact at constant term.
// No scalar multiplication rank or exponent improvement is established.
function run() {
  const mod=(x,p)=>((x%p)+p)%p;
  const mul=(a,b,p)=>{const c=Array(a.length+b.length-1).fill(0); for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=mod(c[i+j]+a[i]*b[j],p);return c};
  const pow=(a,n,p)=>{let b=[1];for(let i=0;i<n;i++)b=mul(b,a,p);return b};
  const makeE=(w,p)=>Array.from({length:w},(_,i)=>Array.from({length:w},(_,j)=>i===j?1:i<j?1+(i+2*j)%(p-1):0));
  const inv=(E,p)=>{let w=E.length;let D=Array.from({length:w},(_,i)=>Array.from({length:w},(_,j)=>+(i===j)));for(let i=w-1;i>=0;i--)for(let j=i+1;j<w;j++)for(let k=0;k<w;k++)D[i][k]=mod(D[i][k]-E[i][j]*D[j][k],p);return D};
  function trial(p,w,m,aligned,depth=1) {
    const E=makeE(w,p),D=inv(E,p);let cases=0,poles=0,bad=0,maxDegree=0,example=null;
    for(let a=0;a<w;a++)for(let k=0;k<w;k++)for(let h=0;h<w;h++)for(let i=0;i<w;i++)for(let j=0;j<w;j++){
      let x=i+1, xk=k+1, Q=pow([x-xk,j],h,p);
      let poly=Array(m*a+a+h+1).fill(0);
      for(let b=0;b<w;b++){
        let weight=aligned?+(i===b&&b===k):mod(D[i][b]*E[b][k],p);if(!weight)continue;
        let s=Array(m+1).fill(0);s[0]=x;s[1]=j;
        // Multiple coherent left translations, not a full recursive packing.
        for(let layer=0;layer<depth;layer++)s[m]=mod(s[m]+(b+layer)%w,p);
        const T=mul(pow(s,a,p),Q,p);
        for(let n=0;n<T.length;n++)poly[n]=mod(poly[n]+weight*T[n],p);
      }
      let expected=i===k?mod(x**a*j**h,p):0;
      let pole=poly.slice(0,h).some(Boolean),wrong=poly[h]!==expected;
      cases++;poles+=+pole;bad+=+wrong;
      for(let n=h;n<poly.length;n++)if(poly[n])maxDegree=Math.max(maxDegree,n-h);
      if((pole||wrong)&&!example)example={a,k,h,i,j,expected,constant:poly[h],negative:poly.slice(0,h)};
    }
    return {p,w,m,aligned,depth,cases,poles,bad,maxDegree,example};
  }
  let rows=[];
  for(const [p,w] of [[3,2],[5,3],[7,4],[11,5],[47,5]]) {
    for(const [m,aligned,depth] of [[1,false,1],[w-1,false,1],[w,false,1],[1,true,1],[1,true,2],[1,true,4],[1,true,8]])rows.push(trial(p,w,m,aligned,depth));
  }
  for(const r of rows) {
    if(r.aligned||r.m>=r.w) {if(r.poles||r.bad)throw Error(JSON.stringify(r));}
    else if(!r.poles&&!r.bad)throw Error("negative control unexpectedly passed");
  }
  return rows;
}
console.log(JSON.stringify(run(),null,2));
