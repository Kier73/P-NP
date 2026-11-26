// HEX-001: exact Fourier/Weyl translation of matrix multiplication onto a
// periodic triangular (hexagonal-neighbor) lattice, over finite fields.
// Standard twisted group algebra construction, not an exponent improvement.
// R(p,q)=(-q,p+q) preserves oriented area and has order 6; swap(p,q)
// reverses area and is an anti-automorphism. Requires odd n, a primitive
// n-th root of unity, and invertible n in the field. Naive twist is O(n^4).
// Run: node experiments/hex001_twisted_lattice.js
function run(){
 const cases=[[3,7,2],[5,11,3],[7,29,16],[9,19,4]],range=n=>Array.from({length:n},(_,i)=>i);
 const results=[];
 for(const [n,P,z] of cases){
  const mod=(x,m=P)=>((x%m)+m)%m, half=(n+1)/2, pow=(a,b)=>{let v=1;while(b--)v=mod(v*a);return v},phase=k=>pow(z,mod(k,n));
  if(phase(n)!==1||pow(z,n)!==1||range(n-1).some(i=>pow(z,i+1)===1))throw Error("root");
  const invN=pow(n,P-2),zero=()=>range(n*n).map(()=>0),ix=(p,q)=>mod(p,n)*n+mod(q,n);
  const enc=A=>range(n*n).map(i=>{let p=Math.floor(i/n),q=i%n;return mod(invN*range(n).reduce((s,j)=>s+A[ix(j+p,j)]*phase(-q*(j+half*p)),0));});
  const dec=f=>range(n*n).map(i=>{let a=Math.floor(i/n),b=i%n,p=mod(a-b,n);return mod(range(n).reduce((s,q)=>s+f[ix(p,q)]*phase(q*(b+half*p)),0));});
  function conv(f,g,twisted=true){let h=zero();for(let p=0;p<n;p++)for(let q=0;q<n;q++)if(f[ix(p,q)])for(let r=0;r<n;r++)for(let s=0;s<n;s++)if(g[ix(r,s)]){let i=ix(p+r,q+s);h[i]=mod(h[i]+f[ix(p,q)]*g[ix(r,s)]*(twisted?phase(half*(q*r-p*s)):1));}return h;}
  const mul=(A,B)=>range(n*n).map(i=>mod(range(n).reduce((s,k)=>s+A[ix(Math.floor(i/n),k)]*B[ix(k,i%n)],0)));
  const rot=f=>{let h=zero();for(let p=0;p<n;p++)for(let q=0;q<n;q++)h[ix(-q,p+q)]=f[ix(p,q)];return h;};
  const refl=f=>{let h=zero();for(let p=0;p<n;p++)for(let q=0;q<n;q++)h[ix(q,p)]=f[ix(p,q)];return h;};
  const eq=(a,b)=>a.every((v,i)=>v===b[i]),unit=i=>range(n*n).map(j=>+(i===j));
  const basis=range(n*n).map(i=>enc(unit(i)));let matrixUnitPairs=0,rotationPairs=0,reflectionPairs=0;
  for(let i=0;i<n*n;i++){
   if(!eq(dec(basis[i]),unit(i)))throw Error("roundtrip");
   for(let j=0;j<n*n;j++){
    let h=conv(basis[i],basis[j]);
    let expected=i%n===Math.floor(j/n)?basis[ix(Math.floor(i/n),j%n)]:zero();
    if(!eq(h,expected))throw Error("multiply");matrixUnitPairs++;
    // Weyl-basis unit products check geometry independently.
    let f=unit(i),g=unit(j),k=conv(f,g);
    if(!eq(rot(k),conv(rot(f),rot(g))))throw Error("rotation");rotationPairs++;
    if(!eq(refl(k),conv(refl(g),refl(f))))throw Error("reflection");reflectionPairs++;
   }
  }
  let seed=12345,rand=()=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed%P;},ordinaryFails=0;
  for(let k=0;k<30;k++){let A=range(n*n).map(rand),B=range(n*n).map(rand),f=enc(A),g=enc(B),h=conv(f,g);if(!eq(dec(h),mul(A,B)))throw Error("dense");if(!eq(dec(conv(f,g,false)),mul(A,B)))ordinaryFails++;let rot6=f;for(let r=0;r<6;r++)rot6=rot(rot6);if(!eq(rot6,f))throw Error("order");}
  results.push({n,field:P,root:z,matrixUnitPairs,rotationPairs,reflectionPairs,dense:30,ordinaryFails});
 }
 return results;
}
console.log(JSON.stringify(run(),null,2));
