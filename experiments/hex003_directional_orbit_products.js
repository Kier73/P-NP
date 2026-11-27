// HEX-003: three-axis rotational-character products in the Weyl algebra.
// Run: node experiments/hex003_directional_orbit_products.js
// Inputs restricted to p=0,q=0,p+q=0 and known rotational grades.
// Output unrestricted within grade g+h. Each active amplitude pair needs
// one variable-variable product; linear decoding costs are separate.
// Output flattening rank lower-bounds bilinear rank of this restricted map.
// Independent direct twisted convolution verifies each reconstructed product.
// No claim of arbitrary dense multiplication acceleration.
function run(){
 const rg=n=>Array.from({length:n},(_,i)=>i),results=[];
 for(const [n,p,eta] of [[5,31,6],[7,43,7],[11,67,30],[17,103,47],[31,373,89]]){
  const mod=(x,m=p)=>((x%m)+m)%m,pow=(a,k)=>{k=mod(k,p-1);let v=1;while(k){if(k&1)v=mod(v*a);a=mod(a*a);k>>=1;}return v;};
  let z=2;while(z<p&&pow(z,n)!==1)z++;if(z===p||pow(eta,6)!==1||pow(eta,2)===1||pow(eta,3)===1)throw Error("roots");
  const ph=k=>pow(z,mod(k,n)),ix=(a,b)=>mod(a,n)*n+mod(b,n),rot=i=>ix(-(i%n),Math.floor(i/n)+i%n),half=(n+1)/2;
  const seen=new Set(),orbits=[];
  for(let i=0;i<n*n;i++)if(!seen.has(i)){let o=[],j=i;do{o.push(j);seen.add(j);j=rot(j);}while(j!==i);orbits.push(o);}
  const axis=i=>{let a=Math.floor(i/n),b=i%n;return a===0||b===0||mod(a+b,n)===0;};
  const basis=(g,restricted)=>orbits.filter(o=>(!restricted||axis(o[0]))&&mod(g*o.length,6)===0);
  const zero=()=>Array(n*n).fill(0),eq=(a,b)=>a.every((x,i)=>x===b[i]);
  const expand=(basis,vals,g)=>{let A=zero();basis.forEach((o,i)=>o.forEach((v,k)=>A[v]=mod(vals[i]*pow(eta,-g*k))));return A;};
  function term(i,j){let a=Math.floor(i/n),b=i%n,c=Math.floor(j/n),d=j%n;return [ix(a+c,b+d),ph(half*(b*c-a*d))];}
  function direct(A,B){let C=zero();for(let i=0;i<n*n;i++)if(A[i])for(let j=0;j<n*n;j++)if(B[j]){let [k,f]=term(i,j);C[k]=mod(C[k]+A[i]*B[j]*f);}return C;}
  function rank(cols,len){let piv=new Map();for(let v of cols){v=v.slice();for(let i=0;i<len;i++){if(!v[i])continue;if(piv.has(i)){let b=piv.get(i),c=v[i];for(let k=i;k<len;k++)v[k]=mod(v[k]-c*b[k]);}else{let inv=pow(v[i],-1);for(let k=i;k<len;k++)v[k]=mod(v[k]*inv);piv.set(i,v);break;}}}return piv.size;}
  let seed=1973,rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%p;};
  const stats=[];
  for(let g=0;g<6;g++)for(let h=0;h<6;h++){
   let A=basis(g,true),B=basis(h,true),k=mod(g+h,6),C=basis(k,false),columns=[];
   for(const a of A)for(const b of B){
     let f=zero();for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++){let [v,w]=term(a[i],b[j]);f[v]=mod(f[v]+pow(eta,-g*i-h*j)*w);}
     let col=C.map(o=>f[o[0]]);if(!eq(expand(C,col,k),f))throw Error("grade reconstruction");columns.push(col);
   }
   const active=columns.filter(v=>v.some(Boolean)).length;
   for(let trial=0;trial<4;trial++){
     let a=A.map(rand),b=B.map(rand),out=Array(C.length).fill(0);
     for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++){let col=columns[i*b.length+j],x=mod(a[i]*b[j]);for(let t=0;t<C.length;t++)out[t]=mod(out[t]+x*col[t]);}
     if(!eq(expand(C,out,k),direct(expand(A,a,g),expand(B,b,h))))throw Error("product");
   }
   let r=rank(columns,C.length),same=0,opposite=0;
   if(g===h)for(let i=0;i<A.length;i++)for(let j=i+1;j<B.length;j++){let a=columns[i*B.length+j],b=columns[j*B.length+i];same+=+eq(a,b);opposite+=+eq(a,b.map(x=>mod(-x)));}
   stats.push({g,h,left:A.length,right:B.length,output:C.length,activeProducts:active,rank:r,same,opposite});
  }
  results.push({n,p,z,axisPoints:3*n-2,orbits:orbits.length,tests:144,stats});
 }
 return results;
}
console.log(JSON.stringify(run(),null,2));
