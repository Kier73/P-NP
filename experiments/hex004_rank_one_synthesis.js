// HEX-004: exact rank-one span synthesis for three-axis nonzero grades.
// Run: node experiments/hex004_rank_one_synthesis.js
// For output coefficient matrix M (rows are bilinear forms), enumerate
// projective left vectors u and solve K(u tensor v)=0 for v, where K is
// the right nullspace of M. Thus every enumerated outer product is in
// row(M). If rank-one forms span row(M), rank(M) products suffice and
// are optimal by flattening rank. Decoder coefficient reconstruction
// verifies every entry. A deficient rank-one span only rules out reaching
// the flattening bound, not decompositions with more products.
// Restricted three-axis homogeneous inputs, no dense MM exponent result.
function run(){
 const rg=n=>Array.from({length:n},(_,i)=>i),out=[];
 for(const [n,p,z,eta] of [[5,31,2,6],[7,43,4,7]]){
  const mod=(x,m=p)=>(x%m+m)%m,pow=(a,k)=>{k=mod(k,p-1);let v=1;while(k){if(k&1)v=mod(v*a);a=mod(a*a);k>>=1;}return v;},ph=k=>pow(z,mod(k,n)),half=(n+1)/2;
  const rot=([a,b])=>[mod(-b,n),mod(a+b,n)],ix=([a,b])=>a*n+b;
  let seen=new Set(),orbits=[];
  for(let i=0;i<n*n;i++)if(!seen.has(i)){let x=[Math.floor(i/n),i%n],o=[],v=x;do{o.push(v);seen.add(ix(v));v=rot(v);}while(ix(v)!==i);orbits.push(o);}
  const axes=orbits.filter(o=>o.length===6&&o[0].some(x=>x===0)||o.length===6&&mod(o[0][0]+o[0][1],n)===0);
  function elimination(width){
   let piv=new Map();
   function add(v){v=v.map(x=>mod(x));for(let i=0;i<width;i++){if(!v[i])continue;if(piv.has(i)){let b=piv.get(i),c=v[i];for(let j=i;j<width;j++)v[j]=mod(v[j]-c*b[j]);}else{let inv=pow(v[i],-1);v=v.map(x=>mod(x*inv));piv.set(i,v);return true;}}return false;}
   function kernel(){return rg(width).filter(i=>!piv.has(i)).map(j=>{let v=rg(width).map(i=>+(i===j));for(let i=width-1;i>=0;i--)if(piv.has(i)){let b=piv.get(i);v[i]=mod(-b.slice(i+1).reduce((s,x,k)=>s+x*v[i+1+k],0));}return v;});}
   return {add,kernel,piv};
  }
  const m=axes.length;
  function* projective(){for(let first=0;first<m;first++){let tail=m-first-1;for(let k=0;k<p**tail;k++)yield rg(m).map(i=>i<first?0:i===first?1:Math.floor(k/p**(i-first-1))%p);}}
  for(let g=1;g<6;g++)for(let h=1;h<6;h++){
   let grade=mod(g+h,6),dest=orbits.filter(o=>o.length===6||grade===0),cols=[];
   for(let a of axes)for(let b of axes){
    let f=Array(n*n).fill(0);
    for(let i=0;i<6;i++)for(let j=0;j<6;j++){
      let [x,y]=a[i],[r,s]=b[j],k=ix([mod(x+r,n),mod(y+s,n)]);
      f[k]=mod(f[k]+pow(eta,-g*i-h*j)*ph(half*(y*r-x*s)));
    }
    cols.push(dest.map(o=>f[ix(o[0])]));
   }
   let rows=dest.map((_,i)=>cols.map(c=>c[i])),W=elimination(m*m);rows.forEach(W.add);let r=W.piv.size,K=W.kernel(),span=elimination(m*m),factors=[];
   outer:for(let u of projective()){
    let eq=elimination(m);
    for(let k of K)eq.add(rg(m).map(j=>mod(u.reduce((s,x,i)=>s+x*k[i*m+j],0))));
    for(let v of eq.kernel()){
     let w=u.flatMap(x=>v.map(y=>mod(x*y)));
     if(K.some(k=>mod(k.reduce((s,x,i)=>s+x*w[i],0))))throw Error("rank one outside");
     if(span.add(w))factors.push({u,v,w});
     if(span.piv.size===r)break outer;
    }
   }
   if(span.piv.size===r){
    // Solve decoder by row reduction with coefficient tracking.
    let P=new Map();
    for(let i=0;i<r;i++){
     let w=factors[i].w.slice(),c=rg(r).map(j=>+(j===i));
     for(let j=0;j<m*m;j++)if(w[j]){
      if(P.has(j)){let b=P.get(j),q=w[j];w=w.map((x,k)=>mod(x-q*b.w[k]));c=c.map((x,k)=>mod(x-q*b.c[k]));}
      else {let q=pow(w[j],-1);P.set(j,{w:w.map(x=>mod(x*q)),c:c.map(x=>mod(x*q))});break;}
     }
    }
    let D=rows.map(row=>{
      let w=row.slice(),c=Array(r).fill(0);
      for(let j=0;j<m*m;j++)if(w[j]){let b=P.get(j);if(!b)throw Error("not span");let q=w[j];w=w.map((x,k)=>mod(x-q*b.w[k]));c=c.map((x,k)=>mod(x+q*b.c[k]));}
      if(!rows[0]||row.some((x,k)=>x!==mod(c.reduce((s,y,i)=>s+y*factors[i].w[k],0))))throw Error("reconstruction");
      return c;
    });
    out.push({n,p,g,h,m,rank:r,products:r,certified:true,certificate:n===5&&g===1&&h===1?{factors:factors.map(({u,v})=>({u,v})),decoder:D}:undefined});
   }else out.push({n,p,g,h,m,rank:r,rankOneSpan:span.piv.size,certified:false});
  }
 }
 return out;
}
console.log(JSON.stringify(run(),null,2));
