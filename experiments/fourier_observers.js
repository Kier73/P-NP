// Exact finite Fourier rank-class experiment. Run: node experiments/fourier_observers.js
// No third-party dependencies. All integer products stay below 2^53 for dimensions <= 4.
const experiment = function experiment() {
  function assert(ok, message) { if (!ok) throw Error(message); }
  function rank(x,n) {
    const rows=Array.from({length:n},(_,i)=>(x>>>(i*n))&((1<<n)-1));
    let r=0;
    for(let j=0;j<n;j++){
      let k=r; while(k<n && !(rows[k]&(1<<j)))k++;
      if(k===n)continue;
      [rows[k],rows[r]]=[rows[r],rows[k]];
      for(let i=r+1;i<n;i++)if(rows[i]&(1<<j))rows[i]^=rows[r];
      r++;
    }
    return r;
  }
  function parity(x){let p=0;while(x){p^=1;x&=x-1;}return p;}
  function fwht(a){for(let h=1;h<a.length;h*=2)for(let i=0;i<a.length;i+=2*h)for(let j=0;j<h;j++){const u=a[i+j],v=a[i+j+h];a[i+j]=u+v;a[i+j+h]=u-v;}return a;}
  function frac(a,b){assert(b>0,"zero denominator");let x=a,y=b;while(y){[x,y]=[y,x%y];}return `${a/x}/${b/x}`;}
  const results=[];
  for(const n of [2,3,4]){
    const N=2**(n*n), ranks=Uint8Array.from({length:N},(_,i)=>rank(i,n)), counts=Array(n+1).fill(0);
    for(const r of ranks)counts[r]++;
    const spec=Array.from({length:n},(_,i)=>fwht(Int32Array.from(ranks,r=>+(r===i+1))));
    const profiles=new Map(), max=Array.from({length:n},()=>({a:0,b:1})); let negativeTypeWitness=null;
    for(let b=1;b<N;b++){
      const odd=spec.map((s,i)=>(counts[i+1]-s[b])/2);
      assert(odd.every((x,i)=>Number.isInteger(x)&&x>=0&&x<=counts[i+1]),"invalid count");
      assert(odd[0]>0,"nontrivial character has zero rank-one energy");
      if(n<=3)for(let r=1;r<=n;r++){
        let oracle=0;for(let w=0;w<N;w++)if(ranks[w]===r&&parity(b&w))oracle++;
        assert(oracle===odd[r-1],"direct parity oracle disagrees");
      }
      const k=ranks[b];
      if(profiles.has(k))assert(profiles.get(k).odd.every((x,i)=>x===odd[i]),"rank symmetry fails");
      else profiles.set(k,{rank:k,odd,characters:counts[k]});
      for(let i=0;i<n;i++){
        const a=odd[i]*counts[1],den=odd[0]*counts[i+1];
        if(a*max[i].b>max[i].a*den)max[i]={a,b:den};
      }
      const eigen=spec.reduce((s,a,i)=>s+(i+1)*a[b],0);
      if(eigen>0 && !negativeTypeWitness)negativeTypeWitness={b,rank:k,eigen,quadraticForm:N*eigen};
    }
    for(let i=0;i<n;i++){
      const r=i+1,{a,b}=max[i];
      assert(a*2**(r-1)===b*(2**r-1),"rank-one extremal conjecture failed in tested dimension");
      const p=profiles.get(1).odd;
      assert(p[i]*counts[1]*2**(r-1)===p[0]*counts[r]*(2**r-1),"rank-one formula failed");
    }
    assert(negativeTypeWitness!==null,"no negative type obstruction");
    results.push({dimension:n,matrices:N,nontrivialObservers:N-1,rankCounts:counts,profiles:[...profiles.values()].sort((a,b)=>a.rank-b.rank),maxEnergyRatios:max.map(({a,b})=>frac(a,b)),optimalHilbertDistortionSquared:frac(n*2**(n-1),2**n-1),negativeTypeWitness,directParityOracle:n<=3});
  }
  return results;
};
console.log(JSON.stringify(experiment(), null, 2));
