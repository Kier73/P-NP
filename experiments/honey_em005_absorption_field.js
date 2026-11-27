// HONEY-EM-005: finite-horizon absorption field on GF(2) flip graph.
// Run: node experiments/honey_em005_absorption_field.js
// All policies greedily take any indexed immediate reduction; otherwise
// compare rank-only, q1 susceptibility and sampled q2 (3 branches per
// candidate) at equal 1800 actual flip calls per run. 32 seeds, 5 tasks.
// All policies count field scans; equal flip counts not equal runtime.
// q2 sample is an estimate, not a certificate. Exact q2 on sampled
// states is checked against q1 and partial-expansion lower/upper bounds.
// Every new best and final tensor coefficient verified independently.
// Embedded 2x2 Strassen warm start for 3x3 uses known identity.
// No best-known rank or electromagnetic simulation claim.
// Flip graph: https://arxiv.org/abs/2212.01175
function run(){
 const rg=n=>Array.from({length:n},(_,i)=>i);
 function norm(S){S=S.filter(a=>a.every(Boolean));outer:while(true){for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++){let a=S[i],b=S[j],d=0,k=-1;for(let l=0;l<3;l++)if(a[l]!==b[l]){d++;k=l;}if(d<=1){let c=a.slice();if(d)c[k]^=b[k];else c[0]=0;S.splice(j,1);if(c.every(Boolean))S[i]=c;else S.splice(i,1);continue outer;}}return S;}}
 function moves(S){let M=[];for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++)for(let k=0;k<3;k++)if(S[i][k]===S[j][k])M.push([i,j,k],[j,i,k]);return M;}
 function changed(S,[i,j,k]){let l=(k+1)%3,h=(k+2)%3,a=S[i].slice(),b=S[j].slice();a[l]^=b[l];b[h]^=a[h];return [a,b];}
 function flip(S,m){let T=S.slice(),[a,b]=changed(S,m);T[m[0]]=a;T[m[1]]=b;return norm(T);}
 function field(S,work){
  let M=moves(S),hits=[],indexes=[new Map(),new Map(),new Map()];
  const key=(a,k)=>a[(k+1)%3]*1024+a[(k+2)%3];
  for(let i=0;i<S.length;i++)for(let k=0;k<3;k++){let h=key(S[i],k),v=indexes[k].get(h)||[];v.push(i);indexes[k].set(h,v);}
  for(let m of M){let [i,j]=m,[a,b]=changed(S,m);if([a,b].some(x=>!x.every(Boolean)||indexes.some((map,l)=>(map.get(key(x,l))||[]).some(q=>q!==i&&q!==j))))hits.push(m);}
  work.fields++;work.scanned+=M.length;
  return {M,hits,q:M.length?hits.length/M.length:0};
 }
 function verify(S,dims,initial){
  let T=new Uint8Array(dims.reduce((s,x)=>s*x,1));
  for(let [a,b,c] of [...S,...initial])for(let i=0;i<dims[0];i++)if(a>>i&1)for(let j=0;j<dims[1];j++)if(b>>j&1)for(let k=0;k<dims[2];k++)if(c>>k&1)T[(i*dims[1]+j)*dims[2]+k]^=1;
  if(T.some(Boolean))throw Error("coefficient");
 }
 function fixture(m,k,n,seeded){
  let naive=[];for(let i=0;i<m;i++)for(let j=0;j<n;j++)for(let t=0;t<k;t++)naive.push([1<<(i*k+t),1<<(t*n+j),1<<(i*n+j)]);
  if(!seeded)return {naive,initial:naive};
  const U=[9,12,1,8,3,5,10],V=[9,1,10,5,8,3,12],D=[9,12,10,5,3,8,1];
  const embed=(v,stride)=>rg(4).reduce((s,i)=>s|((v>>i&1)<<((i>>1)*stride+(i&1))),0);
  let initial=naive.filter(([a,b,c])=>{let x=31-Math.clz32(a),y=31-Math.clz32(b);return !(Math.floor(x/k)<2&&x%k<2&&y%n<2);});
  initial.push(...U.map((u,i)=>[embed(u,k),embed(V[i],n),embed(D[i],n)]));
  return {naive,initial};
 }
 let rows=[],audits=0,intervalChecks=0,exactTwo=[];
 const budget=1800;
 for(let [name,m,k,n,seeded] of [["2x2",2,2,2,false],["2x2x3",2,2,3,false],["2x3x3",2,3,3,false],["3x3",3,3,3,false],["3x3 embedded seven-cell",3,3,3,true]]){
  const dims=[m*k,k*n,m*n],{naive,initial}=fixture(m,k,n,seeded);verify(initial,dims,naive);
  // Validate finite-horizon field and exact bounds on a sample of
  // nonterminal states. Partial expansion contributes a known lower
  // bound and at most 1 per unexpanded transition.
  let sample=initial;
  for(let j=0;j<16;j++){
   let w={fields:0,scanned:0},f=field(sample,w),R=sample.length;
   if(!f.M.length){sample=initial;continue;}
   let values=f.M.map(m=>{let C=flip(sample,m);return C.length<R?1:field(C,w).q;});
   let q2=values.reduce((s,x)=>s+x,0)/values.length;
   let cut=Math.floor(values.length/3),lo=values.slice(0,cut).reduce((s,x)=>s+x,0)/values.length,hi=lo+(values.length-cut)/values.length;
   if(q2+1e-12<f.q||q2<lo-1e-12||q2>hi+1e-12||q2>1+1e-12)throw Error("field");
   let actual=f.M.filter(m=>flip(sample,m).length<R).length;
   if(actual!==f.hits.length)throw Error("susceptibility");
   intervalChecks++;exactTwo.push({name,q1:f.q,q2,lo,hi});
   sample=flip(sample,f.M[(j*7+3)%f.M.length]);
  }
  let results=[];
  for(let seed=1;seed<=32;seed++)for(let policy of ["rank","susceptibility","diffusion"]){
   let state=Math.imul(seed,0x9e3779b9)>>>0,rand=n=>{state^=state<<13;state^=state>>>17;state^=state<<5;return (state>>>0)%n;};
   let S=initial,best=S,first=null,evals=0,steps=0,restarts=0,w={fields:0,scanned:0};
   function evaluate(S,m){let C=flip(S,m);evals++;if(C.length<best.length){verify(C,dims,naive);audits++;best=C;if(first===null)first=evals;}return C;}
   while(evals<budget){
    let f=field(S,w);
    if(!f.M.length){S=initial;f=field(S,w);restarts++;if(!f.M.length)break;}
    // All policies greedily realize a certified immediate rank reduction.
    if(f.hits.length){S=evaluate(S,f.hits[rand(f.hits.length)]);steps++;continue;}
    let pool=[];
    for(let i=0;i<4&&evals<budget;i++){
     let C=evaluate(S,f.M[rand(f.M.length)]),g=field(C,w);
     pool.push({C,g,value:g.q});
    }
    if(policy==="diffusion"){
     for(let x of pool){
      // Estimate q_2 of each candidate by three uniform next moves.
      // Immediate absorbing boundary = 1; otherwise use exact q_1.
      let vals=[];
      for(let j=0;j<3&&evals<budget&&x.g.M.length;j++){
       let C=evaluate(x.C,x.g.M[rand(x.g.M.length)]),g=field(C,w);
       vals.push(C.length<x.C.length?1:g.q);
       if(C.length<S.length){x.C=C;x.g=g;x.value=1;break;}
      }
      if(vals.length&&x.C.length===S.length)x.value=vals.reduce((s,x)=>s+x,0)/vals.length;
     }
    }
    let min=Math.min(...pool.map(x=>x.C.length)),eligible=pool.filter(x=>x.C.length===min),pick=eligible[0],escape=rand(4)===0;
    if(policy!=="rank"&&!escape)for(let x of eligible)if(x.value>pick.value)pick=x;
    S=pick.C;steps++;
   }
   verify(best,dims,naive);audits++;results.push({seed,policy,rank:best.length,first,evals,steps,restarts,...w,certificate:best});
  }
  let stats={};
  for(let policy of ["rank","susceptibility","diffusion"]){let R=results.filter(x=>x.policy===policy),hist={};for(let x of R)hist[x.rank]=(hist[x.rank]||0)+1;
   let b=R.reduce((a,b)=>a.rank<=b.rank?a:b);stats[policy]={best:b.rank,mean:R.reduce((s,x)=>s+x.rank,0)/R.length,improved:R.filter(x=>x.rank<initial.length).length,hist,evals:R.reduce((s,x)=>s+x.evals,0),fields:R.reduce((s,x)=>s+x.fields,0),scanned:R.reduce((s,x)=>s+x.scanned,0),meanFirst:R.filter(x=>x.first!==null).reduce((s,x)=>s+x.first,0)/(R.filter(x=>x.first!==null).length||1),certificate:b.certificate};}
  rows.push({name,initial:initial.length,stats});
 }
 return {rows,audits,intervalChecks,exactTwo};
}
console.log(JSON.stringify(run(),null,2));
