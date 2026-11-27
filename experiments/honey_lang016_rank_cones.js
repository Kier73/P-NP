// HONEY-LANG-016: rank metric cone pruning, exhaustive canonical leaf fields.
// GF(2), n=2,3; pair of centers normalized to 0 and diag(I_r,0).
// A site with a strictly lower-cost rank-one neighbor is dominated by
// that neighbor's cone by triangle inequality. Repeated descent gives
// exact lower envelope on remaining sites, with argmin reconstruction.
// Test geodesic-only sites and pair-rank signatures as negative controls.
function run(){
 const rg=n=>Array.from({length:n},(_,i)=>i);
 function rank(x,n){let a=rg(n).map(i=>(x>>>(i*n))&((1<<n)-1)),r=0;for(let j=0;j<n;j++){let k=r;while(k<n&&!(a[k]>>j&1))k++;if(k===n)continue;[a[r],a[k]]=[a[k],a[r]];for(let i=r+1;i<n;i++)if(a[i]>>j&1)a[i]^=a[r];r++;}return r;}
 let rows=[],counterexamples=[];
 for(let n of [2,3]){
  let N=2**(n*n),R=Uint8Array.from(rg(N),x=>rank(x,n)),one=rg(N).filter(x=>R[x]===1),stats={n,fields:0,queries:0,fullSites:0,retainedSites:0,intervalSites:0,intervalFailures:0,localFailures:0,rankSignatureFailures:0,maxGap:0,checks:0};
  // Simultaneous left/right changes of basis reduce any pair of
  // centers to (0, diag(I_r,0)); use one canonical pair per rank.
  for(let r=0;r<=n;r++){
   let B=rg(r).reduce((s,i)=>s|(1<<(i*n+i)),0),f=rg(N).map(x=>R[x]+R[x^B]);
   let sites=rg(N).filter(x=>!one.some(z=>f[x^z]<f[x])),interval=rg(N).filter(x=>f[x]===r);
   let sig=new Map(),bad=0,ifail=0;
   for(let y=0;y<N;y++){
    let exact=Infinity,local=Infinity,geo=Infinity;
    for(let x=0;x<N;x++)exact=Math.min(exact,f[x]+R[x^y]);
    for(let x of sites)local=Math.min(local,f[x]+R[x^y]);
    for(let x of interval)geo=Math.min(geo,r+R[x^y]);
    if(exact!==local)throw Error("local cone theorem");
    if(geo!==exact){ifail++;if(counterexamples.length<5)counterexamples.push({n,r,B,y,exact,geo});}
    let k=[R[y],R[y^B]].join(",");
    if(sig.has(k)&&sig.get(k)!==exact)bad++;else sig.set(k,exact);
    stats.maxGap=Math.max(stats.maxGap,exact-Math.ceil((r+R[y]+R[y^B])/2));
    stats.checks++;stats.queries++;
   }
   stats.fields++;stats.fullSites+=N;stats.retainedSites+=sites.length;stats.intervalSites+=interval.length;stats.intervalFailures+=ifail;stats.rankSignatureFailures+=bad;
   rows.push({n,r,sites:sites.length,interval:interval.length,queries:N,intervalFailures:ifail,signatureFailures:bad});
  }
 }
 return {rows,counterexamples};
}
console.log(JSON.stringify(run(),null,2));
