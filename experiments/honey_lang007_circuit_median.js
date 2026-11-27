// HONEY-LANG-007: exact arbitrary-matrix circuit median benchmark.
// Run: node experiments/honey_lang007_circuit_median.js
// For a+b+c=0, group slices A,B,C may all receive X. Invariant pair
// differences give lower bound ceil((rank(A+B)+rank(A+C)+rank(B+C))/2).
// Translate C to zero and enumerate all binary X for exact optimum.
// Exhaustive 2x2 differences and starting shifts; sampled 3x3/4x4
// differences and one shift each. Detect rank-one local minima and
// rank-two escapes. This concerns abstract circuit slices, not a
// new dense matrix multiplication rank. No timing claim.
function run(){
 const rg=n=>Array.from({length:n},(_,i)=>i);
 function rank(mask,n){let a=rg(n).map(i=>(mask>>(i*n))&((1<<n)-1)),r=0;for(let j=0;j<n;j++){let k=r;while(k<n&&!(a[k]>>j&1))k++;if(k===n)continue;[a[r],a[k]]=[a[k],a[r]];for(let i=r+1;i<n;i++)if(a[i]>>j&1)a[i]^=a[r];r++;}return r;}
 let rows=[],examples=[],seed=1973,rand=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n;};
 for(let n of [2,3,4]){
  let N=1<<(n*n),R=Uint8Array.from(rg(N),x=>rank(x,n)),one=rg(N).filter(x=>R[x]===1);
  let pairs=n===2?rg(N).flatMap(a=>rg(N).map(b=>[a,b])):rg(n===3?4096:256).map(()=>[rand(N),rand(N)]);
  let stats={n,pairs:pairs.length,exactUpdates:0,boundTight:0,gap:{},startOptimal:0,oneStepImproves:0,localTraps:0,rankTwoEscapes:0,globalImprovement:0};
  for(let [a,b] of pairs){
   // Translate third slice to zero. Any original triple has this form
   // under common addition. Exact optimum independent of translation.
   let lower=Math.ceil((R[a]+R[b]+R[a^b])/2),best=Infinity,arg=0;
   for(let x=0;x<N;x++){let c=R[a^x]+R[b^x]+R[x];if(c<best){best=c;arg=x;}}stats.exactUpdates+=N;
   if(best<lower)throw Error("lower bound");
   stats.boundTight+=+(best===lower);stats.gap[best-lower]=(stats.gap[best-lower]||0)+1;
   // A starting common shift is sampled independently of the normalized
   // differences. All 16 shifts tested for the complete 2x2 dataset.
   for(let s of n===2?rg(N):[rand(N)]){
    let c=R[a^s]+R[b^s]+R[s],single=Math.min(c,...one.map(x=>R[a^s^x]+R[b^s^x]+R[s^x]));
    stats.startOptimal+=+(c===best);stats.globalImprovement+=+(c>best);stats.oneStepImproves+=+(single<c);
    if(single===c&&c>best){stats.localTraps++;let escape=false;
     for(let x=0;x<N;x++)if(R[x]===2&&R[a^s^x]+R[b^s^x]+R[s^x]<c){escape=true;break;}
     stats.rankTwoEscapes+=+escape;
     if(examples.length<6)examples.push({n,A:a^s,B:b^s,C:s,start:c,best,lower,optimalUpdate:arg^s,updateRank:R[arg^s],rankTwoEscape:escape});
    }
   }
  }rows.push(stats);
 }
 return {rows,examples};
}
console.log(JSON.stringify(run(),null,2));
