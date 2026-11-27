// PACK-006: mixed left-index flattenings and entangled left maps.
// Run: node experiments/pack006_left_geometry.js
// GF(2), F_{2,3} tensor M_{2,3}, four common left coefficients.
// Exhaustively enumerate GL(4,2), compute all four partial flattening ranks.
// The identity-left mixed-flattening sum is (B+S)^2. A general left
// transformation need not preserve it. This experiment measures the
// obstruction's scope; it does not find an improved packing.
// Additionally compare slice-rank histograms to two copies of target
// F_{2,2} tensor M_{2,2} (dual orientations have equal slice ranks).
// Source and combined target both have right/output dimensions 12,
// so any exact packing must have invertible E,D. Full left conciseness
// forces an invertible left map. Unequal histograms rule out 2-for-1
// in this exact GF(2) one-source setting, even with entanglement.
// Bitset ranks safe only for the stated dimensions (<=32 bits).
function run(){
 const range=n=>Array.from({length:n},(_,i)=>i);
 const rank=(rows,n)=>{let piv=Array(n).fill(0),r=0;for(let v of rows){for(let j=n-1;j>=0&&v;j--)if((v>>>j)&1){if(piv[j])v^=piv[j];else{piv[j]=v;r++;break;}}}return r;};
 // Source F_{2,b} tensor M_{2,b}. Each coefficient tuple uses i,j in {0,1}.
 function tensor(b,dual=false){
   let s=b+1,N=b*s;
   let T=range(4).map(()=>range(N).map(()=>0));
   for(let i=0;i<2;i++)for(let j=0;j<2;j++)for(let k=0;k<b;k++)for(let l=0;l<b;l++){
      let right=k*s+(l+j),out=(k+i)*b+l;
      if(dual)[right,out]=[out,right];
      T[2*i+j][out]|=1<<right;
   }
   return T;
 }
 function transform(T,G){
   return G.map(g=>T[0].map((_,i)=>T.reduce((v,R,k)=>v^(((g>>>k)&1)?R[i]:0),0)));
 }
 function flatten(T,mask){
   const N=T[0].length;
   const left=range(2).filter(j=>(mask>>j)&1),right=range(2).filter(j=>!((mask>>j)&1));
   const extract=(a,inds)=>inds.reduce((v,j,k)=>v|(((a>>>j)&1)<<k),0);
   let n=N*2**right.length, rows=Array(N*2**left.length).fill(0);
   for(let a=0;a<4;a++)for(let o=0;o<N;o++)for(let i=0;i<N;i++)if((T[a][o]>>>i)&1){
     let rr=o+N*extract(a,left),cc=i+N*extract(a,right);
     rows[rr]|=1<<cc;
   }
   // Large masks (empty) can have >32 columns; compute transpose instead.
   if(n>32){if(mask!==0)throw Error("width");return flatten(T.map(R=>range(N).map(i=>R.reduce((v,r,o)=>v|(((r>>>i)&1)<<o),0))),3);}
   return rank(rows,n);
 }
 function sliceRanks(T){let hist={};for(let x=1;x<16;x++){let r=rank(transform(T,[x])[0],T[0].length);hist[r]=(hist[r]||0)+1;}return hist;}
 const T=tensor(3),target=tensor(2);
 const ranks=G=>range(4).map(m=>flatten(transform(T,G),m));
 const I=[1,2,4,8],baseline=ranks(I),hist={},bySum={};let count=0,max=-1,best=null;
 for(let a=1;a<16;a++)for(let b=1;b<16;b++)for(let c=1;c<16;c++)for(let d=1;d<16;d++){
   const G=[a,b,c,d];if(rank(G,4)!==4)continue;
   const R=ranks(G),sum=R.reduce((a,b)=>a+b,0);count++;
   hist[R.join(",")]=(hist[R.join(",")]||0)+1;bySum[sum]=(bySum[sum]||0)+1;
   if(sum>max){max=sum;best={G,R};}
 }
 const srcHist=sliceRanks(T),targetHist=sliceRanks(target),twoTargetHist=Object.fromEntries(Object.entries(targetHist).map(([k,v])=>[2*Number(k),v]));
 if(count!==20160||baseline.reduce((a,b)=>a+b,0)!==49||max<=49)throw Error("unexpected");
 return {count,baseline,max,best,hist,bySum,sourceSliceRankHistogram:srcHist,twoTargetSliceRankHistogram:twoTargetHist,exactDimensionSaturated2for1Obstruction:JSON.stringify(srcHist)!==JSON.stringify(twoTargetHist)};
}
console.log(JSON.stringify(run(),null,2));
