// HONEY-EM-003: boundary-exact flip dynamics with a coupling heuristic.
// Run: node experiments/honey_em003_coupled_flips.js
// Based on known flip graph moves (Kauers and Moosbauer, arXiv:2212.01175).
// GF(2) only. Each move preserves the entire target tensor; merge terms
// sharing two factors. Compare rank-only best of four random moves vs
// same pool budget with coupling-based tie breaking and random escape.
// Score counts equal factor pairs and overlapping support; inspired by
// resonance, not a Maxwell solver or proven spectral metric. Both
// compute same scores to control candidate accounting. Fixed budget,
// 24 paired seeds, 5 tasks, 300 steps. Verify each improved certificate,
// periodic states, and final best by independent full coefficient audit.
// Report all outcomes, no claim of improved known ranks or runtime.
function run(){
 const rg=n=>Array.from({length:n},(_,i)=>i),pop=x=>{let s=0;while(x){x&=x-1;s++;}return s;};
 const fixtures=[["2x2",2,2,2],["2x2x3",2,2,3],["2x3x3",2,3,3],["3x3",3,3,3],["3x3 masked",3,3,3,(i,j)=>i!==2||j!==0]];
 function verify(S,target,dims){
  let T=new Uint8Array(dims[0]*dims[1]*dims[2]);
  for(let [a,b,c] of S)for(let i=0;i<dims[0];i++)if(a>>i&1)for(let j=0;j<dims[1];j++)if(b>>j&1)for(let k=0;k<dims[2];k++)if(c>>k&1)T[(i*dims[1]+j)*dims[2]+k]^=1;
  if(T.some((x,i)=>x!==target[i]))throw Error("tensor identity");
 }
 function normalize(S){
  S=S.filter(t=>t.every(Boolean));
  outer:while(true){
   for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++){
    let a=S[i],b=S[j],axis=-1,diff=0;
    for(let k=0;k<3;k++)if(a[k]!==b[k]){axis=k;diff++;}
    if(diff<=1){let c=a.slice();if(diff===1)c[axis]^=b[axis];else c[0]=0;S.splice(j,1);if(c.every(Boolean))S[i]=c;else S.splice(i,1);continue outer;}
   }return S;
  }
 }
 function moves(S){let a=[];for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++)for(let k=0;k<3;k++)if(S[i][k]===S[j][k])a.push([i,j,k]);return a;}
 function flip(S,m,reverse){
  let [i,j,k]=m;if(reverse)[i,j]=[j,i];
  let l=(k+1)%3,h=(k+2)%3,a=S[i].slice(),b=S[j].slice();
  a[l]^=b[l];b[h]^=a[h];
  let out=S.slice();out[i]=a;out[j]=b;return normalize(out);
 }
 function coupling(S){
  let score=0,linear=0;
  for(let x of S)linear+=x.reduce((s,v)=>s+pop(v)-1,0);
  for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++){
   let a=S[i],b=S[j];
   for(let k=0;k<3;k++)if(a[k]===b[k]){
    let l=(k+1)%3,h=(k+2)%3;score+=1+pop(a[l]&b[l])+pop(a[h]&b[h]);
   }
  }
  return {score,linear};
 }
 let rows=[],checks=0,totalCandidates=0;
 for(let [name,m,k,n,mask] of fixtures){
  const dims=[m*k,k*n,m*n],initial=[];
  for(let i=0;i<m;i++)for(let q=0;q<k;q++)for(let j=0;j<n;j++)if(!mask||mask(i,j))initial.push([1<<(i*k+q),1<<(q*n+j),1<<(i*n+j)]);
  const target=new Uint8Array(dims.reduce((s,x)=>s*x,1));
  for(let [a,b,c] of initial){let i=31-Math.clz32(a),j=31-Math.clz32(b),k=31-Math.clz32(c);target[(i*dims[1]+j)*dims[2]+k]=1;}
  let all=[];
  for(let seed=1;seed<=24;seed++)for(let mode of ["rank-only","coupled"]){
   let state=(Math.imul(seed,0x9e3779b9)>>>0)||1,rand=n=>{state^=state<<13;state^=state>>>17;state^=state<<5;return (state>>>0)%n;};
   let S=initial.map(x=>x.slice()),best=S,evals=0,first=null,restarts=0;
   for(let step=0;step<300;step++){
    let M=moves(S);if(!M.length){S=best;M=moves(S);restarts++;if(!M.length)break;}
    let pool=[];
    for(let q=0;q<4;q++){let C=flip(S,M[rand(M.length)],rand(2));let energy=coupling(C);pool.push({C,...energy});evals++;}
    // Both methods evaluate same size pool and same score; rank-only
    // baseline takes first min-rank candidate, coupled uses a score
    // tie-break with 25% random escape. Every move is tensor-exact.
    let min=Math.min(...pool.map(x=>x.C.length)),eligible=pool.filter(x=>x.C.length===min),escape=rand(4)===0;
    let chosen=eligible[0];
    if(mode==="coupled"&&!escape)for(let x of eligible)if(x.score>chosen.score||x.score===chosen.score&&x.linear<chosen.linear)chosen=x;
    S=chosen.C;
    if(S.length<best.length){best=S;verify(best,target,dims);checks++;if(first===null)first=evals;}
    if(step%25===0){verify(S,target,dims);checks++;}
   }
   verify(best,target,dims);checks++;totalCandidates+=evals;all.push({seed,mode,rank:best.length,first,evals,restarts,certificate:best});
  }
  let stats={};for(let mode of ["rank-only","coupled"]){let v=all.filter(x=>x.mode===mode),hist={};for(let x of v)hist[x.rank]=(hist[x.rank]||0)+1;let b=v.reduce((a,b)=>a.rank<=b.rank?a:b);stats[mode]={best:b.rank,mean:v.reduce((s,x)=>s+x.rank,0)/v.length,hist,improved:v.filter(x=>x.rank<initial.length).length,meanCandidates:v.reduce((s,x)=>s+x.evals,0)/v.length,certificate:b.certificate};}
  let wins={coupled:0,baseline:0,tie:0};for(let seed=1;seed<=24;seed++){let a=all.find(x=>x.seed===seed&&x.mode==="rank-only"),b=all.find(x=>x.seed===seed&&x.mode==="coupled");wins[a.rank>b.rank?"coupled":a.rank<b.rank?"baseline":"tie"]++;}
  rows.push({name,dims,initial:initial.length,stats,wins});
 }
 return {rows,checks,totalCandidates};
}
console.log(JSON.stringify(run(),null,2));
