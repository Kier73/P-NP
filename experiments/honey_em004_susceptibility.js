// HONEY-EM-004: reduction susceptibility vs generic overlap.
// Run: node experiments/honey_em004_susceptibility.js
// Same GF(2) flip graph (arXiv:2212.01175). Score a state by number of
// oriented flips predicted to reduce rank on the next step, using
// pair-of-factor incidence indexes. All three policies compute both
// scores; 800 candidate evaluations per run, 20 seeds, four shapes,
// restart from original tensor if stuck, keep best certificate.
// Compare rank-only, overlap, susceptibility. Prediction checked
// against actual normalization for sampled candidate states.
// This is discrete lookahead inspired by a response field, NOT
// electromagnetic simulation, adjoint solve, or a new known rank.
// Equal candidate counts do not establish equal runtime for optimized
// independent implementations. All improved and final tensors audited.
function run(){
 const pop=x=>{let r=0;while(x){x&=x-1;r++;}return r;};
 function normalize(S){S=S.filter(a=>a.every(Boolean));outer:while(true){for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++){let a=S[i],b=S[j],d=0,k=-1;for(let l=0;l<3;l++)if(a[l]!==b[l]){d++;k=l;}if(d<=1){let c=a.slice();if(d)c[k]^=b[k];else c[0]=0;S.splice(j,1);if(c.every(Boolean))S[i]=c;else S.splice(i,1);continue outer;}}return S;}}
 function moves(S){let out=[];for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++)for(let k=0;k<3;k++)if(S[i][k]===S[j][k])out.push([i,j,k],[j,i,k]);return out;}
 function changed(S,[i,j,k]){let l=(k+1)%3,h=(k+2)%3,a=S[i].slice(),b=S[j].slice();a[l]^=b[l];b[h]^=a[h];return [a,b];}
 function flip(S,m){let [i,j]=m,[a,b]=changed(S,m),T=S.slice();T[i]=a;T[j]=b;return normalize(T);}
 function fields(S){
  let M=moves(S),potential=0,overlap=0;
  const indexes=[new Map(),new Map(),new Map()];
  function key(a,k){return a[(k+1)%3]*1024+a[(k+2)%3];}
  for(let i=0;i<S.length;i++)for(let k=0;k<3;k++){let h=key(S[i],k);if(!indexes[k].has(h))indexes[k].set(h,[]);indexes[k].get(h).push(i);}
  for(let m of M){let [i,j,k]=m,[a,b]=changed(S,m);
   overlap+=1+pop(S[i][(k+1)%3]&S[j][(k+1)%3])+pop(S[i][(k+2)%3]&S[j][(k+2)%3]);
   if([a,b].some(x=>!x.every(Boolean)||indexes.some((map,l)=>(map.get(key(x,l))||[]).some(q=>q!==i&&q!==j))))potential++;
  }
  return {potential,overlap,M};
 }
 function verify(S,dims,initial){
  const N=dims[0]*dims[1]*dims[2],T=new Uint8Array(N);
  for(let [a,b,c] of [...S,...initial])for(let i=0;i<dims[0];i++)if(a>>i&1)for(let j=0;j<dims[1];j++)if(b>>j&1)for(let k=0;k<dims[2];k++)if(c>>k&1)T[(i*dims[1]+j)*dims[2]+k]^=1;
  if(T.some(Boolean))throw Error("certificate");
 }
 let rows=[],checked=0,evaluated=0,lookaheadChecks=0;
 for(let [name,m,k,n] of [["2x2",2,2,2],["2x2x3",2,2,3],["2x3x3",2,3,3],["3x3",3,3,3]]){
  let initial=[];for(let i=0;i<m;i++)for(let j=0;j<n;j++)for(let t=0;t<k;t++)initial.push([1<<(i*k+t),1<<(t*n+j),1<<(i*n+j)]);
  let dims=[m*k,k*n,m*n],results=[];
  for(let seed=1;seed<=20;seed++)for(let mode of ["rank","overlap","susceptibility"]){
   let state=Math.imul(seed,0x9e3779b9)>>>0,rand=n=>{state^=state<<13;state^=state>>>17;state^=state<<5;return (state>>>0)%n;};
   let S=initial,best=S,restarts=0,first=0;
   for(let step=0;step<200;step++){
    let M=moves(S);if(!M.length){S=initial;M=moves(S);restarts++;}
    let pool=[];
    for(let i=0;i<4;i++){let C=flip(S,M[rand(M.length)]),f=fields(C);pool.push({C,...f});evaluated++;
     if(step%50===0){let actual=f.M.filter(m=>flip(C,m).length<C.length).length;if(actual!==f.potential)throw Error(JSON.stringify({actual,predicted:f.potential}));lookaheadChecks++;}
    }
    let r=Math.min(...pool.map(x=>x.C.length)),eligible=pool.filter(x=>x.C.length===r),choice=eligible[0],escape=rand(4)===0;
    if(!escape&&mode!=="rank"){let prop=mode==="overlap"?"overlap":"potential";for(let x of eligible)if(x[prop]>choice[prop])choice=x;}
    S=choice.C;
    if(S.length<best.length){best=S;verify(best,dims,initial);checked++;if(!first)first=(step+1)*4;}
    if(step%40===0){verify(S,dims,initial);checked++;}
   }
   verify(best,dims,initial);checked++;results.push({seed,mode,rank:best.length,first,restarts,certificate:best});
  }
  const stats={};for(let mode of ["rank","overlap","susceptibility"]){let R=results.filter(x=>x.mode===mode),hist={};for(let x of R)hist[x.rank]=(hist[x.rank]||0)+1;let b=R.reduce((a,b)=>a.rank<=b.rank?a:b);stats[mode]={best:b.rank,mean:R.reduce((s,x)=>s+x.rank,0)/R.length,improved:R.filter(x=>x.rank<initial.length).length,hist,certificate:b.certificate};}
  rows.push({name,initial:initial.length,stats});
 }
 return {rows,checked,evaluated,lookaheadChecks};
}
console.log(JSON.stringify(run(),null,2));
