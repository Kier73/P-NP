// HONEY-LANG-010: coupled circuit updates via min-plus XOR convolution.
// Run: node experiments/honey_lang010_coupled_circuits.js
// Five factor vectors 1,2,3,4,5 in GF(2)^3. Kernel basis circuits
// (1,2,3),(1,4,5); their sum is (2,3,4,5). Enumerate arbitrary
// common matrix updates in all three individual circuits; then jointly
// optimize X,Y via min-plus convolution over Z=X XOR Y. Verify whole
// synthetic tensor and rank objective independently. Sampled matrices,
// not actual dense MM tensors. No general complexity improvement claim.
function run(){
 const rg=n=>Array.from({length:n},(_,i)=>i);
 function rank(mask,n){let a=rg(n).map(i=>(mask>>>(i*n))&((1<<n)-1)),r=0;for(let j=0;j<n;j++){let k=r;while(k<n&&!(a[k]>>j&1))k++;if(k===n)continue;[a[r],a[k]]=[a[k],a[r]];for(let i=r+1;i<n;i++)if(a[i]>>j&1)a[i]^=a[r];r++;}return r;}
 let seed=129811,rand=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n;},rows=[],examples=[];
 function tensor(M,n){let a=[1,2,3,4,5],t=0n;for(let g=0;g<5;g++)for(let i=0;i<3;i++)if(a[g]>>i&1)for(let b=0;b<n*n;b++)if(M[g]>>b&1)t^=1n<<BigInt(i*n*n+b);return t;}
 for(let [n,trials] of [[2,16384],[3,256]]){
  let N=2**(n*n),R=Uint8Array.from(rg(N),x=>rank(x,n)),stats={n,trials,individualTraps:0,coupledEscapes:0,allBoundsSaturated:0,saturatedEscapes:0,strict:0,objectiveEvaluations:0,tensorAudits:0};
  for(let i=0;i<trials;i++){
   let [A,B,C,D,E]=rg(5).map(()=>rand(N)),start=R[A]+R[B]+R[C]+R[D]+R[E];
   let f=rg(N).map(x=>R[B^x]+R[C^x]),g=rg(N).map(y=>R[D^y]+R[E^y]);
   let singleX=Infinity,singleY=Infinity,diagonal=Infinity;
   for(let x=0;x<N;x++){singleX=Math.min(singleX,R[A^x]+f[x]+g[0]);singleY=Math.min(singleY,R[A^x]+f[0]+g[x]);diagonal=Math.min(diagonal,R[A]+f[x]+g[x]);}
   // Exact min-plus XOR convolution: boundary Z=X+Y indexes
   // minimal cost of the two peripheral pairs.
   let best=Infinity,bx=0,by=0;
   for(let z=0;z<N;z++){let h=Infinity,xx=0;for(let x=0;x<N;x++){let c=f[x]+g[x^z];if(c<h){h=c;xx=x;}}let c=R[A^z]+h;if(c<best){best=c;bx=xx;by=xx^z;}}
   stats.objectiveEvaluations+=N*N;let before=[A,B,C,D,E],after=[A^bx^by,B^bx,C^bx,D^by,E^by];
   if(tensor(before,n)!==tensor(after,n)||after.reduce((s,x)=>s+R[x],0)!==best||best>start)throw Error("identity");stats.tensorAudits++;
   stats.strict+=+(best<start);
   let trap=Math.min(singleX,singleY,diagonal)===start;
   let lower=(a,b,c)=>Math.ceil((R[a^b]+R[a^c]+R[b^c])/2);
   let L4=Math.max(R[B^C]+R[D^E],R[B^D]+R[C^E],R[B^E]+R[C^D],R[B^C^D^E]);
   let saturated=R[A]+R[B]+R[C]===lower(A,B,C)&&R[A]+R[D]+R[E]===lower(A,D,E)&&R[B]+R[C]+R[D]+R[E]===L4;
   if(saturated&&!trap)throw Error("bound");
   stats.allBoundsSaturated+=+saturated;stats.saturatedEscapes+=+(saturated&&best<start);
   if(trap){stats.individualTraps++;if(best<start){stats.coupledEscapes++;if(examples.length<8)examples.push({n,before,after,start,best,X:bx,Y:by,rankX:R[bx],rankY:R[by],saturated});}}
  }rows.push(stats);
 }
 return {rows,examples};
}
console.log(JSON.stringify(run(),null,2));
