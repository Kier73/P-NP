// HONEY-LANG-013: exact min-plus messages on tree-shaped kernel networks.
// Run: node experiments/honey_lang013_tree_messages.js
// Each node has private factors a_i and b_i=a_i+sum incident e, each
// edge a shared independent factor e. Kernel coordinates X_i update
// private slices and edge slices via X_i+X_j. Tree dynamic programming
// solves arbitrary binary matrix updates exactly; compare exhaustive
// full assignments for small graphs and exact coordinate descent.
// Synthetic tensor networks, not full dense matrix multiplication.
// Independent invariant coordinate audit and objective replay.
// Complexity O(k*D^2) pair evaluations, D=2^(n*n), not polynomial in n.
function run(){
 const rg=n=>Array.from({length:n},(_,i)=>i);
 function rank(mask,n){let a=rg(n).map(i=>(mask>>>(i*n))&((1<<n)-1)),r=0;for(let j=0;j<n;j++){let k=r;while(k<n&&!(a[k]>>j&1))k++;if(k===n)continue;[a[r],a[k]]=[a[k],a[r]];for(let i=r+1;i<n;i++)if(a[i]>>j&1)a[i]^=a[r];r++;}return r;}
 let seed=197311,rand=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n;};
 function makeGraph(nodes,kind){return rg(nodes-1).map(i=>[kind==="path"?i:kind==="star"?0:Math.floor(i/2),i+1]);}
 function solve(A,B,C,edges,R){
  let N=R.length,k=A.length,adj=rg(k).map(()=>[]);edges.forEach(([a,b],e)=>{adj[a].push([b,e]);adj[b].push([a,e]);});
  let parent=Array(k).fill(-1),pe=parent.slice(),order=[0];for(let i=0;i<order.length;i++)for(let [j,e] of adj[order[i]])if(j!==parent[order[i]]){parent[j]=order[i];pe[j]=e;order.push(j);}
  if(order.length!==k)throw Error("not tree");
  let message=[],arg=[],cost=[],pairs=0;
  for(let i of order.slice().reverse()){
   let children=adj[i].filter(([j])=>parent[j]===i).map(([j])=>j);
   cost[i]=rg(N).map(x=>R[A[i]^x]+R[B[i]^x]+children.reduce((s,j)=>s+message[j][x],0));
   if(i===0)continue;
   let M=new Uint16Array(N),Q=new Uint16Array(N);
   for(let y=0;y<N;y++){let best=Infinity,xx=0;for(let x=0;x<N;x++){let c=cost[i][x]+R[C[pe[i]]^x^y];pairs++;if(c<best){best=c;xx=x;}}M[y]=best;Q[y]=xx;}
   message[i]=M;arg[i]=Q;
  }
  let X=Array(k),best=Math.min(...cost[0]);X[0]=cost[0].indexOf(best);
  for(let i of order.slice(1))X[i]=arg[i][X[parent[i]]];
  return {best,X,pairs,tableEntries:(k-1)*N};
 }
 function objective(A,B,C,edges,R,X){return A.reduce((s,a,i)=>s+R[a^X[i]]+R[B[i]^X[i]],0)+edges.reduce((s,[a,b],e)=>s+R[C[e]^X[a]^X[b]],0);}
 function verify(A,B,C,edges,X){
  // F's independent coordinates are each private a_i and each shared edge e.
  // b_i = a_i + sum incident e. The invariant slice at a_i is A_i+B_i;
  // at e=(i,j) it is C_e+B_i+B_j.
  let aa=A.map((a,i)=>a^X[i]),bb=B.map((b,i)=>b^X[i]),cc=C.map((c,e)=>c^X[edges[e][0]]^X[edges[e][1]]);
  for(let i=0;i<A.length;i++)if((aa[i]^bb[i])!==(A[i]^B[i]))throw Error("private");
  for(let [e,[i,j]] of edges.entries())if((cc[e]^bb[i]^bb[j])!==(C[e]^B[i]^B[j]))throw Error("edge");
 }
 let rows=[];
 for(let [n,k,trials,kind] of [[2,3,128,"path"],[2,4,32,"star"],[2,8,128,"path"],[2,16,128,"binary"],[2,64,64,"binary"],[3,8,8,"path"],[3,16,4,"binary"]]){
  let N=2**(n*n),R=Uint8Array.from(rg(N),x=>rank(x,n)),edges=makeGraph(k,kind),stats={n,k,kind,trials,pairs:0,tableEntries:0,bruteChecks:0,bruteAssignments:0,audits:0,initial:0,optimal:0,coordinate:0,coordinateTraps:0,strictBeyondCoordinate:0,localAllDirections:0,collectiveEscape:0};
  for(let t=0;t<trials;t++){
   let A=rg(k).map(()=>rand(N)),B=rg(k).map(()=>rand(N)),C=edges.map(()=>rand(N)),X=rg(k).map(()=>0),start=objective(A,B,C,edges,R,X),P=solve(A,B,C,edges,R);
   verify(A,B,C,edges,P.X);stats.audits++;if(objective(A,B,C,edges,R,P.X)!==P.best||P.best>start)throw Error("witness");
   if(k<=4){let best=Infinity;for(let mask=0;mask<N**k;mask++){let x=rg(k).map(i=>Math.floor(mask/N**i)%N);best=Math.min(best,objective(A,B,C,edges,R,x));stats.bruteAssignments++;}if(best!==P.best)throw Error("brute");stats.bruteChecks++;}
   // Strong coordinate descent: exact minimization of one variable at a time.
   for(let sweep=0;sweep<100;sweep++){let change=false;for(let i=0;i<k;i++){let old=X[i],best=objective(A,B,C,edges,R,X),arg=old;for(let x=0;x<N;x++){X[i]=x;let c=objective(A,B,C,edges,R,X);if(c<best){best=c;arg=x;}}X[i]=arg;change||=arg!==old;}if(!change)break;}
   let local=objective(A,B,C,edges,R,X);if(local<P.best)throw Error("local");stats.coordinateTraps+=+(local>P.best);stats.strictBeyondCoordinate+=local-P.best;
   // For small graphs check every nonzero scalar kernel direction, with
   // arbitrary common matrix update, at the coordinate optimum.
   if(k<=4){let no=true;for(let s=1;s<1<<k;s++)for(let x=0;x<N;x++){let Y=X.map((v,i)=>v^((s>>i&1)?x:0));if(objective(A,B,C,edges,R,Y)<local)no=false;}stats.localAllDirections+=+no;stats.collectiveEscape+=+(no&&P.best<local);}
   stats.initial+=start;stats.coordinate+=local;stats.optimal+=P.best;stats.pairs+=P.pairs;stats.tableEntries+=P.tableEntries;
  }
  rows.push(stats);
 }
 return rows;
}
console.log(JSON.stringify(run(),null,2));
