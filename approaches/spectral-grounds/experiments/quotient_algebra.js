// SG-006: exact quotient shared-algebra loss and one-coordinate recovery.
const experiment = function experiment(){
 const assert=(v,m)=>{if(!v)throw Error(m)},mod=(v,p)=>((v%p)+p)%p;
 function rank(rows,p){
   let basis=new Map();for(const input of rows){let row=input.slice();for(let j=0;j<row.length;j++){if(!row[j])continue;if(basis.has(j)){const f=row[j],b=basis.get(j);for(let k=j;k<row.length;k++)row[k]=mod(row[k]-f*b[k],p)}else{let inv=1;while(inv*row[j]%p!==1)inv++;for(let k=j;k<row.length;k++)row[k]=mod(row[k]*inv,p);basis.set(j,row);break}}}return basis.size;
 }
 const prod=(a,b,p)=>a.map(r=>b[0].map((_,j)=>mod(r.reduce((s,v,k)=>s+v*b[k][j],0),p)));
 const identity=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
 const trans=a=>a[0].map((_,j)=>a.map(r=>r[j]));
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function descend(d,e,v,p,side){
   const n=side===0?d:e,m=n*n+1;
   const equations=[];
   for(let i=0;i<d;i++)for(let j=0;j<e;j++){
     let row=Array(m).fill(0);
     if(side===0)for(let k=0;k<d;k++)row[i*d+k]=v[k*e+j];
     else for(let k=0;k<e;k++)row[j*e+k]=v[i*e+k];
     row[m-1]=mod(-v[i*e+j],p);equations.push(row);
   }
   return m-rank(equations,p);
 }
 // Independent construction of quotient covectors and one auxiliary observation.
 // Q is an explicit coordinate chart for V/span(v); the last row is the supplement.
 function quotient(v,p){
   const n=v.length,k=v.findIndex(x=>x!==0);assert(k>=0,"zero kernel");
   let inv=1;while(mod(inv*v[k],p)!==1)inv++;
   const Q=[],R=Array.from({length:n},()=>Array(n).fill(0));let t=0;
   for(let i=0;i<n;i++)if(i!==k){let row=Array(n).fill(0);row[i]=1;row[k]=mod(-v[i]*inv,p);Q.push(row);R[i][t++]=1;}
   const f=Array(n).fill(0);f[k]=inv;
   for(let i=0;i<n;i++)R[i][n-1]=v[i];
   const combined=[...Q,f];
   assert(Q.every(row=>mod(row.reduce((s,x,i)=>s+x*v[i],0),p)===0),"kernel not killed");
   assert(rank(Q,p)===n-1&&rank(combined,p)===n,"rank loss");
   assert(eq(prod(combined,R,p),identity(n))&&eq(prod(R,combined,p),identity(n)),"not inverse");
   return {Q,R,f,k};
 }
 let seed=91005;
 const rnd=p=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%p};
 const records=[];let closureChecks=0,roundTrips=0,corruptRejected=0,algebraChecks=0;
 for(const p of [2,3,5])for(let d=2;d<=5;d++)for(let e=2;e<=5;e++)for(let r=1;r<=Math.min(d,e);r++){
   // Random nondegenerate changes of basis via elementary row/column additions.
   let V=Array.from({length:d},(_,i)=>Array.from({length:e},(_,j)=>+(i===j&&i<r)));
   for(let t=0;t<20;t++){let i=rnd(d),j=rnd(d);if(i!==j){let f=rnd(p);V[i]=V[i].map((x,k)=>mod(x+f*V[j][k],p));}let a=rnd(e),b=rnd(e);if(a!==b){let f=rnd(p);for(let k=0;k<d;k++)V[k][a]=mod(V[k][a]+f*V[k][b],p)}}
   assert(rank(V,p)===r,"bad transformed rank");
   const v=V.flat(),L=descend(d,e,v,p,0),R=descend(d,e,v,p,1);
   assert(L===1+d*(d-r)&&R===1+e*(e-r),"algebra dimension");
   algebraChecks+=2;
   const q=quotient(v,p),n=d*e;
   // Dual one-step closure under all matrix units: q row acting on E_ab⊗I.
   const lifts=q.Q.slice();
   for(const row of q.Q)for(let a=0;a<d;a++)for(let b=0;b<d;b++){let out=Array(n).fill(0);for(let j=0;j<e;j++)out[b*e+j]=row[a*e+j];lifts.push(out)}
   assert(rank(lifts,p)===n,"closure did not restore all coordinates");closureChecks++;
   for(let t=0;t<5;t++){let x=Array.from({length:n},()=>[rnd(p)]);assert(eq(prod(q.R,prod([...q.Q,q.f],x,p),p),x),"round trip");roundTrips++}
   let bad=q.R.map(row=>row.slice());bad[0][0]=mod(bad[0][0]+1,p);assert(!eq(prod([...q.Q,q.f],bad,p),identity(n)),"corrupt inverse accepted");corruptRejected++;
   if(d===e&&r===d)records.push({p,d,e,rank:r,ambient:n,quotient:n-1,fullFactorAlgebra:d*d,descendedLeft:L,descendedRight:R,additionalCoordinates:1});
 }
 return {algebraChecks,closureChecks,roundTrips,corruptRejected,fullSchmidtExamples:records};
};
console.log(JSON.stringify(experiment(), null, 2));
