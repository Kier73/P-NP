// HONEY-LANG-015: exact variable elimination in kernel coordinates.
// Run: node experiments/honey_lang015_exact_kernel_elimination.js
// Normalize slice gauge, project onto invariant support, compile rank
// objective factors and eliminate matrix-valued coordinates. Domain
// <=8 bits, work cap. Compare scrambled vs optimized basis on controls;
// actual MM dictionaries and overlapping subdictionaries, bounded samples.
// All solved objectives and invariant tensors independently checked.
// Rank-sum optimization is fixed-dictionary, not unrestricted MM rank.
function run(){
 const rg=n=>Array.from({length:n},(_,i)=>i),pop=x=>{let n=0;while(x){x&=x-1;n++;}return n;};
 let seed=19731126,rand=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n;};
 function basis(vs){let piv=new Map(),out=[];for(let v of vs){let x=v;for(let [b,y] of piv)if(x>>b&1)x^=y;if(x){piv.set(31-Math.clz32(x),x);out.push(v);}}return out;}
 function kernel(F){let P=new Map(),K=[];for(let i=0;i<F.length;i++){let v=F[i],c=1<<i;for(let [b,[x,y]] of P)if(v>>b&1){v^=x;c^=y;}if(v)P.set(31-Math.clz32(v),[v,c]);else K.push(c);}return K;}
 function check(F,K){if(basis(K).length!==K.length||K.length!==F.length-basis(F).length)throw Error("dimension");for(let v of K)if(F.reduce((s,x,i)=>s^((v>>i&1)?x:0),0))throw Error("kernel");}
 function rows(K,m){return rg(m).map(i=>K.reduce((s,x,j)=>s|((x>>i&1)<<j),0));}
 function measure(K,m){let d=K.length,R=rows(K,m),adj=rg(d).map(()=>0);for(let r of R)for(let i=0;i<d;i++)if(r>>i&1)adj[i]|=r^(1<<i);
  let alive=(1<<d)-1,width=0,work=0,order=[];
  while(alive){let best=-1,fill=Infinity,degree=Infinity;for(let i=0;i<d;i++)if(alive>>i&1){let a=adj[i]&alive,deg=pop(a),f=0;for(let j=0;j<d;j++)if(a>>j&1)f+=pop(a&~adj[j]&~(1<<j));if(f<fill||f===fill&&deg<degree){best=i;fill=f;degree=deg;}}
   let a=adj[best]&alive;width=Math.max(width,degree);work+=16**(degree+1);order.push(best);for(let j=0;j<d;j++)if(a>>j&1)adj[j]|=a^(1<<j);alive^=1<<best;
  }return {width,work,weight:K.reduce((s,x)=>s+pop(x),0),arity:Math.max(0,...R.map(pop)),order};
 }
 function optimize(F,K){
  const d=K.length,m=F.length;let original=measure(K,m),best=K.slice(),bm=original,evals=0;
  // All kernel vectors for d<=12, otherwise elementary basis updates.
  if(d<=12){let V=[0];for(let x of K)V=V.concat(V.map(v=>v^x));V.sort((a,b)=>pop(a)-pop(b)||a-b);let Q=basis(V);check(F,Q);let v=measure(Q,m);evals++;if(v.work<bm.work||v.work===bm.work&&v.weight<bm.weight){best=Q;bm=v;}}
  for(let sweep=0;sweep<8;sweep++){let next=null,nm=bm;for(let i=0;i<d;i++)for(let j=0;j<d;j++)if(i!==j){let C=best.slice();C[i]^=C[j];let v=measure(C,m);evals++;if(v.work<nm.work||v.work===nm.work&&v.weight<nm.weight){next=C;nm=v;}}if(!next)break;best=next;bm=nm;}
  check(F,best);return {best,original,final:bm,evals};
 }
 function naive(m,k,n){let T=[];for(let i=0;i<m;i++)for(let q=0;q<k;q++)for(let j=0;j<n;j++)T.push([1<<(i*k+q),1<<(q*n+j),1<<(i*n+j)]);return T;}
 function norm(T){T=T.filter(t=>t.every(Boolean));outer:while(true){for(let i=0;i<T.length;i++)for(let j=i+1;j<T.length;j++){let a=T[i],b=T[j],d=0,k=-1;for(let l=0;l<3;l++)if(a[l]!==b[l]){d++;k=l;}if(d<=1){let c=a.slice();if(d)c[k]^=b[k];else c[0]=0;T.splice(j,1);if(c.every(Boolean))T[i]=c;else T.splice(i,1);continue outer;}}return T;}}
 function flip(T){let M=[];for(let i=0;i<T.length;i++)for(let j=i+1;j<T.length;j++)for(let k=0;k<3;k++)if(T[i][k]===T[j][k])M.push([i,j,k],[j,i,k]);if(!M.length)return T;let [i,j,k]=M[rand(M.length)],l=(k+1)%3,h=(k+2)%3,a=T[i].slice(),b=T[j].slice();a[l]^=b[l];b[h]^=a[h];let S=T.slice();S[i]=a;S[j]=b;return norm(S);}
 function audit(T,S,d){let a=new Uint8Array(d[0]*d[1]*d[2]);for(let [x,y,z] of [...T,...S])for(let i=0;i<d[0];i++)if(x>>i&1)for(let j=0;j<d[1];j++)if(y>>j&1)for(let k=0;k<d[2];k++)if(z>>k&1)a[(i*d[1]+j)*d[2]+k]^=1;if(a.some(Boolean))throw Error("tensor");}

function solve(F,M,K,m,n,cap){
 // Joint projection onto invariant tensor's column and row support.
 // Gauge normalize by selecting an independent subset of F and
 // transferring all other slices into it.
 let P=new Map(),A=F.map(()=>Array(m).fill(0)),xor=(a,b)=>a.map((x,i)=>x^b[i]);
 for(let i=0;i<F.length;i++){
  let v=F[i],coeff=1<<i;
  for(let [p,[x,c]] of P)if(v>>p&1){v^=x;coeff^=c;}
  if(v)P.set(31-Math.clz32(v),[v,coeff]);
  let rel=coeff^(1<<i);
  if(v){A[i]=xor(A[i],M[i]);}
  else for(let j=0;j<F.length;j++)if(rel>>j&1)A[j]=xor(A[j],M[i]);
 }
 const trans=(M,n)=>rg(n).map(j=>M.reduce((v,x,i)=>v|((x>>j&1)<<i),0));
 let U=basis(A.flatMap(x=>trans(x,n))),V=basis(A.flat()),r=U.length,c=V.length;
 if(r*c>8)return {skip:"domain",r,c};
 function coords(v,B){let P=new Map();for(let i=0;i<B.length;i++){let x=B[i],s=1<<i;for(let [p,[y,z]] of P)if(x>>p&1){x^=y;s^=z;}P.set(31-Math.clz32(x),[x,s]);}let s=0;for(let [p,[y,z]] of P)if(v>>p&1){v^=y;s^=z;}if(v)throw Error("span");return s;}
 const small=A.map(M=>trans(trans(M,n).map(x=>coords(x,U)),r).map(x=>coords(x,V)));
 const lift=M=>rg(m).map(i=>M.reduce((s,x,j)=>s^((U[j]>>i&1)?V.reduce((a,b,k)=>a^((x>>k&1)?b:0),0):0),0));
 if(small.some((M,i)=>xor(lift(M),A[i]).some(Boolean)))throw Error("lift");
 const D=2**(r*c),unpack=x=>rg(r).map(i=>(x>>>(i*c))&((1<<c)-1)),rank=Uint8Array.from(rg(D),x=>basis(unpack(x)).length);
 let a=small.map(M=>M.reduce((s,x,i)=>s|(x<<(i*c)),0)),R=rows(K,F.length),order=measure(K,F.length).order;
 let factors=R.map((mask,i)=>{let vars=rg(K.length).filter(j=>mask>>j&1);return {vars,eval:x=>rank[a[i]^vars.reduce((s,j)=>s^x[j],0)]};});
 let assignments=Array(K.length).fill(0),steps=[],work=0,entries=0;
 const digits=(z,vars)=>{for(let j of vars){assignments[j]=z%D;z=Math.floor(z/D);}};
 const idx=vars=>{let v=0,mul=1;for(let j of vars){v+=assignments[j]*mul;mul*=D;}return v;};
 for(let j of order){
  let take=factors.filter(f=>f.vars.includes(j));factors=factors.filter(f=>!f.vars.includes(j));
  let vars=[...new Set(take.flatMap(f=>f.vars))].filter(x=>x!==j).sort((a,b)=>a-b),N=D**vars.length;
  if(work+N*D>cap)return {skip:"work",r,c,work};
  let values=new Uint16Array(N),arg=new Uint16Array(N);
  for(let z=0;z<N;z++){digits(z,vars);let best=Infinity,bx=0;for(let x=0;x<D;x++){assignments[j]=x;let v=take.reduce((s,f)=>s+f.eval(assignments),0);if(v<best){best=v;bx=x;}}values[z]=best;arg[z]=bx;}
  work+=N*D;entries+=N;factors.push({vars,eval:()=>values[idx(vars)]});steps.push({j,vars,arg});
 }
 let best=factors.reduce((s,f)=>s+f.eval(assignments),0);
 for(let {j,vars,arg} of steps.reverse())assignments[j]=arg[idx(vars)];
 let result=a.map((x,i)=>lift(unpack(K.reduce((s,k,j)=>s^((k>>i&1)?assignments[j]:0),x))));
 if(result.reduce((s,M)=>s+basis(M).length,0)!==best)throw Error("replay");
 // Independent invariant check, all factor coordinates.
 for(let j=0;j<16;j++){let A=Array(m).fill(0),B=A.slice();for(let i=0;i<F.length;i++)if(F[i]>>j&1){A=xor(A,M[i]);B=xor(B,result[i]);}if(xor(A,B).some(Boolean))throw Error("tensor");}
 return {best,result,work,entries,r,c,D};
}
function test(){
 let controls={trials:128,checks:0,oldWork:0,newWork:0,oldSkipped:0,newSkipped:0,strict:0},fixtures=[];
 for(let t=0;t<128;t++){
  let k=4,edges=[[0,1],[1,2],[1,3]],F=[...rg(k).map(i=>1<<i),...rg(3).map(i=>1<<(k+i)),...rg(k).map(i=>edges.reduce((v,[a,b],j)=>v^((a===i||b===i)?1<<(k+j):0),1<<i))],K=kernel(F);
  for(let z=0;z<24;z++){let a=rand(k),b=rand(k-1);if(b>=a)b++;K[a]^=K[b];}
  let M=F.map(()=>rg(2).map(()=>rand(4))),Q=optimize(F,K).best,A=solve(F,M,K,2,2,2e6),B=solve(F,M,Q,2,2,2e6);
  if(A.skip||B.skip)throw Error("control cap");
  if(A.best!==B.best)throw Error("basis mismatch");
  controls.checks++;controls.oldWork+=A.work;controls.newWork+=B.work;controls.strict+=+(B.work<A.work);
 }
 // Full factor dictionaries from naturally perturbed 2x2 and rectangular
 // tensors. Full joint domains normally too large, so use exact local
 // subdictionary components induced by up to 3 sparse kernel columns.
 // Every subproblem keeps its actual original slices.
 function group(S,axis,d){let G=new Map();for(let t of S){let a=t[axis],u=t[(axis+1)%3],v=t[(axis+2)%3];if(!G.has(a))G.set(a,Array(d[(axis+1)%3]).fill(0));let M=G.get(a);for(let i=0;i<M.length;i++)if(u>>i&1)M[i]^=v;}return G;}
 let rowsOut=[];
 for(let [m,k,n] of [[2,2,2],[2,3,3],[3,3,3]]){
  let T=naive(m,k,n),d=[m*k,k*n,m*n],s={shape:[m,k,n],states:0,axes:0,eligible:0,domainSkipped:0,workSkipped:0,solved:0,improved:0,saved:0,work:0,entries:0,fullEligible:0,fullSolved:0,fullImproved:0};
  for(let t=0;t<12;t++){let S=T;for(let step=1;step<=240;step++){let C=flip(S);if(C.length===S.length)S=C;if(step%40)continue;audit(T,S,d);s.states++;
   for(let axis=0;axis<3;axis++){let G=group(S,axis,d),F=[...G.keys()].sort((a,b)=>a-b);if(F.length>30)continue;let K=kernel(F);if(!K.length||K.length>12)continue;s.axes++;let Q=optimize(F,K).best,mm=d[(axis+1)%3],nn=d[(axis+2)%3],M=F.map(x=>G.get(x));
    let tests=[{F,M,K:Q,full:true}],seen=new Set();
    for(let i=0;i<Q.length;i++)for(let j=i;j<Q.length;j++){if(i!==j&&!(Q[i]&Q[j]))continue;let mask=Q[i]|Q[j],indices=rg(F.length).filter(i=>mask>>i&1),f=indices.map(i=>F[i]),key=f.join(",");if(seen.has(key))continue;seen.add(key);tests.push({F:f,M:indices.map(i=>M[i]),K:kernel(f),full:false});}
    for(let z of tests.slice(0,24)){s.eligible++;s.fullEligible+=+z.full;let P=solve(z.F,z.M,z.K,mm,nn,100000);if(P.skip){s[P.skip+"Skipped"]++;continue;}s.solved++;s.fullSolved+=+z.full;s.work+=P.work;s.entries+=P.entries;let start=z.M.reduce((a,b)=>a+basis(b).length,0);if(P.best>start)throw Error("worse");if(P.best<start){s.improved++;s.saved+=start-P.best;s.fullImproved+=+z.full;if(fixtures.length<6)fixtures.push({shape:s.shape,axis,F:z.F,M:z.M,result:P.result,before:start,after:P.best});}}
   }
  }}rowsOut.push(s);
 }
 return {controls,rows:rowsOut,fixtures};
}
return test();
}
console.log(JSON.stringify(run(),null,2));
