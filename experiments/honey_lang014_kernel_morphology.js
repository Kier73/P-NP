// HONEY-LANG-014: sparse kernel coordinates and elimination morphology.
// Run: node experiments/honey_lang014_kernel_morphology.js
// GF(2), bitsets <=30 factors, kernel dimension <=12. Compare scrambled
// tree controls and natural MM plateau factor dictionaries. Enumerate
// kernel vectors for minimum-weight greedy basis, then elementary basis
// additions optimizing min-fill elimination work proxy at domain 16.
// Width is an upper bound, not exact treewidth. No runtime/MM rank claim.
// Verify nullspace and independence, plus full MM input tensors.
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
 let rowsOut=[],audits=0;
 function stats(name){return {name,count:0,nontrivial:0,skipped:0,widthReduced:0,workReduced:0,originalWidth:0,finalWidth:0,originalWeight:0,finalWeight:0,evals:0,largestD:0,examples:[]};}
 function collect(s,F,K){s.count++;if(!K.length)return;s.nontrivial++;s.largestD=Math.max(s.largestD,K.length);if(F.length>30||K.length>12){s.skipped++;return;}check(F,K);let z=optimize(F,K),a=z.original,b=z.final;s.widthReduced+=+(b.width<a.width);s.workReduced+=+(b.work<a.work);s.originalWidth+=a.width;s.finalWidth+=b.width;s.originalWeight+=a.weight;s.finalWeight+=b.weight;s.evals+=z.evals;audits+=2;if(b.work<a.work&&s.examples.length<3)s.examples.push({d:K.length,from:a,to:b,F,K,optimized:z.best});}
 for(let k of [4,6,8,10]){let s=stats("scrambled tree "+k);for(let t=0;t<32;t++){let edges=rg(k-1).map(i=>[Math.floor(i/2),i+1]),F=[...rg(k).map(i=>1<<i),...rg(k-1).map(i=>1<<(k+i)),...rg(k).map(i=>edges.reduce((v,[a,b],j)=>v^((a===i||b===i)?1<<(k+j):0),1<<i))],K=kernel(F);for(let i=0;i<8*k;i++){let a=rand(k),b=rand(k-1);if(b>=a)b++;K[a]^=K[b];}collect(s,F,K);}rowsOut.push(s);}
 for(let [m,k,n] of [[2,2,2],[2,3,3],[3,3,3],[4,4,4]]){let s=stats([m,k,n].join("x")),T=naive(m,k,n);for(let t=0;t<12;t++){let S=T;for(let step=1;step<=240;step++){let C=flip(S);if(C.length===S.length)S=C;if(step%40)continue;audit(T,S,[m*k,k*n,m*n]);audits++;for(let axis=0;axis<3;axis++){let F=[...new Set(S.map(x=>x[axis]))].sort((a,b)=>a-b);if(F.length>30){s.count++;s.skipped++;continue;}collect(s,F,kernel(F));}}}rowsOut.push(s);}
 return {rows:rowsOut,audits};
}
console.log(JSON.stringify(run(),null,2));
