// HONEY-LANG-019: audit independent circuit optimality of actual MM successes.
// Run: node experiments/honey_lang019_direction_audit.js
// Reproduce HONEY-018; for accepted coupled motifs, independently
// compute three/four-factor lower bounds and attempt exact arbitrary
// common-update solves up to 16 reduced bits. Null means skipped.
// Retain complete before/after decomposition as regression fixture.
// Tests individual directions within motif only, not all possible
// factor dictionaries, algorithms or arbitrary transformations.
// No new known MM rank or exponent.
function run(){
 const rg=n=>Array.from({length:n},(_,i)=>i),cmp=(a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2];
 function norm(S){S=S.filter(t=>t.every(Boolean));outer:while(true){for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++){let a=S[i],b=S[j],d=0,k=-1;for(let l=0;l<3;l++)if(a[l]!==b[l]){d++;k=l;}if(d<=1){let c=a.slice();if(d)c[k]^=b[k];else c[0]=0;S.splice(j,1);if(c.every(Boolean))S[i]=c;else S.splice(i,1);continue outer;}}return S.sort(cmp);}}
 function moves(S){let M=[];for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++)for(let k=0;k<3;k++)if(S[i][k]===S[j][k])M.push([i,j,k],[j,i,k]);return M;}
 function flip(S,[i,j,k]){let l=(k+1)%3,h=(k+2)%3,a=S[i].slice(),b=S[j].slice();a[l]^=b[l];b[h]^=a[h];let T=S.slice();T[i]=a;T[j]=b;return norm(T);}
 function verify(A,B,d){let T=new Uint8Array(d.reduce((a,b)=>a*b,1));for(let [a,b,c] of [...A,...B])for(let i=0;i<d[0];i++)if(a>>i&1)for(let j=0;j<d[1];j++)if(b>>j&1)for(let k=0;k<d[2];k++)if(c>>k&1)T[(i*d[1]+j)*d[2]+k]^=1;if(T.some(Boolean))throw Error("tensor");}
 function factor(M){let piv=new Map(),us=[],vs=[];for(let i=0;i<M.length;i++){let v=M[i],coeff=0;for(let [p,j] of piv)if(v>>p&1){v^=vs[j];coeff^=1<<j;}if(v){let j=vs.length,p=31-Math.clz32(v);piv.set(p,j);vs.push(v);us.push(0);coeff^=1<<j;}for(let j=0;j<us.length;j++)if(coeff>>j&1)us[j]|=1<<i;}
 // insertion order elimination is valid even if pivots aren't sorted:
 // each later basis vector is zero on all earlier pivot coordinates.
 return vs.map((v,i)=>[us[i],v]);}
 function outer(M,u,v){return M.map((x,i)=>x^((u>>i&1)?v:0));}
 function rank(M){return factor(M).length;}
 function groups(S,d,axis){let l=(axis+1)%3,h=(axis+2)%3,G=new Map();
 for(let t of S){let a=t[axis];if(!G.has(a))G.set(a,{terms:[],M:Array(d[l]).fill(0)});let g=G.get(a);g.terms.push(t);g.M=outer(g.M,t[l],t[h]);}
 for(let g of G.values()){g.F=factor(g.M);g.r=g.F.length;}return G;}
 function makeTerm(axis,a,u,v){let t=[0,0,0];t[axis]=a;t[(axis+1)%3]=u;t[(axis+2)%3]=v;return t;}
 function span(vs){let s=new Set([0]);for(let v of vs){if(s.size>=32)break;for(let x of [...s])s.add(x^v);}s.delete(0);return [...s];}
 function generate(S,d,w,budget){
  let best=null;
  for(let axis=0;axis<3;axis++){
   let G=groups(S,d,axis),keys=[...G.keys()].sort((a,b)=>a-b),l=(axis+1)%3,h=(axis+2)%3;
   // Canonical refactorization alone is a generated identity.
   for(let [a,g] of G){if(g.r<g.terms.length){let C=norm(S.filter(t=>t[axis]!==a).concat(g.F.map(([u,v])=>makeTerm(axis,a,u,v))));return {C,axis,kind:"slice",before:g.terms,after:g.F.map(([u,v])=>makeTerm(axis,a,u,v))};}}
   let circuits=[],seen=new Set();
   for(let i=0;i<keys.length;i++)for(let j=i+1;j<keys.length;j++){let a=keys[i],b=keys[j],c=a^b,k=[a,b,c].sort((a,b)=>a-b),tag=k.join(",");if(seen.has(tag))continue;seen.add(tag);circuits.push(k);}
   // Existing triple circuits prioritized. Missing third group permitted.
   circuits.sort((a,b)=>b.filter(x=>G.has(x)).length-a.filter(x=>G.has(x)).length);
   for(let ks of circuits){
    let gs=ks.map(a=>G.get(a)||{M:Array(d[l]).fill(0),F:[],r:0,terms:[]}),before=gs.flatMap(g=>g.terms),r=gs.reduce((s,g)=>s+g.r,0);
    let uv=gs.flatMap(g=>g.F),U=span(uv.map(t=>t[0])),V=span(uv.map(t=>t[1]));
    // Rank-one toggles that can reduce at least one slice rank must lie
    // in that slice's row and column spaces. Use per-slice spans instead
    // of full ambient cross product, capped at 31 nonzero vectors each.
    let pool=new Map();
    for(let g of gs){for(let u of span(g.F.map(t=>t[0])))for(let v of span(g.F.map(t=>t[1])))pool.set(`${u},${v}`,[u,v]);}
    for(let [u,v] of pool.values()){
     if(w.candidates>=budget)return best;
     w.candidates++;let F=gs.map(g=>factor(outer(g.M,u,v))),s=F.reduce((z,f)=>z+f.length,0);w.rankTests+=3;
     if(s<r){let after=F.flatMap((f,i)=>f.map(([x,y])=>makeTerm(axis,ks[i],x,y))),C=norm(S.filter(t=>!ks.includes(t[axis])).concat(after));
      if(C.length>=S.length)throw Error("rank");
      return {C,axis,kind:gs.every(g=>g.r)?"closed circuit":"open circuit",before,after,circuit:ks,u,v,r,s};
     }
    }
   }
  }return best;
 }
 function fastGenerate(S,d,w,budget){
 function coords(basis){let M=new Map([[0,0]]);for(let i=0;i<basis.length;i++){if(M.size>=256)break;for(let [v,c] of [...M])M.set(v^basis[i],c^(1<<i));}return M;}
 function parity(v){let x=0;while(v){x^=1;v&=v-1;}return x;}
 function delta(g,u,v){let a=g.U.get(u),b=g.V.get(v);if(a===undefined&&b===undefined)return 1;if(a===undefined||b===undefined)return 0;return -parity(a&b);}
 // Coordinate tables are complete only when factor rank <=8.
 // For larger slices use direct elimination to keep rank deltas exact.
 function change(g,u,v){return g.r>8?factor(outer(g.M,u,v)).length-g.r:delta(g,u,v);}
 for(let axis=0;axis<3;axis++){
  let G=groups(S,d,axis),keys=[...G.keys()].sort((a,b)=>a-b),l=(axis+1)%3;
  for(let [a,g] of G){if(g.r<g.terms.length){let after=g.F.map(([u,v])=>makeTerm(axis,a,u,v));return {C:norm(S.filter(t=>t[axis]!==a).concat(after)),axis,kind:"slice",before:g.terms,after};}
   g.U=coords(g.F.map(t=>t[0]));g.V=coords(g.F.map(t=>t[1]));
  }
  const empty={M:Array(d[l]).fill(0),F:[],r:0,terms:[],U:new Map([[0,0]]),V:new Map([[0,0]])};
  let circuits=[],seen=new Set();
  for(let i=0;i<keys.length;i++)for(let j=i+1;j<keys.length;j++){let a=keys[i],b=keys[j],k=[a,b,a^b].sort((a,b)=>a-b),tag=k.join(",");if(seen.has(tag))continue;seen.add(tag);circuits.push(k);}
  circuits.sort((a,b)=>b.filter(x=>G.has(x)).length-a.filter(x=>G.has(x)).length);
  for(let ks of circuits){
   let gs=ks.map(a=>G.get(a)||empty),before=gs.flatMap(g=>g.terms),r=gs.reduce((s,g)=>s+g.r,0),pool=new Map(),active=gs.filter(g=>g.r);
   if(active.length===2&&active.every(g=>g.r<=8)){
    // Missing third slice costs +1, so both original ranks must fall.
    let [a,b]=active;
    let U=[...a.U.keys()].filter(u=>u&&b.U.has(u)),V=[...a.V.keys()].filter(v=>v&&b.V.has(v));
    for(let u of U)for(let v of V)pool.set(`${u},${v}`,[u,v]);
    w.prunedCircuits+=+(pool.size===0);
   }else for(let g of active)for(let u of span(g.F.map(t=>t[0])))for(let v of span(g.F.map(t=>t[1])))pool.set(`${u},${v}`,[u,v]);
   for(let [u,v] of pool.values()){
    if(w.candidates>=budget)return null;
    w.candidates++;let dd=gs.map(g=>change(g,u,v));w.rankTests+=3;
    // independently audit sampled prediction, plus every accepted update.
    if(w.candidates%127===1||dd.reduce((a,b)=>a+b,0)<0){for(let i=0;i<3;i++)if(factor(outer(gs[i].M,u,v)).length-gs[i].r!==dd[i])throw Error("rank delta");w.deltaAudits+=3;}
    let s=r+dd.reduce((a,b)=>a+b,0);
    if(s<r){let F=gs.map(g=>factor(outer(g.M,u,v))),after=F.flatMap((f,i)=>f.map(([x,y])=>makeTerm(axis,ks[i],x,y))),C=norm(S.filter(t=>!ks.includes(t[axis])).concat(after));if(C.length>=S.length)throw Error("rank");return {C,axis,kind:active.length===3?"closed circuit":"open circuit",before,after,circuit:ks,u,v,r,s};}
   }
  }
 }return null;
}
 function xor(A,B){return A.map((x,i)=>x^B[i]);}
 function transpose(A,n){return rg(n).map(j=>A.reduce((v,x,i)=>v|((x>>j&1)<<i),0));}
 function basis(vs){let out=[],p=new Map();for(let x of vs){let v=x;for(let [b,y] of p)if(v>>b&1)v^=y;if(v){p.set(31-Math.clz32(v),v);out.push(x);}}return out;}
 function encode(v,B){let p=new Map();for(let i=0;i<B.length;i++){let x=B[i],c=1<<i;for(let [b,[y,z]] of p)if(x>>b&1){x^=y;c^=z;}p.set(31-Math.clz32(x),[x,c]);}let c=0;for(let [b,[y,z]] of p)if(v>>b&1){v^=y;c^=z;}if(v)throw Error("not in span");return c;}
 function reduce(A,n){
  let anchor=A[0],D=A.map(M=>xor(M,anchor)),U=basis(D.flatMap(M=>transpose(M,n))),V=basis(D.flat());
  let r=U.length,c=V.length;
  let small=D.map(M=>transpose(transpose(M,n).map(u=>encode(u,U)),r).map(v=>encode(v,V)));
  function lift(X){let mid=X.map(v=>V.reduce((a,b,j)=>a^((v>>j&1)?b:0),0));return rg(anchor.length).map(i=>mid.reduce((v,x,j)=>v^((U[j]>>i&1)?x:0),0));}
  if(small.some((M,i)=>xor(lift(M),D[i]).some(Boolean)))throw Error("lift");
  return {anchor,D,U,V,r,c,small,lift};
 }
 function bounds(D,n){
  let s=D.length,dist=[];for(let i=0;i<s;i++)for(let j=i+1;j<s;j++)dist.push(rank(xor(D[i],D[j])));
  let pair=Math.ceil(dist.reduce((a,b)=>a+b,0)/(s-1));
  let joint=Math.max(rank(D.flat()),rank(D.flatMap(M=>transpose(M,n))));
  let even=0;if(s===4){let [a,b,c,d,e,f]=dist;even=Math.max(a+f,b+e,c+d,rank(D.reduce(xor)));}
  return {pair,joint,even,L:Math.max(pair,joint,even)};
 }
 function exact(A,n,cap){
  let z=reduce(A,n),{r,c,small}=z,b=bounds(z.D,n),start=A.reduce((s,M)=>s+rank(M),0);
  if(r*c>cap)return {r,c,b,start,skipped:true};
  let N=2**(r*c),best=Infinity,choice=null,evals=0;
  for(let mask=0;mask<N;mask++){
   let X=rg(r).map(i=>(mask>>>(i*c))&((1<<c)-1)),cost=small.reduce((s,M)=>s+rank(xor(M,X)),0);evals++;
   if(cost<best){best=cost;choice=X;}
   if(best===b.L)break;
  }
  let update=xor(z.lift(choice),z.anchor),actual=A.reduce((s,M)=>s+rank(xor(M,update)),0);
  if(actual!==best||best<b.L||best>start)throw Error("optimum");
  return {r,c,b,start,best,update,evals,fullSpace:N};
 }

function generalGenerate(S,d,w,cap){
 for(let axis=0;axis<3;axis++){
  let G=groups(S,d,axis),keys=[...G.keys()].sort((a,b)=>a-b),l=(axis+1)%3,h=(axis+2)%3,zero={M:Array(d[l]).fill(0),terms:[],r:0};
  let circuits=[],seen=new Set(),pairs=new Map();
  const add=ks=>{ks=ks.slice().sort((a,b)=>a-b);let k=ks.join(",");if(!seen.has(k)){seen.add(k);circuits.push(ks);}};
  for(let i=0;i<keys.length;i++)for(let j=i+1;j<keys.length;j++){
   let a=keys[i],b=keys[j],c=a^b;add([a,b,c]);
   let p=pairs.get(c)||[];for(let [x,y] of p)if(a!==x&&a!==y&&b!==x&&b!==y)add([a,b,x,y]);p.push([a,b]);pairs.set(c,p);
  }
  // Prioritize closed circuits and larger dependencies, then by size.
  circuits.sort((a,b)=>b.filter(x=>G.has(x)).length-a.filter(x=>G.has(x)).length||a.length-b.length);
  for(let ks of circuits){
   if(ks.reduce((a,b)=>a^b,0)!==0)throw Error("circuit");
   let gs=ks.map(a=>G.get(a)||zero),M=gs.map(g=>g.M),start=gs.reduce((s,g)=>s+g.r,0),D=M.map(A=>xor(A,M[0])),b=bounds(D,d[h]);w.circuits++;w.bySize[ks.length]++;
   if(b.L>start)throw Error("bound");
   if(b.L===start){w.saturated++;continue;}
   let r=rank(D.flatMap(A=>transpose(A,d[h]))),c=rank(D.flat());w.maxReduced=Math.max(w.maxReduced,r*c);
   if(r*c>12){w.dimensionSkipped++;continue;}
   let N=2**(r*c);if(w.evals+N>cap){w.budgetSkipped++;continue;}
   let z=exact(M,d[h],12);w.evals+=z.evals;w.solved++;
   if(z.best===start){w.exactNoGain++;continue;}
   let before=gs.flatMap(g=>g.terms),after=gs.flatMap((g,i)=>factor(xor(g.M,z.update)).map(([u,v])=>makeTerm(axis,ks[i],u,v))),C=norm(S.filter(t=>!ks.includes(t[axis])).concat(after));
   if(C.length>=S.length)throw Error("rank");
   return {C,before,after,axis,ks,updateRank:rank(z.update),r:z.r,c:z.c,lower:z.b.L,start,best:z.best};
  }
 }
 return null;
}

 function naive(m,k,n){let S=[];for(let i=0;i<m;i++)for(let j=0;j<n;j++)for(let q=0;q<k;q++)S.push([1<<(i*k+q),1<<(q*n+j),1<<(i*n+j)]);return S.sort(cmp);}
 function warm(T,m,k,n){const U=[9,12,1,8,3,5,10],V=[9,1,10,5,8,3,12],D=[9,12,10,5,3,8,1],emb=(v,stride)=>rg(4).reduce((s,i)=>s|((v>>i&1)<<((i>>1)*stride+(i&1))),0);
 return T.filter(([a,b])=>{let x=31-Math.clz32(a),y=31-Math.clz32(b);return !(Math.floor(x/k)<2&&x%k<2&&y%n<2);}).concat(U.map((u,i)=>[emb(u,k),emb(V[i],n),emb(D[i],n)])).sort(cmp);}

const zero=n=>Array(n).fill(0);
 function apply(A,B){return A.map(a=>B.reduce((s,b,i)=>s^((a>>i&1)?b:0),0));}
 function unpack(x,r,c){return rg(r).map(i=>(x>>>(i*c))&((1<<c)-1));}
 function idempotents(r){let out=[];for(let x=0;x<2**(r*r);x++){let P=unpack(x,r,r);if(!xor(apply(P,P),P).some(Boolean))out.push(P);}return out;}
 // Generate projections by splitting the vector space into image and
 // kernel. Enumerate independent subspaces using canonical row bases.
 function subspaces(r){
  let levels=[[[]]],seen=new Set([""]);for(let k=0;k<r;k++){let next=[];for(let B of levels[k])for(let v=1;v<1<<r;v++){let a=[...B,v];for(let i=0,j=0;j<r;j++){let p=i;while(p<a.length&&!(a[p]>>j&1))p++;if(p===a.length)continue;[a[i],a[p]]=[a[p],a[i]];for(let l=0;l<a.length;l++)if(l!==i&&(a[l]>>j&1))a[l]^=a[i];i++;}a=a.filter(Boolean);if(a.length!==k+1)continue;let key=a.join(",");if(!seen.has(key)){seen.add(key);next.push(a);}}levels.push(next);}return levels;
 }
 function projections(r){
  let S=subspaces(r),out=[],pairs=0;
  for(let k=0;k<=r;k++)for(let U of S[k])for(let V of S[r-k]){
   pairs++;let B=[...U,...V];if(rank(B)!==r)continue;
   // Coordinates by full span enumeration, then map standard column
   // basis to its U component; return row masks of projection.
   let pts=[0];for(let b of B)pts=pts.concat(pts.map(x=>x^b));
   let P=zero(r);for(let j=0;j<r;j++){let a=pts.indexOf(1<<j),u=U.reduce((s,v,i)=>s^((a>>i&1)?v:0),0);for(let i=0;i<r;i++)P[i]|=(u>>i&1)<<j;}
   if(xor(apply(P,P),P).some(Boolean))throw Error("projection");out.push(P);
  }
  if(new Set(out.map(x=>x.join(","))).size!==out.length)throw Error("duplicate");
  return {out,pairs,subspaces:S.map(x=>x.length)};
 }

 const projectionCache=new Map();
 function interval(A,B,r){
  if(!projectionCache.has(r))projectionCache.set(r,projections(r).out);
  let F=factor(xor(A,B)),U=F.map(x=>x[0]),V=F.map(x=>x[1]),UR=rg(A.length).map(i=>U.reduce((s,u,j)=>s|((u>>i&1)<<j),0));
  return projectionCache.get(r).map(P=>xor(A,apply(apply(UR,P),V)));
 }
 function joint(M,n,w,cap=8){
 let [A,B,C,D,E]=M, r0=M.map(rank),start=r0.reduce((s,x)=>s+x,0);
 const add=(...xs)=>xs.reduce(xor), invariant=[add(A,B,D),add(B,C),add(D,E)];
 // A' + B' + D', B'+C', D'+E' invariant (factor labels
 // A=a, B=b, C=a+b, D=d, E=a+d actually use A+C+E).
 invariant[0]=add(A,C,E);
 const masks=[0,21,6,19,24,13,30,11]; // computed below, not trusted
 let constraints=[];
 for(let z=1;z<8;z++){
  let inds=[1,2,3,4,5].map((v,i)=>[v,i]).filter(([v])=>{let x=v&z,p=0;while(x){p^=1;x&=x-1;}return p;}).map(x=>x[1]);
  let R=inds.map(i=>M[i]).reduce(xor);
  constraints.push({inds,r:rank(R)});
 }
 let L=Math.max(rank(invariant.flat()),rank(invariant.flatMap(x=>transpose(x,n))),...constraints.map(x=>x.r));
 if(L>start)throw Error("bound");
 // Integer rank allocation feasibility. Branch on 5 nonnegative ranks.
 function feasible(total){
  let alloc=Array(5).fill(0);
  function rec(i,left){
   for(let {inds,r} of constraints){let have=inds.reduce((s,j)=>s+(j<i?alloc[j]:0),0);if(have+(inds.some(j=>j>=i)?left:0)<r)return false;}
   if(i===5)return true;
   for(let a=0;a<=Math.min(left,M[0].length,n);a++){alloc[i]=a;if(rec(i+1,left-a))return true;}return false;
  }return rec(0,total);
 }
 while(L<start&&!feasible(L))L++;
 if(L===start){w.saturated++;return null;}
 // Restrict X to J(B,C), Y to J(D,E) without loss: each
 // coordinate affects exactly two private costs and one shared cost.
 let p=rank(xor(B,C)),q=rank(xor(D,E)),counts=[1,2,8,58,802,20834];
 w.maxBits=Math.max(w.maxBits,p*p+q*q);
 if(p>5||q>5||counts[p]*counts[q]>100000){w.skipped++;return null;}
 let Xs=interval(B,C,p),Ys=interval(D,E,q),best=start,bx=null,by=null;
 w.siteCount=(w.siteCount||0)+Xs.length+Ys.length;
 outer:for(let X of Xs)for(let Y of Ys){let score=p+q+rank(add(A,X,Y));w.pairs++;if(score<best){best=score;bx=X;by=Y;if(best===L)break outer;}}
 w.solved++;
 if(best===start)return null;
 let X=bx,Y=by,out=[add(A,X,Y),add(B,X),add(C,X),add(D,Y),add(E,Y)];
 if(out.reduce((s,x)=>s+rank(x),0)!==best||best<L)throw Error("joint result");
 return {out,start,best,L,r:p,c:q,X,Y};
}
function runJoint(){
 let seed=61423,rand=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n;};
 function work(){return {saturated:0,skipped:0,solved:0,pairs:0,maxBits:0,siteCount:0};}
 let control={trials:1024,hit:0,miss:0,checks:0,...work()};
 for(let i=0;i<1024;i++){
  let M=rg(5).map(()=>rg(2).map(()=>rand(4))),start=M.reduce((s,x)=>s+rank(x),0),best=start;
  for(let x=0;x<16;x++)for(let y=0;y<16;y++){let X=[x&3,x>>2],Y=[y&3,y>>2],out=[xor(xor(M[0],X),Y),xor(M[1],X),xor(M[2],X),xor(M[3],Y),xor(M[4],Y)];best=Math.min(best,out.reduce((s,x)=>s+rank(x),0));}
  let z=joint(M,2,control);if((z?.best??start)!==best)throw Error("brute mismatch");control.checks++;control.hit+=+!!z;
 }
 let rows=[],examples=[],directionChecks=[];
 for(let [m,k,n] of [[2,2,2],[2,3,3],[3,3,3],[4,4,4]])for(let mode of ["naive","warm"]){
  let T=naive(m,k,n),d=[m*k,k*n,m*n],stats={shape:[m,k,n],mode,states:0,eligible:0,examined:0,omitted:0,hits:0,saved:0,rankOneHits:0,jointOnly:0,...work(),audits:0};
  for(let trial=0;trial<8;trial++){
   let S=mode==="warm"?warm(T,m,k,n):T;
   for(let step=1;step<=240;step++){
    let moves0=moves(S);if(!moves0.length)break;let C=flip(S,moves0[rand(moves0.length)]);if(C.length===S.length)S=C;if(step%40)continue;
    verify(S,T,d);stats.audits++;stats.states++;
    let candidates=[];
    for(let axis=0;axis<3;axis++){
     let G=groups(S,d,axis),keys=[...G.keys()].sort((a,b)=>a-b),l=(axis+1)%3,h=(axis+2)%3;
     let zero={M:Array(d[l]).fill(0),terms:[],r:0};
     for(let a of keys){
      let P=[],seen=new Set();
      for(let b of keys){if(a===b)continue;let c=a^b,tag=[b,c].sort((a,b)=>a-b).join(",");if(seen.has(tag))continue;seen.add(tag);P.push([b,c]);}
      for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++){
       let ks=[a,...P[i],...P[j]];if(new Set(ks).size!==5)continue;
       let gs=ks.map(x=>G.get(x)||zero),active=gs.filter(x=>x.r).length;if(active<4)continue;
       candidates.push({axis,ks,gs,h,active,score:gs.reduce((s,g)=>s+g.r,0)});
      }
     }
    }
    stats.eligible+=candidates.length;
    candidates.sort((a,b)=>b.active-a.active||a.score-b.score);
    // At most 128 overlapping motifs per state; not exhaustive.
    const sample=candidates.slice(0,128);stats.omitted+=candidates.length-sample.length;
    for(let {axis,ks,gs,h} of sample){
     stats.examined++;let z=joint(gs.map(g=>g.M),d[h],stats,8);if(!z)continue;
     let before=gs.flatMap(g=>g.terms),after=z.out.flatMap((M,i)=>factor(M).map(([u,v])=>makeTerm(axis,ks[i],u,v))),C=norm(S.filter(t=>!ks.includes(t[axis])).concat(after));
     verify(before,after,d);verify(C,T,d);stats.audits+=2;if(C.length>=S.length)throw Error("not improved");
     let w={candidates:0,rankTests:0,deltaAudits:0,prunedCircuits:0},p=fastGenerate(S,d,w,12000);
     stats.hits++;stats.saved+=S.length-C.length;stats.rankOneHits+=+!!p;stats.jointOnly+=+!p;
     let [A,B,C0,D,E]=gs.map(g=>g.M),R=rank,tri=(a,b,c)=>Math.ceil((R(xor(a,b))+R(xor(a,c))+R(xor(b,c)))/2);
     let original=[A,B,C0,D,E],rr=original.map(R),L4=Math.max(R(xor(B,C0))+R(xor(D,E)),R(xor(B,D))+R(xor(C0,E)),R(xor(B,E))+R(xor(C0,D)),R([B,C0,D,E].reduce(xor)));
     let starts=[rr[0]+rr[1]+rr[2],rr[0]+rr[3]+rr[4],rr[1]+rr[2]+rr[3]+rr[4]],lower=[tri(A,B,C0),tri(A,D,E),L4];
     let exacts=[];
     for(let ids of [[0,1,2],[0,3,4],[1,2,3,4]]){
      let ms=ids.map(i=>original[i]),q=exact(ms,d[h],16);
      exacts.push(q.skipped?null:q.best);
     }
     directionChecks.push({shape:[m,k,n],mode,axis,ks,rankOneFound:!!p,start:S.length,end:C.length,starts,lower,exacts,allSaturated:starts.every((x,i)=>x===lower[i]),allExact:starts.every((x,i)=>x===exacts[i]),before:S,after:C});

     if(examples.length<10)examples.push({shape:[m,k,n],mode,ks,axis,before:S.length,after:C.length,local:[z.start,z.best],peripheralRanks:[z.r,z.c],rankOneFound:!!p});
     break;
    }
   }
  }rows.push(stats);
 }
 return {control,rows,examples,directionChecks};
}
return runJoint();
}
console.log(JSON.stringify(run(),null,2));
