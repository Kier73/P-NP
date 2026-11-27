// HONEY-LANG-009: arbitrary-rank three/four-factor circuit search on MM.
// Run: node experiments/honey_lang009_full_tensor_circuits.js
// First run rank-one oracle; on miss, enumerate three-factor circuits
// (including absent third) and closed four-factor XOR dependencies.
// Certified pairwise rank/joint span/matching lower bound; affine
// support compression. Exact reduced search for <=12 bits and within
// 20000 total objective-evaluation budget per state. Skip larger spaces,
// report all exclusions/skips. Full tensor and local identity verified.
// No proof of global irreducibility, no new best-known MM rank/exponent.
// Timings single exploratory passes; not a controlled equal-time test.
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
 // Exhaustive factorization on all binary 3x3 matrices.
 let factorChecks=0;for(let z=0;z<512;z++){let M=rg(3).map(i=>(z>>(i*3))&7),F=factor(M),R=F.reduce((a,[u,v])=>outer(a,u,v),[0,0,0]);if(R.some((x,i)=>x!==M[i]))throw Error("factor");factorChecks++;}
 let seed=20261126,rand=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n;};
 let rows=[],audits=0,examples=[],budget=1200;
 for(let [m,k,n] of [[2,2,2],[2,3,3],[3,3,3],[3,4,4],[4,4,4]]){
  let T=naive(m,k,n),d=[m*k,k*n,m*n];
  for(let mode of ["naive","warm"]){
   let stats={shape:[m,k,n],mode,states:0,rankOneHits:0,extra:0,extra4:0,higherRank:0,rankOneCandidates:0,rankOneMs:0,generalMs:0,circuits:0,three:0,four:0,saturated:0,solved:0,exactNoGain:0,dimensionSkipped:0,budgetSkipped:0,evals:0,maxReduced:0};
   for(let trial=0;trial<8;trial++){
    let S=mode==="warm"?warm(T,m,k,n):T;
    for(let step=1;step<=320;step++){let M=moves(S);if(!M.length)break;let C=flip(S,M[rand(M.length)]);if(C.length===S.length)S=C;if(step%40)continue;
     stats.states++;verify(S,T,d);audits++;
     let v={candidates:0,rankTests:0,deltaAudits:0,prunedCircuits:0},t=Date.now(),P=fastGenerate(S,d,v,12000);
     stats.rankOneMs+=Date.now()-t;stats.rankOneCandidates+=v.candidates;
     if(P){verify(P.before,P.after,d);verify(P.C,T,d);audits+=2;stats.rankOneHits++;continue;}
     let w={circuits:0,bySize:{3:0,4:0},saturated:0,solved:0,exactNoGain:0,dimensionSkipped:0,budgetSkipped:0,evals:0,maxReduced:0};
     t=Date.now();let Q=generalGenerate(S,d,w,20000);stats.generalMs+=Date.now()-t;
     for(let k of ["circuits","saturated","solved","exactNoGain","dimensionSkipped","budgetSkipped","evals"])stats[k]+=w[k];
     stats.three+=w.bySize[3];stats.four+=w.bySize[4];stats.maxReduced=Math.max(stats.maxReduced,w.maxReduced);
     if(Q){verify(Q.before,Q.after,d);verify(Q.C,T,d);audits+=2;stats.extra++;stats.extra4+=+(Q.ks.length===4);stats.higherRank+=+(Q.updateRank>1);if(examples.length<12)examples.push({shape:[m,k,n],mode,beforeCount:S.length,afterCount:Q.C.length,axis:Q.axis,circuit:Q.ks,updateRank:Q.updateRank,reduced:[Q.r,Q.c],start:Q.start,best:Q.best,lower:Q.lower,before:Q.before,after:Q.after});}

    }
   }rows.push(stats);
  }
 }return {factorChecks,audits,budget,rows,examples};
}


console.log(JSON.stringify(run(),null,2));
