// HONEY-LANG-005: procedural circuit grammar in GF(2).
// Run: node experiments/honey_lang005_circuit_grammar.js
// Group tensor terms by one factor a, combine remaining factors into
// a matrix M_a, refactor via GF(2) elimination. For a+b+c=0,
// toggle the same rank-one matrix X across all three groups. This
// preserves the full tensor. Select a reduction in total slice rank.
// Search rank-one updates from each slice's row/column span (capped
// at 31 nonzero vectors); no completeness claim beyond tested pool.
// Compare bounded one/two-flip search on same states. 1200 candidate
// toggles vs flip calls are different work units; exploratory wall
// time includes search, excludes audits and state generation.
// Warm start embeds known Strassen. Natural and warm plateau walks,
// independent local and full coefficient audits. No new known rank.
// Flip graph: https://arxiv.org/abs/2212.01175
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
   let stats={shape:[m,k,n],mode,states:0,one:0,two:0,procedural:0,exclusive:0,twoOnly:0,proceduralSaved:0,flipCalls:0,candidates:0,rankTests:0,caps:0,kind:{},proceduralMs:0,flipMs:0};
   for(let trial=0;trial<12;trial++){
    let S=mode==="warm"?warm(T,m,k,n):T;
    for(let step=1;step<=320;step++){let M=moves(S);if(!M.length)break;let C=flip(S,M[rand(M.length)]);if(C.length===S.length)S=C;if(step%40)continue;
     stats.states++;verify(S,T,d);audits++;
     let start=Date.now(),first=moves(S),one=null,two=null,calls=0;
     for(let a of first){let C=flip(S,a);calls++;if(C.length<S.length){one=C;break;}}
     if(!one)outer:for(let a of first){if(calls>=budget)break;let C=flip(S,a);calls++;for(let b of moves(C)){if(calls>=budget)break outer;let R=flip(C,b);calls++;if(R.length<S.length){two=R;break outer;}}}
     stats.flipMs+=Date.now()-start;stats.flipCalls+=calls;stats.one+=+!!one;stats.two+=+!!two;
     if(one||two){verify(one||two,T,d);audits++;}
     let w={candidates:0,rankTests:0};start=Date.now();let P=generate(S,d,w,budget);stats.proceduralMs+=Date.now()-start;stats.candidates+=w.candidates;stats.rankTests+=w.rankTests;stats.caps+=+(w.candidates>=budget);
     if(P){verify(P.before,P.after,d);verify(P.C,T,d);audits+=2;stats.procedural++;stats.proceduralSaved+=S.length-P.C.length;stats.kind[P.kind]=(stats.kind[P.kind]||0)+1;if(!one&&!two){stats.exclusive++;if(examples.length<8)examples.push({shape:[m,k,n],mode,rank:S.length,after:P.C.length,...P,C:undefined});}}
     else if(one||two)stats.twoOnly++;
    }
   }rows.push(stats);
  }
 }return {factorChecks,audits,budget,rows,examples};
}
console.log(JSON.stringify(run(),null,2));
