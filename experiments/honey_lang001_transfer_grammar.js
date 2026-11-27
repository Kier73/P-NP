// HONEY-LANG-001: extract transferable local identities from reverse waves.
// Run: node experiments/honey_lang001_transfer_grammar.js
// GF(2). Train on rank-8 reverse neighbors of classical Strassen. Cancel
// unchanged terms, extract 3->2 and 4->3 identities, canonicalize under
// independent injective linear factor maps and term permutations.
// Match via incremental span isomorphisms and equality indexes. Each
// substitution is verified locally and full tensors audited. Compare
// exhaustive immediate-reduction baseline with baseline + learned
// grammar; extra matching work explicitly counted, not equal runtime.
// Natural states: 18 random plateau flips from conventional MM.
// Planted states: embed a depth-two training representation into a
// random subcube; in-distribution motif, held-out ambient geometry,
// not proof of transfer to unseen motif types. 32 trials per fixture.
// Search cap per fixture state 150000 candidate term probes. No new
// best-known MM rank or exponent. Flip graph arXiv:2212.01175.
function run(){
 const rg=n=>Array.from({length:n},(_,i)=>i),key=t=>t.join(","),cmp=(a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2],sort=S=>S.slice().sort(cmp),sk=S=>sort(S).map(key).join(";");
 function norm(S){S=S.filter(t=>t.every(Boolean));outer:while(true){for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++){let a=S[i],b=S[j],d=0,k=-1;for(let l=0;l<3;l++)if(a[l]!==b[l]){d++;k=l;}if(d<=1){let c=a.slice();if(d)c[k]^=b[k];else c[0]=0;S.splice(j,1);if(c.every(Boolean))S[i]=c;else S.splice(i,1);continue outer;}}return sort(S);}}
 function moves(S){let M=[];for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++)for(let k=0;k<3;k++)if(S[i][k]===S[j][k])M.push([i,j,k],[j,i,k]);return M;}
 function flip(S,[i,j,k]){let l=(k+1)%3,h=(k+2)%3,a=S[i].slice(),b=S[j].slice();a[l]^=b[l];b[h]^=a[h];let T=S.slice();T[i]=a;T[j]=b;return norm(T);}
 function verify(A,B,d){let T=new Uint8Array(d[0]*d[1]*d[2]);for(let [a,b,c] of [...A,...B])for(let i=0;i<d[0];i++)if(a>>i&1)for(let j=0;j<d[1];j++)if(b>>j&1)for(let k=0;k<d[2];k++)if(c>>k&1)T[(i*d[1]+j)*d[2]+k]^=1;if(T.some(Boolean))throw Error("tensor");}
 function naive(m,k,n){let S=[];for(let i=0;i<m;i++)for(let j=0;j<n;j++)for(let q=0;q<k;q++)S.push([1<<(i*k+q),1<<(q*n+j),1<<(i*n+j)]);return sort(S);}
 const seven=[9,12,1,8,3,5,10].map((u,i)=>[u,[9,1,10,5,8,3,12][i],[9,12,10,5,3,8,1][i]]);verify(seven,naive(2,2,2),[4,4,4]);
 let entries=new Map(),trainingAttempts=0;
 for(let i=0;i<7;i++)for(let a=0;a<3;a++)for(let x=1;x<16;x++)if(x!==seven[i][a]){
  let L=seven[i].slice(),R=L.slice();L[a]=x;R[a]^=x;let S=seven.filter((_,j)=>j!==i).concat([L,R]);
  for(let m of moves(S)){let C=flip(S,m);trainingAttempts++;if(C.length!==8)continue;let end=moves(C).map(m=>flip(C,m)).find(v=>v.length===7);if(end)entries.set(sk(C),{C,end});}
 }
 let map=new Map(entries),Q=[...entries.values()],expanded=0;
 // Entire first wave, then stop at depth two (not a storage cap).
 for(let {C,end} of [...Q])for(let m of moves(C)){let T=flip(C,m);expanded++;if(T.length!==8)continue;let k=sk(T);if(!map.has(k)){let v={C:T,end};map.set(k,v);Q.push(v);}}
 function* perms(a){if(!a.length){yield [];return;}for(let i=0;i<a.length;i++)for(let p of perms(a.filter((_,j)=>j!==i)))yield [a[i],...p];}
 function grammar(L,R){
  let best=null;
  for(let P of perms(L)){
   let maps=[new Map([[0,0]]),new Map([[0,0]]),new Map([[0,0]])],dims=[0,0,0];
   let lhs=P.map(t=>t.map((v,k)=>{let M=maps[k];if(!M.has(v)){let bit=1<<dims[k]++;for(let [x,y] of [...M])M.set(x^v,y^bit);}return M.get(v);}));
   let rhs=R.map(t=>t.map((v,k)=>maps[k].get(v)));
   if(rhs.some(t=>t.some(v=>v===undefined)))continue;
   // Choose connected ordering: each subsequent term shares a factor
   // with a predecessor if possible; then lexicographic canonical form.
   let connected=lhs.slice(1).every((t,i)=>lhs.slice(0,i+1).some(s=>s.some((v,k)=>v===t[k])));
   let tag=JSON.stringify(lhs);if(!best||Number(connected)>Number(best.connected)||connected===best.connected&&tag<best.tag)best={lhs,rhs,dims,tag,connected};
  }
  return best;
 }
 let rules=new Map(),sizes={},representatives={};
 for(let {C,end} of Q){let L=C.filter(a=>!end.some(b=>key(a)===key(b))),R=end.filter(a=>!C.some(b=>key(a)===key(b)));sizes[L.length]=(sizes[L.length]||0)+1;
  if(L.length>4)continue;let g=grammar(L,R);if(!g)continue;
  verify(g.lhs,g.rhs,g.dims);if(!rules.has(g.tag)){rules.set(g.tag,g);representatives[g.tag]={C,end};}
 }
 const dict=[...rules.values()].sort((a,b)=>a.lhs.length-b.lhs.length||a.tag.localeCompare(b.tag));
 function index(S){let I=[new Map(),new Map(),new Map()];for(let i=0;i<S.length;i++)for(let k=0;k<3;k++){let v=S[i][k],a=I[k].get(v)||[];a.push(i);I[k].set(v,a);}return I;}
 function match(S,g,w,cap){
  let I=index(S),used=new Set(),ids=[],found=null;
  function recur(j,M){
   if(j===g.lhs.length){found={ids:ids.slice(),rhs:g.rhs.map(t=>t.map((v,k)=>M[k].get(v)))};return true;}
   let t=g.lhs[j],cand=null;
   for(let k=0;k<3;k++)if(M[k].has(t[k])){let list=I[k].get(M[k].get(t[k]))||[];if(cand===null||list.length<cand.length)cand=list;}
   if(cand===null)cand=rg(S.length);
   for(let i of cand){if(used.has(i))continue;if(w.probes>=cap)return false;w.probes++;
    let N=M.slice(),ok=true;
    for(let k=0;k<3;k++){
     let a=t[k],b=S[i][k],P=M[k];
     if(P.has(a)){if(P.get(a)!==b){ok=false;break;}}
     else {if([...P.values()].includes(b)){ok=false;break;}let Q=new Map(P);for(let [x,y] of P)Q.set(x^a,y^b);N[k]=Q;}
    }
    if(!ok)continue;ids.push(i);used.add(i);if(recur(j+1,N))return true;ids.pop();used.delete(i);
   }return false;
  }
  recur(0,[new Map([[0,0]]),new Map([[0,0]]),new Map([[0,0]])]);return found;
 }
 function apply(S,g,w,cap,d){
  let m=match(S,g,w,cap);if(!m)return null;
  let before=m.ids.map(i=>S[i]);verify(before,m.rhs,d);w.cert++;
  return norm(S.filter((_,i)=>!m.ids.includes(i)).concat(m.rhs));
 }
 function greedy(S,w){for(let m of moves(S)){w.flips++;let T=flip(S,m);if(T.length<S.length)return T;}return null;}
 let seed=1973,rand=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n;};
 let rows=[],allAudits=0;
 for(let [m,k,n] of [[3,3,3],[2,3,4],[4,4,4],[3,4,5],[5,5,5]]){
  let d=[m*k,k*n,m*n],T=naive(m,k,n),N=T.length;
  for(let mode of ["natural","planted"]){
   let stats={trials:32,initialTerms:0,greedySaved:0,languageSaved:0,greedyHits:0,languageHits:0,languageExtra:0,probes:0,flips:0,certificates:0,capHits:0};
   for(let tr=0;tr<32;tr++){
    let S=T.slice();
    if(mode==="planted"){
     // One randomly selected actual 2x2x2 MM subcube, replaced by
     // a depth-two training representation, then embedded at arbitrary indices.
     let pick=n=>{let a=rand(n),b=rand(n-1);if(b>=a)b++;return [a,b];},I=pick(m),K=pick(k),J=pick(n);
     let rep=Q[entries.size+rand(Q.length-entries.size)].C;
     let embed=(v,a,b,stride)=>rg(4).reduce((s,i)=>s|((v>>i&1)?1<<(a[i>>1]*stride+b[i&1]):0),0);
     S=S.filter(([a,b])=>{let x=31-Math.clz32(a),y=31-Math.clz32(b);return !(I.includes(Math.floor(x/k))&&K.includes(x%k)&&J.includes(y%n));});
     S=sort(S.concat(rep.map(([a,b,c])=>[embed(a,I,K,k),embed(b,K,J,n),embed(c,I,J,n)])));
    }else{
     // Independently generated natural states, not library lookups.
     for(let step=0;step<18;step++){let M=moves(S);if(!M.length)break;let C=flip(S,M[rand(M.length)]);if(C.length===S.length)S=C;}
    }
    verify(S,T,d);allAudits++;
    let gw={flips:0},A=S;while(true){let C=greedy(A,gw);if(!C)break;A=C;}
    let w={probes:0,cert:0},B=A,limit=150000;
    // Language extends baseline rather than sacrificing its reductions.
    while(w.probes<limit){let found=null;
     for(let g of dict){found=apply(B,g,w,limit,d);if(found||w.probes>=limit)break;}
     if(!found)break;if(found.length>=B.length)throw Error("not smaller");B=found;
     while(true){let C=greedy(B,gw);if(!C)break;B=C;}
    }
    verify(A,T,d);verify(B,T,d);allAudits+=2;
    stats.initialTerms+=S.length;stats.greedySaved+=S.length-A.length;stats.languageSaved+=S.length-B.length;stats.greedyHits+=+(A.length<S.length);stats.languageHits+=+(B.length<S.length);stats.languageExtra+=+(B.length<A.length);stats.probes+=w.probes;stats.flips+=gw.flips;stats.certificates+=w.cert;stats.capHits+=+(w.probes>=limit);
   }rows.push({shape:[m,k,n],mode,...stats});
  }
 }
 return {trainingAttempts,expanded,trainingStates:Q.length,sizes,rules:dict.map(({lhs,rhs,dims,connected})=>({lhs,rhs,dims,connected})),rows,allAudits};
}
console.log(JSON.stringify(run(),null,2));
