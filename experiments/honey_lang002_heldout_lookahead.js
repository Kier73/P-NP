// HONEY-LANG-002: held-out natural plateau states vs exhaustive two-step search.
// Run: node experiments/honey_lang002_heldout_lookahead.js
// Frozen dictionary from HONEY-LANG-001; independently reverify its
// coefficient identities. Generate natural GF(2) rank-preserving
// random walks from naive MM, seeds 101..112; 320 steps, sample every 16.
// Skip states with an immediate reduction. Compare dictionary lookup
// against all first flips + indexed immediate reduction. Each returned
// scheme verified against full target tensor. Counts are candidate
// term probes / oriented move scans / actual first flips, not equivalent
// machine operations or wall-clock timing. No new known rank claim.
function run(){
 const rg=n=>Array.from({length:n},(_,i)=>i),cmp=(a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2];
 const raw=[
 [[[1,1,1],[1,2,2],[2,1,3]],[[1,3,2],[3,1,3]]],
 [[[1,1,1],[1,2,2],[2,3,1]],[[1,2,3],[3,3,1]]],
 [[[1,1,1],[2,1,2],[3,2,1]],[[3,3,1],[2,1,3]]],
 [[[1,1,1],[1,2,2],[2,1,4],[2,4,7]],[[1,3,2],[2,5,7],[3,1,3]]],
 [[[1,1,1],[1,2,2],[2,1,4],[3,4,3]],[[1,3,2],[3,5,3],[2,1,7]]],
 [[[1,1,1],[1,2,2],[2,1,4],[4,2,7]],[[1,3,5],[3,1,4],[5,2,7]]],
 [[[1,1,1],[1,2,2],[2,1,4],[4,3,5]],[[1,2,7],[3,1,4],[5,3,5]]],
 [[[1,1,1],[1,2,2],[2,3,4],[2,4,5]],[[2,7,5],[1,2,3],[3,3,1]]],
 [[[1,1,1],[1,2,2],[2,3,4],[3,4,1]],[[1,2,3],[3,7,1],[2,3,5]]],
 [[[1,1,1],[1,2,2],[2,4,1],[2,7,4]],[[1,2,3],[2,7,5],[3,3,1]]],
 [[[1,1,1],[1,2,2],[2,4,1],[4,5,3]],[[1,7,2],[3,4,1],[5,5,3]]],
 [[[1,1,1],[1,2,2],[2,4,1],[4,7,2]],[[1,5,3],[3,4,1],[5,7,2]]],
 [[[1,1,1],[2,1,2],[3,2,4],[4,2,5]],[[3,3,1],[2,1,3],[7,2,5]]],
 [[[1,1,1],[2,1,2],[3,2,4],[4,3,1]],[[3,2,5],[2,1,3],[7,3,1]]],
 [[[1,1,1],[2,1,2],[4,2,1],[5,4,3]],[[5,5,3],[4,3,1],[7,1,2]]],
 [[[1,1,1],[2,1,2],[4,2,1],[7,2,4]],[[7,2,5],[3,3,1],[2,1,3]]],
 [[[1,1,1],[2,1,2],[4,2,1],[7,4,2]],[[4,3,1],[7,5,2],[5,1,3]]],
 [[[1,1,1],[2,2,1],[3,4,2],[4,5,2]],[[3,1,3],[2,3,1],[7,5,2]]]];
 function verify(A,B,d){let T=new Uint8Array(d[0]*d[1]*d[2]);for(let [a,b,c] of [...A,...B])for(let i=0;i<d[0];i++)if(a>>i&1)for(let j=0;j<d[1];j++)if(b>>j&1)for(let k=0;k<d[2];k++)if(c>>k&1)T[(i*d[1]+j)*d[2]+k]^=1;if(T.some(Boolean))throw Error("tensor");}
 for(let [L,R] of raw)verify(L,R,[3,3,3]);
 function norm(S){S=S.filter(t=>t.every(Boolean));outer:while(true){for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++){let a=S[i],b=S[j],d=0,k=-1;for(let l=0;l<3;l++)if(a[l]!==b[l]){d++;k=l;}if(d<=1){let c=a.slice();if(d)c[k]^=b[k];else c[0]=0;S.splice(j,1);if(c.every(Boolean))S[i]=c;else S.splice(i,1);continue outer;}}return S.sort(cmp);}}
 function moves(S){let M=[];for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++)for(let k=0;k<3;k++)if(S[i][k]===S[j][k])M.push([i,j,k],[j,i,k]);return M;}
 function changed(S,[i,j,k]){let l=(k+1)%3,h=(k+2)%3,a=S[i].slice(),b=S[j].slice();a[l]^=b[l];b[h]^=a[h];return [a,b];}
 function flip(S,m){let T=S.slice(),[a,b]=changed(S,m);T[m[0]]=a;T[m[1]]=b;return norm(T);}
 function index(S){let I=[new Map(),new Map(),new Map()];for(let i=0;i<S.length;i++)for(let k=0;k<3;k++){let x=S[i][k],a=I[k].get(x)||[];a.push(i);I[k].set(x,a);}return I;}
 function immediate(S,w){let I=[new Map(),new Map(),new Map()],M=moves(S),key=(t,k)=>`${t[(k+1)%3]},${t[(k+2)%3]}`;
  for(let i=0;i<S.length;i++)for(let k=0;k<3;k++){let x=key(S[i],k),a=I[k].get(x)||[];a.push(i);I[k].set(x,a);}
  for(let m of M){w.scan++;let [i,j]=m,[a,b]=changed(S,m);
   if([a,b].some(t=>!t.every(Boolean)||I.some((map,k)=>(map.get(key(t,k))||[]).some(q=>q!==i&&q!==j)))){let T=flip(S,m);if(T.length>=S.length)throw Error("immediate prediction");return T;}
  }return null;
 }
 function two(S,w){let z=immediate(S,w);if(z)return z;for(let m of moves(S)){w.flips++;let C=flip(S,m);if(C.length<S.length)return C;z=immediate(C,w);if(z)return z;}return null;}
 function grammar(S,w){
  let I=index(S),limit=100000;
  for(let [L,R] of raw){let ids=[],used=new Set();
   function recur(j,M){
    if(j===L.length){let out=R.map(t=>t.map((v,k)=>M[k].get(v)));return {ids:ids.slice(),out};}
    let t=L[j],cand=null;
    for(let k=0;k<3;k++)if(M[k].has(t[k])){let a=I[k].get(M[k].get(t[k]))||[];if(cand===null||a.length<cand.length)cand=a;}
    if(cand===null)cand=rg(S.length);
    for(let i of cand){if(used.has(i))continue;if(w.probes>=limit)return null;w.probes++;let N=M.slice(),ok=true;
     for(let k=0;k<3;k++){let a=t[k],b=S[i][k],P=M[k];if(P.has(a)){if(P.get(a)!==b){ok=false;break;}}else{if([...P.values()].includes(b)){ok=false;break;}let Q=new Map(P);for(let [x,y] of P)Q.set(x^a,y^b);N[k]=Q;}}
     if(ok){used.add(i);ids.push(i);let z=recur(j+1,N);if(z)return z;ids.pop();used.delete(i);}
    }return null;
   }
   let z=recur(0,[new Map([[0,0]]),new Map([[0,0]]),new Map([[0,0]])]);
   if(z){return norm(S.filter((_,i)=>!z.ids.includes(i)).concat(z.out));}
  }return null;
 }
 let rows=[],audits=0;
 for(let [m,k,n] of [[2,2,2],[2,2,3],[2,3,3],[3,3,3],[4,4,4]]){
  let T=[];for(let i=0;i<m;i++)for(let j=0;j<n;j++)for(let t=0;t<k;t++)T.push([1<<(i*k+t),1<<(t*n+j),1<<(i*n+j)]);
  T.sort(cmp);let d=[m*k,k*n,m*n],stats={shape:[m,k,n],sampled:0,immediate:0,plateau:0,two:0,language:0,both:0,languageOnly:0,twoOnly:0,probes:0,scans:0,flips:0,cap:0,positiveProbes:0,positiveScans:0};
  for(let seed=101;seed<=112;seed++){
   let state=Math.imul(seed,0x9e3779b9)>>>0,rand=n=>{state^=state<<13;state^=state>>>17;state^=state<<5;return (state>>>0)%n;},S=T;
   for(let step=1;step<=320;step++){
    let M=moves(S);if(!M.length){S=T;continue;}let C=flip(S,M[rand(M.length)]);if(C.length===S.length)S=C;
    if(step%16)continue;stats.sampled++;verify(S,T,d);audits++;
    let w={scan:0,flips:0},q=immediate(S,w);if(q){stats.immediate++;continue;}
    stats.plateau++;
    let a=two(S,w),g={probes:0},b=grammar(S,g);
    stats.two+=+!!a;stats.language+=+!!b;stats.both+=+!!(a&&b);stats.languageOnly+=+!!(!a&&b);stats.twoOnly+=+!!(a&&!b);stats.probes+=g.probes;stats.scans+=w.scan;stats.flips+=w.flips;stats.cap+=+(g.probes>=100000);
    if(a){verify(a,T,d);audits++;if(a.length>=S.length)throw Error("two rank");stats.positiveScans+=w.scan;}
    if(b){verify(b,T,d);audits++;if(b.length>=S.length)throw Error("grammar rank");stats.positiveProbes+=g.probes;}
   }
  }rows.push(stats);
 }
 return {rows,audits};
}
console.log(JSON.stringify(run(),null,2));
