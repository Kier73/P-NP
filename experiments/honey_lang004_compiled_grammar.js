// HONEY-LANG-004: compiled prefix grammar vs per-rule matching.
// Training and selection reproduced from HONEY-LANG-003. Prefix trie
// shares actual matching work for common canonical LHS prefixes. Verify
// agreement on whether any rule matches; first matched rule may differ.
// Independent local coefficient audits on every returned pair. Warmup
// plus 5 alternating timed passes in same JS runtime; Date.now wall time,
// not optimized native hardware benchmark. No time-based search stopping.
// Learning time includes shared reverse-wave training and validation.
// Timings exclude verification and storage; no total learning break-even claim.
function benchmark(shallow,original,selected,held,ops,learningMillis){
 const {rg,index,scan,verify,naive,moves,flip}=ops;
 function compile(dict){
  let root={children:new Map()},nodes=1,unshared=0;
  for(let g of dict){let n=root;unshared+=g.lhs.length;for(let t of g.lhs){let k=t.join(",");if(!n.children.has(k)){n.children.set(k,{t,children:new Map()});nodes++;}n=n.children.get(k);}n.rule=g;}
  return {root,nodes,unshared};
 }
 function lookup(S,root,w){
  let I=index(S),ids=[],used=new Set();
  function visit(node,M){
   if(node.rule){let g=node.rule;return {g,z:{ids:ids.slice(),out:g.rhs.map(t=>t.map((v,k)=>M[k].get(v)))}};}
   for(let child of node.children.values()){
    let t=child.t,cand=null;
    for(let k=0;k<3;k++)if(M[k].has(t[k])){let a=I[k].get(M[k].get(t[k]))||[];if(cand===null||a.length<cand.length)cand=a;}
    if(cand===null)cand=rg(S.length);
    for(let i of cand){if(used.has(i))continue;w.probes++;let N=M.slice(),ok=true;
     for(let k=0;k<3;k++){let a=t[k],b=S[i][k],P=M[k];if(P.has(a)){if(P.get(a)!==b){ok=false;break;}}
      else{if([...P.values()].includes(b)){ok=false;break;}let Q=new Map(P);for(let [x,y] of P)Q.set(x^a,y^b);N[k]=Q;}}
     if(ok){used.add(i);ids.push(i);let z=visit(child,N);if(z)return z;ids.pop();used.delete(i);}
    }
   }return null;
  }return visit(root,[new Map([[0,0]]),new Map([[0,0]]),new Map([[0,0]])]);
 }
 let suites=[{name:"held-out reverse states",states:held.slice(80).map(z=>z.C),d:[4,4,4]}];
 let state=917311,rand=n=>{state^=state<<13;state^=state>>>17;state^=state<<5;return (state>>>0)%n;};
 for(let [m,k,n] of [[2,2,2],[2,2,3],[2,3,3],[3,3,3],[4,4,4]]){
  let T=naive(m,k,n),d=[m*k,k*n,m*n],states=[];
  for(let trial=0;trial<8;trial++){let S=T;for(let step=1;step<=320;step++){let M=moves(S);if(!M.length){S=T;continue;}let C=flip(S,M[rand(M.length)]);if(C.length===S.length)S=C;if(step%40===0){verify(S,T,d);states.push(S);}}}
  suites.push({name:[m,k,n].join("x"),states,d});
 }
 let rows=[],audits=0;
 const median=a=>a.slice().sort((a,b)=>a-b)[Math.floor(a.length/2)];
 for(let [name,dict] of [["base",shallow],["selected",[...shallow,...selected]],["full",[...shallow,...original]]]){
  let begin=Date.now(),compiled=compile(dict),compileMillis=Date.now()-begin;
  for(let {name:shape,states,d} of suites){
   const flat=S=>{let w={probes:0},hit=scan(S,dict,w,Infinity);return {w,hit};};
   const tree=S=>{let w={probes:0},hit=lookup(S,compiled.root,w);return {w,hit};};
   let fp=0,tp=0,hits=0,different=0;
   for(let S of states){
    let a=flat(S),b=tree(S);if(!!a.hit!==!!b.hit)throw Error("recognition mismatch");
    fp+=a.w.probes;tp+=b.w.probes;hits+=+!!a.hit;
    if(a.hit){different+=+(a.hit.g.tag!==b.hit.g.tag);for(let {hit:{z}} of [a,b]){verify(z.ids.map(i=>S[i]),z.out,d);audits++;}}
   }
   // Warmup above, then five alternating timed passes. Full scans
   // include index building; certificate checks are separate.
   let times={flat:[],trie:[]},sink=0;
   for(let rep=0;rep<5;rep++)for(let method of rep%2?["trie","flat"]:["flat","trie"]){
    let start=Date.now(),f=method==="flat"?flat:tree;
    for(let S of states){let z=f(S);sink+=z.w.probes+ +(!!z.hit);}
    times[method].push(Date.now()-start);
   }
   rows.push({name,shape,states:states.length,rules:dict.length,compiledNodes:compiled.nodes,unsharedNodes:compiled.unshared,compileMillis,flatProbes:fp,trieProbes:tp,hits,different,flatMillis:median(times.flat),trieMillis:median(times.trie),times,sink});
  }
 }
 return {learningMillis,rows,audits};
}
function run(){
 const learnStart=Date.now();
 const rg=n=>Array.from({length:n},(_,i)=>i),cmp=(a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2],sort=S=>S.slice().sort(cmp),key=t=>t.join(","),sk=S=>sort(S).map(key).join(";");
 function norm(S){S=S.filter(t=>t.every(Boolean));outer:while(true){for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++){let a=S[i],b=S[j],d=0,k=-1;for(let l=0;l<3;l++)if(a[l]!==b[l]){d++;k=l;}if(d<=1){let c=a.slice();if(d)c[k]^=b[k];else c[0]=0;S.splice(j,1);if(c.every(Boolean))S[i]=c;else S.splice(i,1);continue outer;}}return sort(S);}}
 function moves(S){let M=[];for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++)for(let k=0;k<3;k++)if(S[i][k]===S[j][k])M.push([i,j,k],[j,i,k]);return M;}
 function flip(S,[i,j,k]){let l=(k+1)%3,h=(k+2)%3,a=S[i].slice(),b=S[j].slice();a[l]^=b[l];b[h]^=a[h];let T=S.slice();T[i]=a;T[j]=b;return norm(T);}
 function verify(A,B,d){let T=new Uint8Array(d[0]*d[1]*d[2]);for(let [a,b,c] of [...A,...B])for(let i=0;i<d[0];i++)if(a>>i&1)for(let j=0;j<d[1];j++)if(b>>j&1)for(let k=0;k<d[2];k++)if(c>>k&1)T[(i*d[1]+j)*d[2]+k]^=1;if(T.some(Boolean))throw Error("tensor");}
 function naive(m,k,n){let S=[];for(let i=0;i<m;i++)for(let j=0;j<n;j++)for(let q=0;q<k;q++)S.push([1<<(i*k+q),1<<(q*n+j),1<<(i*n+j)]);return sort(S);}
 const seven=[9,12,1,8,3,5,10].map((u,i)=>[u,[9,1,10,5,8,3,12][i],[9,12,10,5,3,8,1][i]]),target=naive(2,2,2);
 verify(seven,target,[4,4,4]);let wave=new Map(),queue=[],trainingFlips=0;
 for(let i=0;i<7;i++)for(let a=0;a<3;a++)for(let x=1;x<16;x++)if(x!==seven[i][a]){
  let L=seven[i].slice(),R=L.slice();L[a]=x;R[a]^=x;let S=seven.filter((_,j)=>j!==i).concat([L,R]);
  for(let m of moves(S)){let C=flip(S,m);trainingFlips++;if(C.length!==8||wave.has(sk(C)))continue;
   let end=null;for(let t of moves(C)){let D=flip(C,t);trainingFlips++;if(D.length===7){end=D;break;}}
   if(end){let z={C,end,depth:1};wave.set(sk(C),z);queue.push(z);}
  }
 }
 for(let i=0;i<queue.length;i++){let {C,end,depth}=queue[i];if(depth>=4)break;for(let m of moves(C)){let T=flip(C,m);trainingFlips++;if(T.length!==8||wave.has(sk(T)))continue;let z={C:T,end,depth:depth+1};wave.set(sk(T),z);queue.push(z);}}
 function* perms(a){if(!a.length){yield [];return;}for(let i=0;i<a.length;i++)for(let p of perms(a.filter((_,j)=>j!==i)))yield [a[i],...p];}
 let canonicalCalls=0;
 function canonical(L,R){
  let best=null;
  for(let P of perms(L)){
   let M=[new Map([[0,0]]),new Map([[0,0]]),new Map([[0,0]])],d=[0,0,0];
   let lhs=P.map(t=>t.map((v,k)=>{if(!M[k].has(v)){let b=1<<d[k]++;for(let [x,y] of [...M[k]])M[k].set(x^v,y^b);}return M[k].get(v);}));
   let rhs=R.map(t=>t.map((v,k)=>M[k].get(v)));if(rhs.some(t=>t.some(v=>v===undefined)))continue;
   let connected=lhs.slice(1).every((t,i)=>lhs.slice(0,i+1).some(s=>s.some((v,k)=>v===t[k])));
   let tag=JSON.stringify(lhs);
   if(!best||Number(connected)>Number(best.connected)||connected===best.connected&&tag<best.tag)best={lhs,rhs,d,tag,connected};
   canonicalCalls++;
  }
  return best;
 }
 function index(S){let I=[new Map(),new Map(),new Map()];for(let i=0;i<S.length;i++)for(let k=0;k<3;k++){let v=S[i][k],a=I[k].get(v)||[];a.push(i);I[k].set(v,a);}return I;}
 function match(S,g,I,w,cap){
  let ids=[],used=new Set();
  function recur(j,M){
   if(j===g.lhs.length)return {ids:ids.slice(),out:g.rhs.map(t=>t.map((v,k)=>M[k].get(v)))};
   let t=g.lhs[j],cand=null;
   for(let k=0;k<3;k++)if(M[k].has(t[k])){let a=I[k].get(M[k].get(t[k]))||[];if(cand===null||a.length<cand.length)cand=a;}
   if(cand===null)cand=rg(S.length);
   for(let i of cand){if(used.has(i))continue;if(w.probes>=cap)return null;w.probes++;let N=M.slice(),ok=true;
    for(let k=0;k<3;k++){let a=t[k],b=S[i][k],P=M[k];if(P.has(a)){if(P.get(a)!==b){ok=false;break;}}else{if([...P.values()].includes(b)){ok=false;break;}let Q=new Map(P);for(let [x,y] of P)Q.set(x^a,y^b);N[k]=Q;}}
    if(ok){used.add(i);ids.push(i);let z=recur(j+1,N);if(z)return z;ids.pop();used.delete(i);}
   }return null;
  }return recur(0,[new Map([[0,0]]),new Map([[0,0]]),new Map([[0,0]])]);
 }
 function scan(S,dict,w,cap=100000){
  let I=index(S);
  for(let g of dict){let z=match(S,g,I,w,cap);if(z)return {g,z};if(w.probes>=cap)break;}return null;
 }
 function learn(z){let L=z.C.filter(a=>!z.end.some(b=>key(a)===key(b))),R=z.end.filter(a=>!z.C.some(b=>key(a)===key(b)));
  if(L.length>6)return null;let g=canonical(L,R);if(g)verify(g.lhs,g.rhs,g.d);return g;
 }
 let base=new Map();for(let z of queue.filter(z=>z.depth<=2)){let g=learn(z);if(g)base.set(g.tag,g);}
 const shallow=[...base.values()].sort((a,b)=>a.lhs.length-b.lhs.length||a.tag.localeCompare(b.tag));
 let seed=197311,rand=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n;};
 let deep=queue.filter(z=>z.depth>=3),shuffled=deep.slice();for(let i=shuffled.length-1;i>0;i--){let j=rand(i+1);[shuffled[i],shuffled[j]]=[shuffled[j],shuffled[i]];}
 let train=shuffled.slice(0,160),held=shuffled.slice(160,320),library=[],learnStats={baseHits:0,learnedHits:0,newRules:0,unresolved:0,probes:0},trainingAudits=0;
 for(let z of train){
  let w={probes:0};if(scan(z.C,shallow,w)){learnStats.baseHits++;}
  else if(scan(z.C,library,w)){learnStats.learnedHits++;}
  else{let g=learn(z);if(g&&!base.has(g.tag)&&!library.some(x=>x.tag===g.tag)){library.push(g);learnStats.newRules++;trainingAudits++;}else learnStats.unresolved++;}
  learnStats.probes+=w.probes;
 }
 function evalSet(states,d){let stats={states:states.length,baseHits:0,extendedHits:0,extra:0,baseProbes:0,extensionProbes:0,caps:0,certs:0},freq=library.map(()=>0);
  for(let S of states){let w={probes:0},a=scan(S,shallow,w);stats.baseProbes+=w.probes;
   if(a){stats.baseHits++;stats.extendedHits++;verify(a.z.ids.map(i=>S[i]),a.z.out,d);stats.certs++;continue;}
   let v={probes:0},b=scan(S,library,v);stats.extensionProbes+=v.probes;stats.caps+=+(v.probes>=100000);
   if(b){stats.extra++;stats.extendedHits++;freq[library.indexOf(b.g)]++;verify(b.z.ids.map(i=>S[i]),b.z.out,d);stats.certs++;}
  }return {...stats,freq};
 }
 // Validation set selects a budgeted vocabulary, never using test cases.
 const validation=evalSet(held.slice(0,80).map(z=>z.C),[4,4,4]);
 let selected=library.map((g,i)=>({g,hits:validation.freq[i]})).filter(x=>x.hits>0).sort((a,b)=>b.hits-a.hits).map(x=>x.g);
 const learningMillis=Date.now()-learnStart;
 const original=library.slice(),test=held.slice(80).map(z=>z.C),fullTest=evalSet(test,[4,4,4]);
 library=selected;const prunedTest=evalSet(test,[4,4,4]);library=original;
 // Independent natural walks, no planted states. Smaller and larger
 // dimensions and multiple seeds, frozen train/validation-selected rules.
 let natural=[];
 for(let [m,k,n] of [[2,2,2],[2,2,3],[2,3,3],[3,3,3],[4,4,4]]){
  let T=naive(m,k,n),d=[m*k,k*n,m*n],states=[];
  for(let tr=0;tr<8;tr++){let S=T;for(let step=1;step<=480;step++){let M=moves(S);if(!M.length){S=T;continue;}let C=flip(S,M[rand(M.length)]);if(C.length===S.length)S=C;if(step%40===0){verify(S,T,d);states.push(S);}}}
  library=selected;let e=evalSet(states,d);natural.push({shape:[m,k,n],...e});
 }
 let hist={};for(let z of queue)hist[z.depth]=(hist[z.depth]||0)+1;
 return benchmark(shallow,original,selected,held,{rg,index,scan,verify,naive,moves,flip},learningMillis);
}

console.log(JSON.stringify(run(),null,2));
