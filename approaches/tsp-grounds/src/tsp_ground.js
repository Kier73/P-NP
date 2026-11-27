// TSP-001: a source-bound exact symmetric TSP tour and edge-exclusion Ground.
// Any integer potential is admissible; the certificate replays each forced 1-tree bound.
'use strict';

function valid(s) {
  return s && s.kind === 'symmetric-tsp' && Array.isArray(s.costs) &&
    s.costs.length >= 3 && s.costs.length <= 128 &&
    s.costs.every((row, i) => Array.isArray(row) && row.length === s.costs.length &&
      row.every((v,j) => Number.isSafeInteger(v) && v >= 0 && v <= 1000000 &&
        (i !== j || v === 0))) &&
    s.costs.every((r,i) => r.every((v,j) => v === s.costs[j][i]));
}
function source(s) { return JSON.stringify({kind:s.kind,costs:s.costs}); }
const edgeKey = (a,b) => a < b ? `${a},${b}` : `${b},${a}`;
function meter(limit=50000000) {
  if (!Number.isSafeInteger(limit) || limit < 0) throw Error('work limit');
  const m={work:0, phases:{},phase:'setup', tick(n=1) {
    if (this.work+n>limit) throw Error('work');
    this.work+=n;this.phases[this.phase]=(this.phases[this.phase]||0)+n;
  }};
  return m;
}
// Deterministic mergesort: charged comparisons have the same count and
// order under Node and other JavaScript runtimes (Array.sort does not).
function stableSort(values,compare,m){
  const n=values.length;if(n<2)return values.slice();
  let a=values.slice(),out=new Array(n);
  for(let width=1;width<n;width*=2){
    for(let begin=0;begin<n;begin+=2*width){
      const mid=Math.min(n,begin+width),end=Math.min(n,begin+2*width);
      let i=begin,j=mid,k=begin;
      while(i<mid&&j<end){
        m?.tick();out[k++]=compare(a[i],a[j])<=0?a[i++]:a[j++];
      }
      while(i<mid)out[k++]=a[i++];
      while(j<end)out[k++]=a[j++];
    }
    [a,out]=[out,a];
  }
  return a;
}
function tourCost(s, tour, m) {
  const n=s.costs.length;
  if (!Array.isArray(tour)||tour.length!==n||tour[0]!==0||new Set(tour).size!==n||
      tour.some(x=>!Number.isInteger(x)||x<0||x>=n)) return null;
  let c=0;for(let i=0;i<n;i++){m?.tick();c+=s.costs[tour[i]][tour[(i+1)%n]];}
  return c;
}
function initialTour(s,m) {
  const n=s.costs.length; let best=null, bestCost=Infinity;
  // Fixed depot, diversify the first edge; deterministic nearest-neighbor / 2-opt.
  for(let first=1;first<n;first++){
    const tour=[0,first],seen=new Set(tour);
    while(tour.length<n){let next=null,lowest=Infinity,from=tour[tour.length-1];
      for(let v=1;v<n;v++){m.tick();if(seen.has(v))continue;
        const c=s.costs[from][v];if(c<lowest || c===lowest && (next===null||v<next)){next=v;lowest=c;}}
      seen.add(next);tour.push(next);
    }
    let changed=true;
    while(changed){changed=false;
      for(let i=1;i<n-1&&!changed;i++)for(let j=i+1;j<n;j++){
        m.tick(3);const a=tour[i-1],b=tour[i],c=tour[j],d=tour[(j+1)%n];
        if(s.costs[a][c]+s.costs[b][d]<s.costs[a][b]+s.costs[c][d]){
          for(let l=i,r=j;l<r;l++,r--)[tour[l],tour[r]]=[tour[r],tour[l]];
          changed=true;break;
        }
      }
    }
    const c=tourCost(s,tour,m);if(c<bestCost || c===bestCost && tour.join(',')<best.join(',')){
      bestCost=c;best=tour;
    }
  }
  return {tour:best,cost:bestCost};
}
function oneTree(s,p,force,m){
  const n=s.costs.length;if(!Array.isArray(p)||p.length!==n||p.some(x=>!Number.isSafeInteger(x)||Math.abs(x)>1000000))throw Error('potential');
  const w=(a,b)=>s.costs[a][b]+p[a]+p[b];
  let edges=[];for(let a=1;a<n;a++)for(let b=a+1;b<n;b++){m.tick();edges.push({a,b,w:w(a,b)});}
  edges=stableSort(edges,(u,v)=>u.w-v.w||u.a-v.a||u.b-v.b,m);
  const par=Array.from({length:n},(_,i)=>i),degree=Array(n).fill(0),tree=[];
  const find=x=>{while(par[x]!==x){m.tick();par[x]=par[par[x]];x=par[x];}return x;};
  const add=e=>{let ra=find(e.a),rb=find(e.b);m.tick();if(ra===rb)return false;
    par[ra]=rb;tree.push(e);degree[e.a]++;degree[e.b]++;return true;};
  if(force && force.a!==0 && force.b!==0) add({a:force.a,b:force.b,w:w(force.a,force.b)});
  for(let e of edges){if(tree.length===n-2)break;add(e);}
  if(tree.length!==n-2)throw Error('mst');
  let root=[];for(let b=1;b<n;b++){m.tick();root.push({a:0,b,w:w(0,b)});}
  root=stableSort(root,(a,b)=>a.w-b.w||a.b-b.b,m);
  const roots=force&&force.a===0?[root.find(e=>e.b===force.b),root.find(e=>e.b!==force.b)]:root.slice(0,2);
  for(let e of roots){if(!e)throw Error('root edge');tree.push(e);degree[e.a]++;degree[e.b]++;}
  const shifted=tree.reduce((a,e)=>{m.tick();return a+e.w;},0);
  const lower=shifted-2*p.reduce((a,x)=>a+x,0);
  return {lower,degree,edges:tree.map(e=>[e.a,e.b])};
}
// Independent verifier kernel: Prim's algorithm from the forced-edge component.
// It does not reuse the producer's Kruskal implementation or edge sorting.
function oneTreeIndependent(s,p,force,m){
  const n=s.costs.length,seen=new Set(),w=(a,b)=>s.costs[a][b]+p[a]+p[b];
  let shifted=0;
  if(force&&force.a!==0){seen.add(force.a);seen.add(force.b);shifted+=w(force.a,force.b);}
  else seen.add(1);
  while(seen.size<n-1){
    let best=Infinity,bestEnd=-1;
    for(const a of seen)for(let b=1;b<n;b++){
      m.tick();if(seen.has(b))continue;
      const v=w(a,b);
      if(v<best || v===best && b<bestEnd){best=v;bestEnd=b;}
    }
    if(bestEnd<0)throw Error('prim');
    shifted+=best;seen.add(bestEnd);
  }
  let lowest=Infinity,second=Infinity,lowestIndex=-1;
  if(force&&force.a===0){
    shifted+=w(0,force.b);
    for(let j=1;j<n;j++){m.tick();if(j!==force.b)lowest=Math.min(lowest,w(0,j));}
    shifted+=lowest;
  }else{
    for(let j=1;j<n;j++){m.tick();const v=w(0,j);
      if(v<lowest){second=lowest;lowest=v;lowestIndex=j;}else if(v<second){second=v;}
    }
    shifted+=lowest+second;
  }
  let correction=0;for(const v of p){m.tick();correction+=2*v;}
  return shifted-correction;
}
// Independent proof-navigation kernel: cache one Prim MST and answer each
// forced-edge query from the unique maximum-weight edge on its tree path.
// Graphic matroid exchange: min MST containing e = MST+w(e)-max(path_MST(e)).
// This does not reuse the producer's Kruskal trees or its dual search policy.
function primBasis(s,p,m){
  const n=s.costs.length,seen=new Set([1]),tree=Array.from({length:n},()=>[]),
    w=(a,b)=>s.costs[a][b]+p[a]+p[b];
  let mst=0;
  while(seen.size<n-1){
    let best=Infinity,aBest=-1,bBest=-1;
    for(const a of seen)for(let b=1;b<n;b++){
      m.tick();if(seen.has(b))continue;
      const x=w(a,b);
      if(x<best || x===best && (a<aBest || a===aBest&&b<bBest)){
        best=x;aBest=a;bBest=b;
      }
    }
    if(aBest<0)throw Error('prim basis');
    seen.add(bBest);mst+=best;
    tree[aBest].push([bBest,best]);tree[bBest].push([aBest,best]);
  }
  let correction=0;
  for(const v of p){m.tick();correction+=2*v;}
  let root=[];for(let b=1;b<n;b++){m.tick();root.push({b,w:w(0,b)});}
  root=stableSort(root,(a,b)=>a.w-b.w||a.b-b.b,m);
  return {mst,tree,root,correction};
}
function forcedFromBasis(s,p,e,basis,m){
  const w=(a,b)=>s.costs[a][b]+p[a]+p[b];
  const root=basis.root;
  if(e.a===0){
    let other=root[0].b===e.b?root[1]:root[0];
    if(!other)throw Error('root basis');
    m.tick();return basis.mst+w(0,e.b)+other.w-basis.correction;
  }
  const stack=[[e.a,-1,-Infinity]],visited=new Set(),path=[];
  let maxEdge=null;
  while(stack.length){
    const [v,prev,maxw]=stack.pop();m.tick();
    if(v===e.b){maxEdge=maxw;break;}
    if(visited.has(v))continue;visited.add(v);
    for(const [u,weight] of basis.tree[v]){
      m.tick();if(u!==prev&&!visited.has(u))stack.push([u,v,Math.max(maxw,weight)]);
    }
  }
  if(maxEdge===null)throw Error('missing MST path');
  return basis.mst+w(e.a,e.b)-maxEdge+root[0].w+root[1].w-basis.correction;
}
function potentials(s,U,m,{rounds=30}={}){
  const n=s.costs.length, trajectory=[],zero=Array(n).fill(0);
  let p=zero,best={p:p.slice(),lower:-Infinity};
  for(let i=0;i<rounds;i++){
    const r=oneTree(s,p,null,m);
    trajectory.push({p:p.slice(),lower:r.lower});
    if(r.lower>best.lower)best={p:p.slice(),lower:r.lower};
    let norm=0;for(let d of r.degree){m.tick();norm+=(d-2)**2;}
    if(norm===0)break;
    const gap=Math.max(1,U-r.lower);
    const step=Math.max(1,Math.min(500,Math.floor((1.4*gap)/norm/(1+i/5))));
    let next=p.map((x,j)=>{m.tick();return Math.max(-1000000,Math.min(1000000,x+step*(r.degree[j]-2)));});
    // Constant offsets have no effect on the dual lower bound; normalize.
    const ref=next[0];next=next.map(x=>Math.max(-1000000,Math.min(1000000,x-ref)));p=next;
  }
  // The best dual point, plus up to 2 structurally distinct close competitors.
  const ordered=stableSort(trajectory,(a,b)=>{
    if(a.lower!==b.lower)return b.lower-a.lower;
    const as=a.p.join(','),bs=b.p.join(',');return as<bs?-1:as>bs?1:0;
  });
  const selected=[];for(let x of ordered){if(selected.some(y=>y.join(',')===x.p.join(',')))continue;
    selected.push(x.p);if(selected.length===3)break;}
  return {selected,bestLower:best.lower,iterations:trajectory.length};
}
function boundEdges(s,U,ps,m){
  const n=s.costs.length,exclusions=[],all=[];
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){
    let best=-Infinity,pIndex=0;
    for(let i=0;i<ps.length;i++){
      const r=oneTree(s,ps[i],{a,b},m);if(r.lower>best){best=r.lower;pIndex=i;}
    }
    all.push({a,b,lower:best});
    if(best>U)exclusions.push({a,b,potential:pIndex,lower:best});
  }
  return {exclusions,all};
}
function allowedGraph(s,exclusions){const banned=new Set(exclusions.map(x=>edgeKey(x.a,x.b)));
  return Array.from({length:s.costs.length},(_,i)=>Array.from({length:s.costs.length},(_,j)=>i!==j&&!banned.has(edgeKey(i,j))));}
function uniqueDegreeTwo(s,allowed,m) {
  const n=s.costs.length,adj=[];
  for(let i=0;i<n;i++){
    const arr=[];for(let j=0;j<n;j++){m.tick();if(allowed[i][j])arr.push(j);}
    if(arr.length!==2)return null;adj.push(arr);
  }
  const out=[0],seen=new Set([0]);let previous=-1,cur=0;
  while(out.length<n){let next=adj[cur].find(x=>x!==previous);m.tick();
    if(seen.has(next)||next===undefined)return null;
    out.push(next);seen.add(next);previous=cur;cur=next;
  }
  if(!adj[cur].includes(0))return null;
  return out;
}
function heldKarp(s,allowed,m){
  const n=s.costs.length,N=1<<(n-1),dp=Array.from({length:N},()=>new Float64Array(n).fill(Infinity)),parent=Array.from({length:N},()=>new Int16Array(n).fill(-1));
  let states=0,transitions=0;
  for(let j=1;j<n;j++)if(allowed[0][j]){m.tick();dp[1<<(j-1)][j]=s.costs[0][j];states++;}
  for(let mask=1;mask<N;mask++)for(let j=1;j<n;j++)if(mask&(1<<(j-1))){
    const current=dp[mask][j];m.tick();if(!Number.isFinite(current))continue;
    for(let k=1;k<n;k++){m.tick();if(mask&(1<<(k-1))||!allowed[j][k])continue;
      const next=mask|(1<<(k-1)),value=current+s.costs[j][k];transitions++;
      if(value<dp[next][k]){
        if(!Number.isFinite(dp[next][k]))states++;
        dp[next][k]=value;parent[next][k]=j;
      }
    }
  }
  const full=N-1;let cost=Infinity,last=-1;
  for(let j=1;j<n;j++){m.tick();if(!allowed[j][0])continue;
    const c=dp[full][j]+s.costs[j][0];if(c<cost){cost=c;last=j;}}
  if(!Number.isFinite(cost))return {status:'INFEASIBLE',states,transitions};
  let mask=full,rev=[],cur=last;
  while(cur!==-1){rev.push(cur);const prev=parent[mask][cur];mask^=(1<<(cur-1));cur=prev;}
  if(rev.length!==n-1)throw Error('dp reconstruction');
  return {status:'OPTIMAL',cost,tour:[0,...rev.reverse()],states,transitions};
}
function solve(s,{maxWork=50000000,rounds=30,forceDP=false,skipThreshold=0.18}={}){
  if(!valid(s)||!Number.isInteger(rounds)||rounds<1||rounds>100||typeof forceDP!=='boolean'||typeof skipThreshold!=='number'||!Number.isFinite(skipThreshold)||skipThreshold<0||skipThreshold>1)throw Error('source/options');
  const M=meter(maxWork),sourceId=source(s);let upper,pot,edges,method,exact;
  try {
    M.phase='upper-bound';upper=initialTour(s,M);
    M.phase='dual-navigation';pot=potentials(s,upper.cost,M,{rounds});
    M.phase='edge-exclusion';
    // Source-dependent allocation rule. This is a heuristic, not a proof rule:
    // when the dual gap is too wide, avoid costly per-edge probing and prove
    // optimality directly on the full graph instead. All paths remain exact.
    const skip=upper.cost>0 && (upper.cost-pot.bestLower)/upper.cost>skipThreshold;
    edges=skip?{exclusions:[],all:[]}:boundEdges(s,upper.cost,pot.selected,M);
    const allowed=allowedGraph(s,edges.exclusions);
    M.phase='exact-realization';const cycle=forceDP?null:uniqueDegreeTwo(s,allowed,M);
    if(cycle){method='degree-two-ground';exact={cost:tourCost(s,cycle,M),tour:cycle};}
    else if(s.costs.length>19) return {source:sourceId,status:'UNKNOWN',reason:'exact-backend-envelope',upper,duals:pot.selected,excluded:edges.exclusions,metrics:{work:M.work,phases:M.phases}};
    else {method=skip?'dense-held-karp':'sparse-held-karp';exact=heldKarp(s,allowed,M);if(exact.status!=='OPTIMAL')throw Error('unexpected infeasible');}
    if(exact.cost>upper.cost)throw Error('invalid restricted optimum');
    return {source:sourceId,status:'OPTIMAL',method,cost:exact.cost,tour:exact.tour,upper,duals:pot.selected,dualLower:pot.bestLower,excluded:edges.exclusions,counts:{nodes:s.costs.length,edges:s.costs.length*(s.costs.length-1)/2,excluded:edges.exclusions.length,allowed:s.costs.length*(s.costs.length-1)/2-edges.exclusions.length},metrics:{work:M.work,phases:M.phases,dpStates:exact.states??0,dpTransitions:exact.transitions??0}};
  }catch(e){if(e.message!=='work')throw e;
    return {source:sourceId,status:'UNKNOWN',reason:'work',metrics:{work:M.work,phases:M.phases}};
  }
}
// Independently recomputes min-1-tree edge bounds and an exact restricted DP.
function verify(s,r,{maxWork=80000000}={}){
  let M;try {
    if(!valid(s)||!r||r.status!=='OPTIMAL'||r.source!==source(s)||!Number.isSafeInteger(r.cost)||!r.upper||!Array.isArray(r.duals)||!Array.isArray(r.excluded))return {ok:false,reason:'shape'};
    M=meter(maxWork);M.phase='tour';
    const initial=tourCost(s,r.upper.tour,M),claimed=tourCost(s,r.tour,M);
    if(initial===null||initial!==r.upper.cost||claimed===null||claimed!==r.cost||r.cost>initial)return {ok:false,reason:'tour'};
    if(r.duals.length<1||r.duals.length>3||r.duals.some(p=>p.length!==s.costs.length||p.some(x=>!Number.isSafeInteger(x)||Math.abs(x)>1000000)))return {ok:false,reason:'duals'};
    const exclusions=r.excluded,seen=new Set(),basisCache=new Map();M.phase='bound-replay';
    for(let e of exclusions){
      if(!Number.isInteger(e.a)||!Number.isInteger(e.b)||e.a<0||e.a>=e.b||e.b>=s.costs.length||!Number.isInteger(e.potential)||e.potential<0||e.potential>=r.duals.length||!Number.isSafeInteger(e.lower))return {ok:false,reason:'edge-shape'};
      const key=edgeKey(e.a,e.b);if(seen.has(key))return {ok:false,reason:'duplicate'};seen.add(key);
      if(!basisCache.has(e.potential))basisCache.set(e.potential,primBasis(s,r.duals[e.potential],M));
      const b=forcedFromBasis(s,r.duals[e.potential],{a:e.a,b:e.b},basisCache.get(e.potential),M);
      if(b!==e.lower||b<=r.upper.cost)return {ok:false,reason:'unsafe-edge'};
    }
    M.phase='exact-replay';const allowed=allowedGraph(s,exclusions);
    for(let i=0;i<r.tour.length;i++)if(!allowed[r.tour[i]][r.tour[(i+1)%r.tour.length]])return {ok:false,reason:'excluded-tour'};
    const degree2=uniqueDegreeTwo(s,allowed,M);
    if(r.method==='degree-two-ground'){
      if(!degree2 || tourCost(s,degree2,M)!==r.cost)return {ok:false,reason:'degree-two'};
      return {ok:true,method:r.method,work:M.work,phases:M.phases};
    }
    if(r.method!=='sparse-held-karp'&&r.method!=='dense-held-karp')return {ok:false,reason:'method'};
    if(r.method==='dense-held-karp'&&exclusions.length!==0)return {ok:false,reason:'dense-exclusions'};
    // Independent top-down Held-Karp recurrence (not the producer's bottom-up DP).
    const n=s.costs.length,all=(1<<(n-1))-1,memo=new Map();let recursions=0;
    function best(at,remaining){M.tick();recursions++;
      if(!remaining)return allowed[at][0]?s.costs[at][0]:Infinity;
      const key=at+','+remaining;if(memo.has(key))return memo.get(key);
      let b=Infinity;
      for(let j=1;j<n;j++)if((remaining&(1<<(j-1)))&&allowed[at][j]){
        M.tick();b=Math.min(b,s.costs[at][j]+best(j,remaining^(1<<(j-1))));}
      memo.set(key,b);return b;
    }
    const minimum=best(0,all);
    if(minimum!==r.cost)return {ok:false,reason:'optimality',minimum};
    return {ok:true,method:r.method,work:M.work,phases:M.phases,states:memo.size,recursions};
  }catch(e){return {ok:false,reason:e.message,work:M?.work??0};}
}
function denseReference(s,{maxWork=80000000}={}){
  if(!valid(s))throw Error('source');const M=meter(maxWork);M.phase='dense-exact';
  try {const n=s.costs.length,allowed=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i!==j));const r=heldKarp(s,allowed,M);
    return {...r,work:M.work,phases:M.phases};
  }catch(e){if(e.message==='work')return {status:'UNKNOWN',reason:'work',work:M.work};throw e;}
}
module.exports={solve,verify,denseReference,oneTree,oneTreeIndependent,primBasis,forcedFromBasis,valid,tourCost};
