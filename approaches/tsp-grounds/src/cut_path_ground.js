// TSP-002: source-priced nested cuts form exact two-frontier path Grounds.
// Every optimal Hamiltonian tour respects cuts certified by 2*price > (U-L).
'use strict';
const T=require('./tsp_ground.js');
const id=s=>JSON.stringify({kind:s.kind,costs:s.costs});
const key=(u,v)=>u+','+v;
function meter(limit=50000000){
 if(!Number.isSafeInteger(limit)||limit<0)throw Error('work option');
 return {work:0,stages:{},phase:'prepare',tick(n=1){
  if(this.work+n>limit)throw Error('work');
  this.work+=n;this.stages[this.phase]=(this.stages[this.phase]||0)+n;
 }};
}
function mergesort(a,cmp,M){
 let x=a.slice(),y=new Array(x.length);
 for(let width=1;width<x.length;width*=2){
  for(let p=0;p<x.length;p+=2*width){
   let i=p,j=Math.min(p+width,x.length),ii=j,end=Math.min(p+2*width,x.length),t=p;
   while(i<ii&&j<end){M?.tick();y[t++]=cmp(x[i],x[j])<=0?x[i++]:x[j++];}
   while(i<ii)y[t++]=x[i++];while(j<end)y[t++]=x[j++];
  }
  [x,y]=[y,x];
 }
 return x;
}
// Heuristic *proposal* of a cut language; verification does not assume
// the pairing or order is unique or optimal.
function groups(s,M){
 const n=s.costs.length;
 if(n%2)throw Error('paired cuts need even n');
 M.phase='pair-candidates';
 const e=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){M.tick();e.push({a,b,c:s.costs[a][b]});}
 const sorted=mergesort(e,(a,b)=>a.c-b.c||a.a-b.a||a.b-b.b,M),used=new Set(),pairs=[];
 for(const e of sorted){M.tick();if(used.has(e.a)||used.has(e.b))continue;used.add(e.a);used.add(e.b);pairs.push([e.a,e.b]);if(used.size===n)break;}
 if(used.size!==n)throw Error('matching');
 const first=pairs.find(g=>g.includes(0)),ordered=[first],remaining=pairs.filter(g=>g!==first);
 M.phase='group-order';
 while(remaining.length){
  let best=-1,weight=Infinity;
  for(let i=0;i<remaining.length;i++){
   const g=remaining[i];let w=Infinity;
   for(const a of ordered.at(-1))for(const b of g){M.tick();w=Math.min(w,s.costs[a][b]);}
   if(w<weight || w===weight && (best<0||g[0]<remaining[best][0])){weight=w;best=i;}
  }
  ordered.push(remaining.splice(best,1)[0]);
 }
 return ordered;
}
// Distance-potential construction in the ordered cluster DAG, augmented with
// 0-cost backward edges. All directed weights are nonnegative.
function prices(s,G,M){
 const k=G.length,cap=Array.from({length:k},()=>Array(k).fill(Infinity));
 M.phase='cut-capacities';
 for(let i=0;i<k;i++)for(let j=i+1;j<k;j++){
  let min=Infinity;for(const a of G[i])for(const b of G[j]){M.tick();min=Math.min(min,s.costs[a][b]);}
  cap[i][j]=min;
 }
 const d=Array(k).fill(Infinity),visited=Array(k).fill(false);d[0]=0;M.phase='cut-prices';
 for(let t=0;t<k;t++){
  let p=-1;for(let i=0;i<k;i++){M.tick();if(!visited[i]&&(p<0||d[i]<d[p]||d[i]===d[p]&&i<p))p=i;}
  if(p<0||!Number.isFinite(d[p]))throw Error('distance');
  visited[p]=true;
  if(p>0){M.tick();d[p-1]=Math.min(d[p-1],d[p]);}
  for(let j=p+1;j<k;j++){M.tick();d[j]=Math.min(d[j],d[p]+cap[p][j]);}
 }
 const lambda=d.slice(1).map((x,i)=>x-d[i]);
 if(lambda.some(x=>!Number.isSafeInteger(x)||x<0))throw Error('cut-dual');
 return {lambda,distances:d,lower:2*d.at(-1)};
}
function normaliseTour(path){
 const n=path.length,i=path.indexOf(0);const tour=path.slice(i).concat(path.slice(0,i));
 const reverse=[0,...tour.slice(1).reverse()];
 return tour.join(',')<=reverse.join(',')?tour:reverse;
}
// Forward two-frontier DP. After processing group i, each state is one
// Hamiltonian PATH on the prefix, with ordered endpoints (left,right).
function pathDP(s,G,M){
 M.phase='path-DP';
 const [startA,startB]=G[0],n=G.length;
 const first=(u,v)=>({cost:s.costs[u][v],u,v,previous:null,op:-1,a:u,b:v});
 let states=new Map([[key(startA,startB),first(startA,startB)],[key(startB,startA),first(startB,startA)]]);
 let transitions=0,peak=states.size;
 for(let i=1;i<n;i++){
  const [a,b]=G[i],next=new Map(),ab=s.costs[a][b];
  for(const z of states.values()){
   const u=z.u,v=z.v;
   // Each transition appends two vertices to a Hamiltonian path's
   // existing endpoints, never revisiting an internal vertex.
   const proposals=[
    [a,v,ab+s.costs[b][u],0],
    [b,v,ab+s.costs[a][u],1],
    [u,b,s.costs[v][a]+ab,2],
    [u,a,s.costs[v][b]+ab,3],
    [a,b,s.costs[a][u]+s.costs[v][b],4],
    [b,a,s.costs[b][u]+s.costs[v][a],5]
   ];
   for(const [left,right,extra,op] of proposals){
    M.tick();transitions++;
    const k=key(left,right),p=next.get(k),cost=z.cost+extra;
    // Stable first-seen equality breaks avoid allocating or comparing
    // complete partial tours during each transition.
    if(!p||cost<p.cost)next.set(k,{cost,u:left,v:right,previous:z,op,a,b});
   }
  }
  states=next;peak=Math.max(peak,states.size);
 }
 let best=null;for(const v of states.values()){
  M.tick();const cost=v.cost+s.costs[v.u][v.v];
  if(!best||cost<best.cost)best={cost,state:v};
 }
 if(!best)throw Error('no completion');
 const steps=[],cost=best.cost;let v=best.state;
 while(v.previous){M.tick();steps.push(v);v=v.previous;}
 let path=[v.a,v.b];
 for(let i=steps.length-1;i>=0;i--){
  const {a,b,op}=steps[i];M.tick(path.length+2);
  if(op===0)path=[a,b,...path];
  else if(op===1)path=[b,a,...path];
  else if(op===2)path=[...path,a,b];
  else if(op===3)path=[...path,b,a];
  else if(op===4)path=[a,...path,b];
  else if(op===5)path=[b,...path,a];
  else throw Error('transition receipt');
 }
 const tour=normaliseTour(path);
 if(T.tourCost(s,tour)!==cost)throw Error('path reconstruction');
 return {cost,tour,states:states.size,peak,transitions};
}
function validGroups(G,n){
 if(!Array.isArray(G)||G.length!==n/2||!G.every(g=>Array.isArray(g)&&g.length===2&&g.every(x=>Number.isInteger(x)&&x>=0&&x<n)&&g[0]<g[1]))return false;
 const vs=G.flat();return new Set(vs).size===n&&G[0].includes(0);
}
function lowerProof(s,G,lambda,M){
 const n=s.costs.length,k=G.length;
 if(!validGroups(G,n)||!Array.isArray(lambda)||lambda.length!==k-1||!lambda.every(x=>Number.isSafeInteger(x)&&x>=0))return {ok:false,reason:'shape'};
 const ix=Array(n);for(let i=0;i<k;i++)for(const v of G[i])ix[v]=i;
 const prefix=[0];for(const v of lambda)prefix.push(prefix.at(-1)+v);
 if(!Number.isSafeInteger(prefix.at(-1)))return {ok:false,reason:'price-overflow'};
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){
  M?.tick();const charged=Math.abs(prefix[ix[a]]-prefix[ix[b]]);
  if(charged>s.costs[a][b])return {ok:false,reason:'edge-capacity',edge:[a,b],charged,cost:s.costs[a][b]};
 }
 return {ok:true,lower:2*prefix.at(-1),minPrice:Math.min(...lambda)};
}
function cutCounts(tour,G){
 const n=tour.length,k=G.length,group=Array(n);
 for(let i=0;i<k;i++)for(const v of G[i])group[v]=i;
 return Array.from({length:k-1},(_,cut)=>tour.reduce((a,u,j)=>{
  const v=tour[(j+1)%n];return a+Number((group[u]<=cut)!==(group[v]<=cut));
 },0));
}
function solve(s,{maxWork=50000000}={}){
 if(!T.valid(s))throw Error('source');const M=meter(maxWork);
 try{
  if(s.costs.length%2)return {status:'UNKNOWN',reason:'odd-order',source:id(s),metrics:{work:M.work,stages:M.stages}};
  const G=groups(s,M),p=prices(s,G,M),tour=pathDP(s,G,M);
  M.phase='certificate-validation';
  const b=lowerProof(s,G,p.lambda,M);
  if(!b.ok||b.lower!==p.lower)throw Error('dual construction');
  const slack=tour.cost-b.lower,qualifies=slack>=0&&p.lambda.every(v=>2*v>slack);
  const candidate={source:id(s),status:qualifies?'OPTIMAL':'UNKNOWN',method:'priced-two-frontier',
    groups:G,prices:p.lambda,lower:b.lower,upper:{tour:tour.tour,cost:tour.cost},
    ...(qualifies?{cost:tour.cost,tour:tour.tour}:{reason:'cut-crossing-gap'}),
    plan:{slack,forcedCuts:p.lambda.filter(x=>2*x>slack).length,totalCuts:p.lambda.length,
      transitions:tour.transitions,peak:tour.peak},metrics:{work:M.work,stages:M.stages}};
  return candidate;
 }catch(e){if(e.message==='work')return {source:id(s),status:'UNKNOWN',reason:'work',metrics:{work:M.work,stages:M.stages}};throw e;}
}
// Independent top-down exact prefix endpoint recurrence. This does not trust
// the producer's dynamic table or the shortest-path price construction.
function minPrefix(s,G,M){
 const n=G.length,memo=new Map(),seen=new Set();
 function best(k,l,r){
  M.tick();
  if(l===r)return Infinity;
  const group=G[k],a=group[0],b=group[1];
  if(k===0)return (l===a&&r===b)||(l===b&&r===a)?s.costs[a][b]:Infinity;
  const K=k+','+l+','+r;if(memo.has(K))return memo.get(K);
  const cur=new Set(group),prior=G.slice(0,k).flat(),allNew=cur.has(l)&&cur.has(r);
  let value=Infinity;
  if(allNew){
   for(const x of prior)for(const y of prior)if(x!==y){
    M.tick();
    value=Math.min(value,best(k-1,x,y)+s.costs[l][x]+s.costs[y][r]);
   }
  }else if(cur.has(l)&&prior.includes(r)){
   const other=l===a?b:a;
   for(const x of prior)if(x!==r){M.tick();value=Math.min(value,best(k-1,x,r)+s.costs[l][other]+s.costs[other][x]);}
  }else if(cur.has(r)&&prior.includes(l)){
   const other=r===a?b:a;
   for(const y of prior)if(y!==l){M.tick();value=Math.min(value,best(k-1,l,y)+s.costs[y][other]+s.costs[other][r]);}
  }
  memo.set(K,value);return value;
 }
 const all=G.flat(),last=n-1;let lower=Infinity;
 for(const u of all)for(const v of all)if(u!==v){M.tick();
  lower=Math.min(lower,best(last,u,v)+s.costs[u][v]);
 }
 return {cost:lower,states:memo.size};
}
function verify(s,r,{maxWork=80000000}={}){
 let M;try{
  if(!T.valid(s)||!r||r.source!==id(s)||r.method!=='priced-two-frontier'||!['OPTIMAL','UNKNOWN'].includes(r.status)||!r.upper)return {ok:false,reason:'source/shape'};
  M=meter(maxWork);M.phase='source-bound';
  const cost=T.tourCost(s,r.upper.tour,M);
  if(cost===null||cost!==r.upper.cost)return {ok:false,reason:'tour'};
  M.phase='independent-cut-pricing';const bounds=lowerProof(s,r.groups,r.prices,M);
  if(!bounds.ok||r.lower!==bounds.lower)return {ok:false,reason:bounds.reason??'lower'};
  const slack=cost-bounds.lower,counts=cutCounts(r.upper.tour,r.groups);
  if(counts.some(c=>c!==2))return {ok:false,reason:'tour-cut-class'};
  M.phase='independent-prefix-DP';const q=minPrefix(s,r.groups,M);
  if(q.cost!==cost)return {ok:false,reason:'boundary-optimality',minimum:q.cost};
  const qualifying=slack>=0&&r.prices.every(v=>2*v>slack);
  if(r.status==='OPTIMAL'){
   if(!qualifying||r.cost!==cost||JSON.stringify(r.tour)!==JSON.stringify(r.upper.tour))return {ok:false,reason:'gap'};
   return {ok:true,method:r.method,work:M.work,states:q.states,lower:bounds.lower};
  }
  if(r.reason!=='cut-crossing-gap'||qualifying)return {ok:false,reason:'refusal'};
  return {ok:true,method:'scoped-refusal',work:M.work,states:q.states,lower:bounds.lower};
 }catch(e){return {ok:false,reason:e.message,work:M?.work??0};}
}
module.exports={solve,verify,groups,prices,pathDP,lowerProof,cutCounts,minPrefix};
