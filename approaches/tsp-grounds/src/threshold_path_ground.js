// TSP-006: suffix-price threshold selectors, two exceptions, and exact snapshot repair.
'use strict';
const T=require('./tsp_ground.js'),C=require('./cut_path_ground.js'),P=require('./exception_frontier_ground.js');
const fingerprint=s=>JSON.stringify({kind:s.kind,costs:s.costs});
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const clone=x=>JSON.parse(JSON.stringify(x));
function meter(limit){
 if(!Number.isSafeInteger(limit)||limit<0)throw Error('work option');
 return{work:0,phase:'setup',parts:{},tick(n=1){if(this.work+n>limit)throw Error('work');this.work+=n;this.parts[this.phase]=(this.parts[this.phase]||0)+n;}};
}
function qualified(p,B){
 return Array.isArray(p)&&p.length>=1&&p.length<=63&&p.every(v=>Number.isSafeInteger(v)&&v>0&&v<=1000000)&&
 Number.isSafeInteger(B)&&B>=0&&B<6*Math.min(...p);
}
function rank(a,b){
 let lo=0,hi=a.length;while(lo+1<hi){const mid=(lo+hi)>>1;if(a[mid]<=b)lo=mid;else hi=mid;}return lo;
}
// Each suffix threshold is the cost of a future word, NOT a history spend.
// At most two extra components total are affordable, so the thresholds
// are at most a quadratic number of single or pair price sums per suffix.
function formSelector(p,B,M=meter(Number.MAX_SAFE_INTEGER)){
 if(!qualified(p,B))throw Error('selector-width');
 const n=p.length,thresholds=Array(n+1);thresholds[n]=[0];
 M.phase='suffix-thresholds';
 for(let j=n-1;j>=0;j--){
  const out=new Set();
  for(const v of thresholds[j+1])for(let e=0;e<=2;e++){
   M.tick();const x=v+2*e*p[j];if(x<=B)out.add(x);
  }
  thresholds[j]=[...out].sort((a,b)=>a-b);
 }
 M.phase='reachable-interval-classes';
 const reachable=[[rank(thresholds[0],B)]],transitions=[];
 for(let j=0;j<n;j++){
  const ids=new Set(),rows=[];
  for(const i of reachable[j]){
   const v=thresholds[j][i],row=[];
   for(let e=0;e<=2;e++){
    M.tick();const b=v-2*e*p[j];
    const q=b<0?null:rank(thresholds[j+1],b);
    row.push(q);if(q!==null)ids.add(q);
   }
   rows.push([i,row]);
  }
  transitions.push(rows);reachable.push([...ids].sort((a,b)=>a-b));
 }
 return{schema:'tsp006.suffix-thresholds.v1',prices:p.slice(),budget:B,thresholds,reachable,transitions,
  suffixThresholds:thresholds.reduce((a,x)=>a+x.length,0),
  reachableClasses:reachable.reduce((a,x)=>a+x.length,0),rawHistorySpendsEnumerated:0};
}
// Independent formation: enumerate all zero/single/pair future charges.
// No producer recurrence and no historical spend values.
function verifySelector(p,B,r,M=meter(Number.MAX_SAFE_INTEGER)){
 if(!qualified(p,B)||!r||r.schema!=='tsp006.suffix-thresholds.v1'||!same(r.prices,p)||r.budget!==B)return{ok:false,reason:'shape'};
 M.phase='independent-thresholds';
 const n=p.length,expected=[];
 for(let j=0;j<=n;j++){
  const set=new Set([0]);
  for(let a=j;a<n;a++){
   M.tick();const x=2*p[a];if(x<=B)set.add(x);
   for(let b=a;b<n;b++){
    M.tick();const y=x+2*p[b];if(y<=B)set.add(y);
   }
  }
  expected.push([...set].sort((a,b)=>a-b));
 }
 if(!same(expected,r.thresholds))return{ok:false,reason:'suffix-cost-language'};
 // Independent rank by scan, not binary search. Every boundary has a
 // distinguishing concrete suffix word at its threshold.
 const index=(xs,b)=>{let i=0;while(i+1<xs.length&&xs[i+1]<=b){i++;M.tick();}return i;};
 M.phase='independent-class-transitions';
 let active=[index(expected[0],B)],count=active.length;
 if(!Array.isArray(r.reachable)||r.reachable.length!==n+1||!Array.isArray(r.transitions)||r.transitions.length!==n||!same(active,r.reachable[0]))return{ok:false,reason:'reachability'};
 for(let j=0;j<n;j++){
  const next=new Set(),rows=[];
  for(const i of active){
   const a=expected[j][i],row=[];
   for(let e=0;e<=2;e++){
    M.tick();const b=a-e*2*p[j],q=b<0?null:index(expected[j+1],b);
    row.push(q);if(q!==null)next.add(q);
   }
   rows.push([i,row]);
  }
  active=[...next].sort((a,b)=>a-b);count+=active.length;
  if(!same(rows,r.transitions[j])||!same(active,r.reachable[j+1]))return{ok:false,reason:'transition'};
 }
 if(r.suffixThresholds!==expected.reduce((a,x)=>a+x.length,0)||r.reachableClasses!==count||r.rawHistorySpendsEnumerated!==0)return{ok:false,reason:'metrics'};
 return{ok:true,classes:count,thresholds:r.suffixThresholds};
}
const canonical=cs=>cs.map(([a,b])=>a<=b?[a,b]:[b,a]).sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
const key=(cs,q)=>q+'|'+cs.map(p=>p.join(',')).join(';');
function initial(s,G,selector,U,M){
 const [a,b]=G[0],out=new Map(),q=selector.reachable[0][0];
 const row=selector.transitions[0].find(x=>x[0]===q)[1];
 for(const [components,cost,added] of [[[[a,b]],s.costs[a][b],[[a,b]]],[[[a,a],[b,b]],0,[]]]){
  M.tick();const cls=row[components.length-1];if(cls===null||cost>U)continue;
  out.set(key(components,cls),{components,cls,cost,added,prev:null});
 }
 return out;
}
function layer(s,G,selector,U,j,prev,M){
 const [a,b]=G[j],last=j===G.length-1,out=new Map(),table=last?null:new Map(selector.transitions[j]);
 for(const st of prev.values()){
  const row=last?[0,null,null]:table.get(st.cls);
  for(let count=1;count<=3;count++){
   const q=row[count-1];if(q===null||count>st.components.length+2)continue;
   for(const move of P.propose(st.components,a,b,count,M)){
    M.tick();
    const components=canonical(move.components);
    const w=move.added.reduce((v,[u,z])=>v+s.costs[u][z],0),cost=st.cost+w;
    if(cost>U)continue;
    const k=key(components,q),old=out.get(k);
    if(!old||cost<old.cost)out.set(k,{components,cls:q,cost,added:move.added,prev:st});
   }
  }
 }
 return out;
}
function finish(s,states,M){
 M.phase='close-and-lift';let win=null,cost=Infinity;
 for(const st of states.values()){
  M.tick();const [a,b]=st.components[0],v=st.cost+s.costs[a][b];
  if(v<cost){cost=v;win=st;}
 }
 if(!win)return null;
 const tour=P.tourFromRecord(s,win,M);
 if(T.tourCost(s,tour,M)!==cost)throw Error('lift');
 return{cost,tour};
}
// Stateful exact snapshot interpreter: fixed cut prices, budget, and
// selector. Its caches are private, source snapshots cloned. Every update
// validates the complete new source and feasible bound before cache reuse.
function createSession(groups,prices,B,{maxWork=80000000}={}){
 const G=clone(groups),p=prices.slice(),formation=meter(maxWork);
 if(!qualified(p,B))throw Error('selector-width');
 const selector=formSelector(p,B,formation),U=2*p.reduce((a,b)=>a+b,0)+B;
 let previous=null,cache=null;
 function update(s,witness,{maxWork:limit=maxWork}={}){
  const M=meter(limit);let changed=0,start=0;
  try{
   if(!T.valid(s))throw Error('source');
   M.phase='snapshot-admission';
   const price=C.lowerProof(s,G,p,M),w=T.tourCost(s,witness,M);
   if(!price.ok||w===null||w>U||price.lower!==U-B)
    return{status:'UNKNOWN',reason:'envelope-invalid',metrics:{work:M.work,parts:M.parts}};
   // Full snapshot difference, not a trusted caller-provided change list.
   const groupOf=Array(s.costs.length);G.forEach((g,j)=>g.forEach(u=>groupOf[u]=j));
   M.phase='snapshot-difference';
   if(previous){
    start=G.length;
    for(let a=0;a<s.costs.length;a++)for(let b=a+1;b<s.costs.length;b++){
     M.tick();if(s.costs[a][b]!==previous.costs[a][b]){
      changed++;start=Math.min(start,Math.max(groupOf[a],groupOf[b]));
     }
    }
   }
   const layers=previous?cache.slice(0,start):[];
   M.phase='repair-path-layers';
   for(let j=start;j<G.length;j++){
    const out=j===0?initial(s,G,selector,U,M):layer(s,G,selector,U,j,layers[j-1],M);
    if(!out.size)throw Error('empty layer');
    layers.push(out);
   }
   const result=finish(s,layers.at(-1),M);
   if(!result||result.cost>U)throw Error('missing feasible completion');
   // Commit only after successful source validation and complete solve.
   previous=clone(s);cache=layers;
   return{status:'OPTIMAL',method:'threshold-path-forest',source:fingerprint(s),groups:clone(G),prices:p.slice(),budget:B,
    upper:{tour:witness.slice(),cost:w},lower:price.lower,selector:clone(selector),cost:result.cost,tour:result.tour,
    metrics:{work:M.work,parts:M.parts,selectorFormationWork:formation.work,changedEdges:changed,
     reusedLayers:start,recomputedLayers:G.length-start,peakStates:Math.max(...layers.map(x=>x.size)),
     stateOccurrences:layers.reduce((v,x)=>v+x.size,0)}};
  }catch(e){if(e.message==='work'||e.message==='empty layer')return{status:'UNKNOWN',reason:e.message,metrics:{work:M.work,parts:M.parts}};throw e;}
 }
 return{update,formationWork:formation.work};
}
function solve(s,{maxWork=80000000}={}){
 if(!T.valid(s))throw Error('source');
 const base=C.solve(s,{maxWork});
 if(!base.groups||!base.prices||!base.upper)return{status:'UNKNOWN',reason:'no-price-ground'};
 const B=base.upper.cost-base.lower;
 if(!qualified(base.prices,B))return{status:'UNKNOWN',reason:'selector-width',lower:base.lower,upper:base.upper,prices:base.prices};
 try{
  const remaining=Math.max(0,maxWork-base.metrics.work);
  const session=createSession(base.groups,base.prices,B,{maxWork:remaining});
  const r=session.update(s,base.upper.tour,{maxWork:Math.max(0,remaining-session.formationWork)});
  if(r.metrics){r.metrics.sourceFormationWork=base.metrics.work;r.metrics.totalWork=base.metrics.work+session.formationWork+r.metrics.work;}
  return r;
 }catch(e){if(e.message==='work')return{status:'UNKNOWN',reason:'work'};throw e;}
}
// Independent source optimality. For small input, use unrestricted
// Held-Karp. On larger inputs, independently enumerate candidate edge
// masks and BFS connectivity with the RAW cumulative charge, not the
// symbolic interval quotient or producer union-find.
function independent(s,G,p,B,U,M){
 let states=new Map();const [a,b]=G[0];
 const put=(map,cs,spent,cost)=>{
  const k=key(cs,spent),old=map.get(k);
  if(!old||cost<old.cost)map.set(k,{cs,spent,cost});
 };
 put(states,[[a,b]],0,s.costs[a][b]);
 if(2*p[0]<=B)put(states,[[a,a],[b,b]],2*p[0],0);
 M.phase='independent-raw-path-forests';
 for(let j=1;j<G.length;j++){
  const [a,b]=G[j],last=j===G.length-1,next=new Map();
  for(const st of states.values()){
   const endpoints=[...new Set(st.cs.flat())],V=[...endpoints,a,b],
    candidates=[...endpoints.flatMap(u=>[[u,a],[u,b]]),[a,b]];
   for(let count=1;count<=(last?1:3);count++){
    const spent=st.spent+(last?0:2*(count-1)*p[j]);if(spent>B)continue;
    const need=st.cs.length+2-count;if(need<0)continue;
    // Enumerate fixed-cardinality masks; graph checks use adjacency/BFS.
    function walk(i,left,mask){
     M.tick();
     if(left){
      for(let k=i;k<=candidates.length-left;k++)walk(k+1,left-1,mask|(1<<k));
      return;
     }
     const adj=new Map(V.map(x=>[x,[]]));let cost=st.cost,ok=true;
     const add=(u,v)=>{adj.get(u).push(v);adj.get(v).push(u);};
     for(const [u,v] of st.cs)if(u!==v)add(u,v);
     for(let k=0;k<candidates.length;k++)if(mask&(1<<k)){
      const [u,v]=candidates[k];add(u,v);cost+=s.costs[u][v];
      if(adj.get(u).length>2||adj.get(v).length>2||cost>U){ok=false;break;}
     }
     if(!ok)return;
     const seen=new Set(),cs=[];
     for(const u of V){
      if(seen.has(u))continue;
      const queue=[u];seen.add(u);
      for(let z=0;z<queue.length;z++)for(const v of adj.get(queue[z]))if(!seen.has(v)){seen.add(v);queue.push(v);}
      const loose=queue.filter(v=>adj.get(v).length<2);
      if(queue.length===1)cs.push([u,u]);
      else if(loose.length===2&&loose.every(v=>adj.get(v).length===1))cs.push(loose);
      else return;
     }
     if(cs.length===count)put(next,canonical(cs),spent,cost);
    }
    walk(0,need,0);
   }
  }
  states=next;
 }
 let best=Infinity;for(const st of states.values()){M.tick();const [a,b]=st.cs[0];best=Math.min(best,st.cost+s.costs[a][b]);}
 return best;
}
function verify(s,r,{maxWork=120000000}={}){
 const M=meter(maxWork);
 try{
  if(!T.valid(s)||!r||r.status!=='OPTIMAL'||r.method!=='threshold-path-forest'||r.source!==fingerprint(s)||!r.upper)return{ok:false,reason:'source'};
  M.phase='source-proof';
  const price=C.lowerProof(s,r.groups,r.prices,M),w=T.tourCost(s,r.upper.tour,M),cost=T.tourCost(s,r.tour,M);
  if(!price.ok||r.lower!==price.lower||w===null||w!==r.upper.cost||cost===null||cost!==r.cost||cost>w||!qualified(r.prices,r.budget)||w>r.lower+r.budget)return{ok:false,reason:'price-tour'};
  const selector=verifySelector(r.prices,r.budget,r.selector,M);
  if(!selector.ok)return selector;
  const counts=C.cutCounts(r.tour,r.groups),charge=counts.reduce((sum,k,j)=>sum+(k-2)*r.prices[j],0);
  if(counts.some(k=>![2,4,6].includes(k))||charge>r.budget)return{ok:false,reason:'crossing-budget'};
  let optimum,method;
  if(s.costs.length<=10){
   const dense=T.denseReference(s);M.phase='dense-independent';M.tick(dense.work);
   optimum=dense.cost;method='unrestricted-held-karp';
  }else{
   optimum=independent(s,r.groups,r.prices,r.budget,r.lower+r.budget,M);method='raw-budget-bfs';
  }
  return{ok:optimum===cost,reason:optimum===cost?null:'optimality',optimum,method,work:M.work,parts:M.parts,selector};
 }catch(e){return{ok:false,reason:e.message,work:M.work};}
}
module.exports={formSelector,verifySelector,qualified,createSession,solve,verify,independent};
