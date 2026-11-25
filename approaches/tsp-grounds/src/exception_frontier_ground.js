// TSP-003: one-exception nested-cut Ground from exact priced crossing budgets.
'use strict';
const T=require('./tsp_ground.js'),C=require('./cut_path_ground.js');
const fingerprint=s=>JSON.stringify({kind:s.kind,costs:s.costs});
function meter(limit){if(!Number.isSafeInteger(limit)||limit<0)throw Error('work option');return{work:0,parts:{},phase:'prepare',tick(n=1){if(this.work+n>limit)throw Error('work');this.work+=n;this.parts[this.phase]=(this.parts[this.phase]||0)+n;}};}
const pair=(a,b)=>a<=b?[a,b]:[b,a];
function canonical(comps){const q=comps.map(c=>pair(c[0],c[1]));if(q.length===2&&(q[0][0]>q[1][0]||q[0][0]===q[1][0]&&q[0][1]>q[1][1]))[q[0],q[1]]=[q[1],q[0]];return q;}
const stateKey=(comps,used)=>Number(used)+':'+comps.map(x=>x.join(',')).join(';');
function propose(comps,a,b,count,M){
 const old=[...new Set(comps.flat())],vertices=[...old,a,b],position=new Map(vertices.map((v,i)=>[v,i]));
 const cand=[];for(const u of old){cand.push([u,a],[u,b]);}cand.push([a,b]);
 const src=[];
 for(const c of comps){if(c[0]!==c[1])src.push(c);}
 const priorDegree=new Map(vertices.map(x=>[x,0]));
 for(const [u,v] of src){priorDegree.set(u,1);priorDegree.set(v,1);}
 const results=[];
 function evaluate(edges){
  M.tick(1+edges.length);
  const p=vertices.map((_,i)=>i),degree=vertices.map(v=>priorDegree.get(v));
  const find=x=>{while(p[x]!==x)x=p[x]=p[p[x]];return x;};
  const link=(u,v)=>{let i=find(position.get(u)),j=find(position.get(v));if(i===j)return false;p[i]=j;return true;};
  for(const [u,v] of src)link(u,v);
  for(const [u,v] of edges){
   const i=position.get(u),j=position.get(v);degree[i]++;degree[j]++;
   if(degree[i]>2||degree[j]>2||!link(u,v))return;
  }
  const bins=new Map();for(let i=0;i<vertices.length;i++){const r=find(i),bin=bins.get(r)||[];bin.push(i);bins.set(r,bin);}
  if(bins.size!==count)return;
  const out=[];
  for(const bin of bins.values()){
   const end=bin.filter(i=>degree[i]<2).map(i=>vertices[i]);
   if(bin.length===1){if(end.length!==1||degree[bin[0]]!==0)return;out.push([end[0],end[0]]);}
   else{if(end.length!==2||degree[position.get(end[0])]!==1||degree[position.get(end[1])]!==1)return;out.push(pair(end[0],end[1]));}
  }
  results.push({components:canonical(out),added:edges.map(x=>x.slice())});
 }
 const target=comps.length+2-count;
 function choose(i,left,edges){
  if(!left){evaluate(edges);return;}
  for(let j=i;j<=cand.length-left;j++){M.tick();edges.push(cand[j]);choose(j+1,left-1,edges);edges.pop();}
 }
 choose(0,target,[]);
 return results;
}
function tourFromRecord(s,last,M){
 const edges=[];let cur=last;
 while(cur){M?.tick();if(cur.added)for(const e of cur.added){M?.tick();edges.push(e);}cur=cur.prev;}
 if(last.components.length!==1)throw Error('cycle components');
 const [u,v]=last.components[0];if(u===v)throw Error('single endpoint');
 edges.push([u,v]);
 const n=s.costs.length,adj=Array.from({length:n},()=>[]);M?.tick(n);
 for(const [a,b]of edges){M?.tick();adj[a].push(b);adj[b].push(a);}
 if(adj.some(x=>x.length!==2)||edges.length!==n)throw Error('cycle degrees');
 const tour=[0],seen=new Set([0]);let prev=-1,at=0;
 while(tour.length<n){M?.tick();const next=adj[at][0]===prev?adj[at][1]:adj[at][0];if(seen.has(next))throw Error('premature cycle');tour.push(next);seen.add(next);prev=at;at=next;}
 if(!adj[at].includes(0))throw Error('not closed');
 return tour;
}
function exact(s,G,lambda,slack,M){
 const groups=G.length,n=s.costs.length;
 M.phase='exception-interface';
 let states=new Map(),trials=0,peak=0;
 const [a,b]=G[0];
 const starter=[
  {components:[[a,b]],used:false,cost:s.costs[a][b],prev:null,added:[[a,b]]},
  {components:[[a,a],[b,b]],used:true,cost:0,prev:null,added:[]}
 ];
 for(const x of starter){
  if(x.components.length===2&&2*lambda[0]>slack)continue;
  states.set(stateKey(x.components,x.used),x);
 }
 peak=states.size;
 for(let step=1;step<groups;step++){
  const [a,b]=G[step],last=step===groups-1,next=new Map();
  for(const st of states.values())for(const target of last?[1]:[1,2]){
   const used=st.used || target===2;
   if(target===2 && (st.used||2*lambda[step]>slack))continue;
   const p=propose(st.components,a,b,target,M);
   for(const x of p){
    M.tick();trials++;const cost=st.cost+x.added.reduce((sum,[u,v])=>sum+s.costs[u][v],0);
    if(cost>slack+2*lambda.reduce((u,v)=>u+v,0))continue;
    const k=stateKey(x.components,used),old=next.get(k);
    if(!old||cost<old.cost)next.set(k,{components:x.components,used,cost,prev:st,added:x.added});
   }
  }
  states=next;peak=Math.max(peak,states.size);
 }
 let best=null;
 for(const st of states.values()){
  M.tick();if(st.components.length!==1)continue;
  const [u,v]=st.components[0],cost=st.cost+s.costs[u][v];
  if(!best||cost<best.cost)best={cost,state:st};
 }
 if(!best)throw Error('missing completion');
 M.phase='source-tour-reconstruction';const tour=tourFromRecord(s,best.state,M);
 if(T.tourCost(s,tour,M)!==best.cost)throw Error('reconstruction');
 return {cost:best.cost,tour,peak,states:states.size,trials};
}
function solve(s,{maxWork=50000000,forceException=false}={}){
 if(!T.valid(s)||typeof forceException!=='boolean')throw Error('options');
 const id=fingerprint(s),M=meter(maxWork);
 try{
  M.phase='source-cut-base';
  const prior=C.solve(s,{maxWork:Math.max(0,maxWork-M.work)});
  M.tick(prior.metrics?.work??0);
  if(prior.status==='OPTIMAL'&&!forceException)
   return {source:id,status:'OPTIMAL',method:'prior-two-frontier',cost:prior.cost,tour:prior.tour,previous:prior,metrics:{work:M.work,parts:M.parts}};
  if(!['OPTIMAL','UNKNOWN'].includes(prior.status)||!prior.groups||!prior.prices||!prior.upper)
   return {source:id,status:'UNKNOWN',reason:'no-cut-formation',previous:prior,metrics:{work:M.work,parts:M.parts}};
  const lambda=prior.prices,slack=prior.upper.cost-prior.lower,minPrice=Math.min(...lambda);
  if(!(minPrice>0&&slack>=0&&slack<4*minPrice))
   return {source:id,status:'UNKNOWN',reason:'interface-width',groups:prior.groups,prices:lambda,
    lower:prior.lower,upper:prior.upper,slack,metrics:{work:M.work,parts:M.parts}};
  const result=exact(s,prior.groups,lambda,slack,M);
  if(result.cost>prior.upper.cost)throw Error('candidate missing');
  return {source:id,status:'OPTIMAL',method:'priced-one-exception',groups:prior.groups,prices:lambda,
   lower:prior.lower,upper:prior.upper,slack,tour:result.tour,cost:result.cost,
   metrics:{work:M.work,parts:M.parts,peakStates:result.peak,finalStates:result.states,trials:result.trials}};
 }catch(e){if(e.message==='work')return{source:id,status:'UNKNOWN',reason:'work',metrics:{work:M.work,parts:M.parts}};throw e;}
}
// Independently evaluate a path-forest interface using graph adjacency and
// explicit edge-mask enumeration, rather than producer's disjoint-set and
// combination generator. No producer state table or tour history is consumed.
function independentMinimum(s,G,lambda,U,slack,M){
 const n=G.length,canonical2=parts=>{
  const cmp=(a,b)=>a[0]-b[0]||a[1]-b[1];
  return parts.map(p=>p[0]<p[1]?p:[p[1],p[0]]).sort(cmp);
 };
 const encode=(comps,used)=>String(Number(used))+':'+comps.map(c=>c.join(',')).join(';');
 const [a,b]=G[0],initial=[
  {comps:[[a,b]],used:false,cost:s.costs[a][b]},
  {comps:[[a,a],[b,b]],used:true,cost:0}
 ];
 let current=new Map(),peak=0,examined=0,accepted=0;
 for(const p of initial){
  if(p.used&&2*lambda[0]>slack)continue;
  current.set(encode(p.comps,p.used),p);
 }
 peak=current.size;
 for(let step=1;step<n;step++){
  M.phase='independent-interface';
  const [a,b]=G[step],next=new Map(),last=step===n-1;
  for(const st of current.values()){
   const endpoints=[...new Set(st.comps.flat())],V=[...endpoints,a,b],
     edges=[...endpoints.flatMap(u=>[[u,a],[u,b]]),[a,b]];
   for(const target of last?[1]:[1,2]){
    if(target===2&&(st.used||2*lambda[step]>slack))continue;
    const required=st.comps.length+2-target;
    for(let mask=0;mask<(1<<edges.length);mask++){
     M.tick();let count=0,x=mask;while(x){x&=x-1;count++;}
     if(count!==required)continue;
     examined++;
     const neighbors=new Map(V.map(u=>[u,[]])),
           degree=new Map(V.map(u=>[u,0]));
     for(const [u,v] of st.comps)if(u!==v){
      neighbors.get(u).push(v);neighbors.get(v).push(u);
      degree.set(u,degree.get(u)+1);degree.set(v,degree.get(v)+1);
     }
     let extra=0,good=true;
     for(let z=0;z<edges.length;z++)if(mask&(1<<z)){
      const [u,v]=edges[z];
      degree.set(u,degree.get(u)+1);degree.set(v,degree.get(v)+1);
      if(degree.get(u)>2||degree.get(v)>2){good=false;break;}
      neighbors.get(u).push(v);neighbors.get(v).push(u);extra+=s.costs[u][v];
     }
     if(!good||st.cost+extra>U)continue;
     const visit=new Set(),parts=[];
     for(const start of V){
      if(visit.has(start))continue;
      visit.add(start);const queue=[start],component=[];
      for(let i=0;i<queue.length;i++){
       const u=queue[i];component.push(u);
       for(const v of neighbors.get(u))if(!visit.has(v)){visit.add(v);queue.push(v);}
      }
      const loose=component.filter(v=>degree.get(v)<2);
      if(component.length===1){
       if(loose.length!==1||degree.get(loose[0])!==0){good=false;break;}
       parts.push([loose[0],loose[0]]);
      }else{
       if(loose.length!==2||loose.some(v=>degree.get(v)!==1)){good=false;break;}
       parts.push(loose);
      }
     }
     if(!good||parts.length!==target)continue;
     accepted++;
     const cs=canonical2(parts),used=st.used||target===2,k=encode(cs,used);
     const old=next.get(k),cost=st.cost+extra;
     if(!old||cost<old.cost)next.set(k,{comps:cs,used,cost});
    }
   }
  }
  current=next;peak=Math.max(peak,current.size);
 }
 let best=Infinity;
 for(const q of current.values())if(q.comps.length===1){
  M.tick();best=Math.min(best,q.cost+s.costs[q.comps[0][0]][q.comps[0][1]]);
 }
 return {cost:best,finalStates:current.size,peak,examined,accepted};
}
function verify(s,r,{maxWork=120000000}={}){
 let M;
 try{
  if(!T.valid(s)||!r||r.source!==fingerprint(s)||r.status!=='OPTIMAL')return {ok:false,reason:'source'};
  if(r.method==='prior-two-frontier'){
   if(r.previous?.status!=='OPTIMAL'||r.cost!==r.previous.cost||JSON.stringify(r.tour)!==JSON.stringify(r.previous.tour))return{ok:false,reason:'prior'};
   const q=C.verify(s,r.previous,{maxWork});
   return {ok:q.ok,method:r.method,reason:q.reason??null,work:q.work??0};
  }
  if(r.method!=='priced-one-exception'||!Array.isArray(r.groups)||!Array.isArray(r.prices)||!r.upper||!Array.isArray(r.tour))
   return {ok:false,reason:'shape'};
  M=meter(maxWork);
  M.phase='source-proof';
  const price=C.lowerProof(s,r.groups,r.prices,M);
  if(!price.ok||price.lower!==r.lower)return{ok:false,reason:'price'};
  const U=T.tourCost(s,r.upper.tour,M),W=T.tourCost(s,r.tour,M);
  if(U===null||U!==r.upper.cost||W===null||W!==r.cost||W>U)return {ok:false,reason:'tour'};
  const min=Math.min(...r.prices),slack=U-price.lower;
  if(!(min>0&&slack>=0&&slack<4*min)||r.slack!==slack)return {ok:false,reason:'exception-budget'};
  const crossings=C.cutCounts(r.tour,r.groups);
  if(crossings.some(v=>v!==2&&v!==4)||crossings.filter(v=>v===4).length>1)return{ok:false,reason:'crossing'};
  const extra=crossings.reduce((sum,count,i)=>sum+(count-2)*r.prices[i],0);
  if(extra>slack)return {ok:false,reason:'crossing-budget'};
  const q=independentMinimum(s,r.groups,r.prices,U,slack,M);
  if(q.cost!==r.cost)return {ok:false,reason:'independent-optimum',minimum:q.cost};
  return {ok:true,method:r.method,work:M.work,independentStates:q.finalStates,
   independentPeak:q.peak,examined:q.examined,accepted:q.accepted};
 }catch(e){return{ok:false,reason:e.message,work:M?.work??0};}
}
function verifyRefusal(s,r,{maxWork=10000000}={}){
 let M;
 try{
  if(!T.valid(s)||!r||r.source!==fingerprint(s)||r.status!=='UNKNOWN'||r.reason!=='interface-width')return {ok:false,reason:'shape'};
  M=meter(maxWork);const q=C.lowerProof(s,r.groups,r.prices,M);
  if(!q.ok||q.lower!==r.lower)return {ok:false,reason:'price'};
  const U=T.tourCost(s,r.upper.tour,M),slack=U-q.lower,min=Math.min(...r.prices);
  if(U===null||U!==r.upper.cost||r.slack!==slack||(min>0&&slack>=0&&slack<4*min))return {ok:false,reason:'unqualified'};
  return {ok:true,work:M.work};
 }catch(e){return {ok:false,reason:e.message,work:M?.work??0};}
}
module.exports={solve,verify,verifyRefusal,independentMinimum,exact,propose,tourFromRecord};
