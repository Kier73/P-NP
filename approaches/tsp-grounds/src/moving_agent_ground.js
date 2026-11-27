// TSP-007: revision-bound moving-agent completion Ground.
'use strict';
const T=require('./tsp_ground.js');
const bit=v=>v===0?0:1<<(v-1);
const pc=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
const members=x=>{let a=[];for(let v=1;x;v++,x>>>=1)if(x&1)a.push(v);return a;};
const edge=(u,v)=>u<v?u+','+v:v+','+u;
const clone=x=>JSON.parse(JSON.stringify(x));
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const initialHead=s=>JSON.stringify(['tsp007',s.kind,s.costs]);
const nextHead=(head,seq,changes)=>head+'\n'+JSON.stringify([seq,changes]);
const valid=s=>T.valid(s)&&s.costs.length<=16;
function meter(limit){
 if(!Number.isSafeInteger(limit)||limit<0)throw Error('work-limit');
 return {work:0,tick(n=1){if(this.work+n>limit)throw Error('work');this.work+=n;}};
}
// Exact forward Held-Karp from the current city. Schedule[t] specifies
// departure-edge prices at the t-th remaining move; a singleton schedule
// means frozen present costs. Independent direction, no cached DP used.
function oracle(schedule,current,remaining,{maxWork=100000000}={}){
 const M=meter(maxWork),R=remaining.slice(),n=R.length,full=(1<<n)-1;
 if(!Array.isArray(schedule)||!(schedule.length===1||schedule.length===n+1))throw Error('schedule');
 const at=t=>schedule.length===1?schedule[0]:schedule[t];
 const table=Array.from({length:full+1},()=>new Map());
 table[0].set(current,{cost:0,path:[]});
 for(let mask=0;mask<=full;mask++){
  const t=pc(mask);
  for(const [u,z] of table[mask])for(let j=0;j<n;j++)if(!(mask&(1<<j))){
   M.tick();const v=R[j],k=mask|(1<<j),cost=z.cost+at(t)[u][v],old=table[k].get(v);
   if(!old||cost<old.cost)table[k].set(v,{cost,path:[...z.path,v]});
  }
 }
 let best=null;
 for(const [u,z] of table[full]){
  M.tick();const cost=z.cost+at(n)[u][0];
  if(!best||cost<best.cost)best={cost,route:[...z.path,0]};
 }
 return {...best,work:M.work};
}
function createAgent(source,{maxWork=30000000}={}){
 if(!valid(source))throw Error('source');
 const n=source.costs.length,extent=1<<(n-1),full=extent-1;
 let costs=clone(source.costs),head=initialHead(source),revision=0,current=0,R=full,
  travelled=[0],paid=0,done=false;
 // A state is the sufficient intention (current endpoint, future subset).
 // No historical route order enters the continuation value.
 const key=(u,s)=>u*extent+s,decode=k=>[Math.floor(k/extent),k%extent];
 const table=new Map(),cold=meter(maxWork);
 function build(u,s){
  const k=key(u,s);if(table.has(k))return table.get(k);
  let cost=Infinity,next=0;
  if(!s){cold.tick();cost=costs[u][0];}
  else for(const v of members(s)){
   cold.tick();const child=build(v,s^bit(v)),x=costs[u][v]+child.cost;
   if(x<cost){cost=x;next=v;}
  }
  const z={cost,next};table.set(k,z);return z;
 }
 build(0,R);
 const initialWork=cold.work,initialStates=table.size;
 // Only states reachable from the *current* committed intention matter.
 // Once an internal state leaves this cone it can never be used again.
 function active(u,s){
  return (u===current&&s===R)||
   (u!==0&&(R&bit(u))!==0&&(s&~R)===0&&(s&bit(u))===0);
 }
 function status(){return {head,revision,current,remaining:members(R),travelled:travelled.slice(),paid,done};}
 function plan(){
  if(done)return null;
  const root=table.get(key(current,R)),route=[];let u=current,s=R;
  while(s){const z=table.get(key(u,s));route.push(z.next);u=z.next;s^=bit(u);}
  route.push(0);
  return {head,revision,move:travelled.length-1,from:current,to:root.next,
   edgeCost:costs[current][root.next],completionCost:root.cost,route};
 }
 function commit(proposal){
  const expected=plan();if(!expected||!equal(expected,proposal))return {ok:false,reason:'stale-or-invalid-plan'};
  const u=proposal.to;paid+=proposal.edgeCost;travelled.push(u);current=u;
  if(u===0)done=true;else R^=bit(u);
  return {ok:true,paid,done,current,remaining:members(R)};
 }
 // Event protocol: a trusted producer supplies ordered, complete deltas.
 // The canonical head is an exact lineage string, NOT authentication.
 // Validate all changes before work; stage both weights and DP entries.
 function revise(event,{maxWork:limit=maxWork}={}){
  if(done)return {ok:false,reason:'complete'};
  if(!event||event.kind!=='revision'||event.parent!==head||event.seq!==revision+1||event.seq>256||
     !Array.isArray(event.changes)||event.changes.length>n*(n-1)/2)
   return {ok:false,reason:'lineage'};
  const M=meter(limit),patch=new Map(),normalized=[];
  try{
   for(const row of event.changes){
    M.tick();
    if(!Array.isArray(row)||row.length!==4)return {ok:false,reason:'change-shape'};
    const [a,b,old,value]=row;
    if(!Number.isInteger(a)||!Number.isInteger(b)||a<0||b>=n||a>=b||
      !Number.isSafeInteger(value)||value<0||value>1000000||
      old!==costs[a][b]||patch.has(edge(a,b)))return {ok:false,reason:'change-precondition'};
    patch.set(edge(a,b),value);normalized.push(row.slice());
   }
   // Dirty state buckets ordered by remaining-set cardinality. Direct
   // dependencies are generated from changed endpoints, not a full scan.
   const buckets=Array.from({length:n},()=>new Set()),seen=new Set(),staged=new Map();
   let directSeeds=0,evaluated=0,valueChanges=0,policyOnlyChanges=0,parentChecks=0,relaxations=0;
   function enqueue(u,s,seed=false){
    M.tick();if(!active(u,s))return;
    const k=key(u,s);if(seen.has(k))return;
    if(!table.has(k))throw Error('missing-state');
    seen.add(k);buckets[pc(s)].add(k);if(seed)directSeeds++;
   }
   for(const [a,b,old,value] of normalized){
    if(old===value)continue;
    // Directed recurrence dependencies for undirected source edge.
    for(const [u,v] of [[a,b],[b,a]]){
     if(v===0){if(u===current&&R===0)enqueue(u,0,true);
      else if(u!==0&&(R&bit(u)))enqueue(u,0,true);continue;}
     if(u===current&&(R&bit(v)))enqueue(u,R,true);
     if(u!==0&&(R&bit(u))&&(R&bit(v))){
      const other=R^bit(u)^bit(v);
      for(let s=other;;s=(s-1)&other){
       enqueue(u,s|bit(v),true);if(s===0)break;
      }
     }
    }
   }
   const weight=(a,b)=>patch.has(edge(a,b))?patch.get(edge(a,b)):costs[a][b];
   const read=(u,s)=>staged.get(key(u,s))||table.get(key(u,s));
   for(let size=0;size<n;size++)for(const k of buckets[size]){
    M.tick();evaluated++;const [u,s]=decode(k),prior=table.get(k);
    let cost=Infinity,next=0;
    if(!s){M.tick();relaxations++;cost=weight(u,0);}
    else for(const v of members(s)){
     M.tick();relaxations++;const child=read(v,s^bit(v));if(!child)throw Error('missing-child');
     const x=weight(u,v)+child.cost;if(x<cost){cost=x;next=v;}
    }
    if(cost===prior.cost&&next===prior.next)continue;
    staged.set(k,{cost,next});
    if(cost===prior.cost){policyOnlyChanges++;continue;}
    valueChanges++;
    // Reverse dependencies: F(u,s) appears in F(w,s U {u}).
    // The active test rejects every retired historical branch.
    if(u!==0&&(R&bit(u))){
     const parentMask=s|bit(u);
     parentChecks++;enqueue(current,parentMask);
     for(const w of members(R&~parentMask)){parentChecks++;enqueue(w,parentMask);}
    }
   }
   for(const [a,b,,v] of normalized)costs[a][b]=costs[b][a]=v;
   for(const [k,z] of staged)table.set(k,z);
   head=nextHead(head,event.seq,normalized);revision=event.seq;
   return {ok:true,revision,changedEdges:normalized.filter(x=>x[2]!==x[3]).length,
    work:M.work,directSeeds,evaluated,valueChanges,policyOnlyChanges,parentChecks,relaxations,
    completionCost:table.get(key(current,R)).cost};
  }catch(e){
   if(e.message==='work')return {ok:false,reason:'work',work:M.work};
   throw e;
  }
 }
 return {status,plan,commit,revise,initialWork,initialStates};
}
// Independent trace replay. Reconstruct the authoritative source stream
// from the supplied initial matrix and deltas, and independently solve
// every move's current completion via forward Held-Karp. Does not call
// createAgent or trust its state/cache/telemetry.
function verifyTrace(source,events,{requireComplete=true,maxWork=100000000}={}){
 const M=meter(maxWork);
 try{
  if(!valid(source)||!Array.isArray(events))return {ok:false,reason:'source'};
  const n=source.costs.length,c=clone(source.costs),R=new Set(Array.from({length:n-1},(_,i)=>i+1));
  let current=0,head=initialHead(source),revision=0,paid=0,done=false,moves=0,observations=0;
  const path=[0];
  for(const e of events){
   if(done)return {ok:false,reason:'after-completion'};
   if(e.kind==='revision'){
    if(e.parent!==head||e.seq!==revision+1||e.seq>256||!Array.isArray(e.changes)||e.changes.length>n*(n-1)/2)
     return {ok:false,reason:'lineage'};
    const seen=new Set();
    for(const row of e.changes){
     M.tick();if(!Array.isArray(row)||row.length!==4)return{ok:false,reason:'change-shape'};
     const [a,b,old,v]=row,k=edge(a,b);
     if(!Number.isInteger(a)||!Number.isInteger(b)||a<0||b>=n||a>=b||seen.has(k)||
       c[a][b]!==old||!Number.isSafeInteger(v)||v<0||v>1000000)return {ok:false,reason:'change'};
     seen.add(k);
    }
    for(const [a,b,,v] of e.changes)c[a][b]=c[b][a]=v;
    head=nextHead(head,e.seq,e.changes);revision=e.seq;observations++;
   }else if(e.kind==='move'){
    const p=e.proposal;
    if(!p||p.head!==head||p.revision!==revision||p.move!==moves||p.from!==current||
     p.edgeCost!==c[current][p.to]||!Array.isArray(p.route)||p.route.length!==R.size+1||
     p.route.at(-1)!==0||p.route[0]!==p.to||
     !equal([...p.route.slice(0,-1)].sort((a,b)=>a-b),[...R].sort((a,b)=>a-b)))
     return {ok:false,reason:'plan'};
    let u=current,cost=0;for(const v of p.route){M.tick();cost+=c[u][v];u=v;}
    const ref=oracle([c],current,[...R],{maxWork:Math.max(0,maxWork-M.work)});M.tick(ref.work);
    if(cost!==ref.cost||p.completionCost!==ref.cost)return {ok:false,reason:'not-snapshot-optimal'};
    paid+=p.edgeCost;current=p.to;path.push(current);moves++;
    if(current===0)done=true;else R.delete(current);
   }else return {ok:false,reason:'event-kind'};
  }
  if(requireComplete&&!done)return {ok:false,reason:'incomplete'};
  return {ok:true,paid,path,moves,observations,done,work:M.work};
 }catch(e){return{ok:false,reason:e.message,work:M.work};}
}
module.exports={createAgent,verifyTrace,oracle};
