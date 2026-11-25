// TSP-007: exact causal movements, dependency repair, and noisy-city controls.
'use strict';
const A=require('../src/moving_agent_ground.js');
const check=(v,m)=>{if(!v)throw Error(m);},clone=x=>JSON.parse(JSON.stringify(x));
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function source(n,seed){
 const random=k=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%k;};
 const costs=Array.from({length:n},()=>Array(n).fill(0));
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)costs[i][j]=costs[j][i]=10+random(100);
 return {kind:'symmetric-tsp',costs};
}
function evaluate(s,mode){
 const n=s.costs.length,agent=A.createAgent(s),c=clone(s.costs),events=[],schedule=[],steps=[];
 const initial=agent.plan().route;
 let seed=58225,revisionWork=0,referenceWork=0,frozen=0,frozenAt=0,staleRejected=0;
 const rand=k=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%k;};
 // The scheduled case is fixed solely from the initial matrix and initial
 // route, before any live movements. The reactive case is not exogenous.
 const calendar=[];
 if(mode==='scheduled'){
  let at=0;const predicted=clone(c);
  for(let t=0;t<n;t++){
   const dest=initial[t],a=Math.min(at,dest),b=Math.max(at,dest),rows=[];
   if(t){
    const old=predicted[a][b],value=old+300;
    rows.push([a,b,old,value]);predicted[a][b]=predicted[b][a]=value;
    // Mix a second edge with a possible increase or decrease.
    let u=rand(n),v=rand(n);if(u>v)[u,v]=[v,u];
    if(u!==v&&(u!==a||v!==b)){
     const old=predicted[u][v],next=10+rand(100);
     rows.push([u,v,old,next]);predicted[u][v]=predicted[v][u]=next;
    }
   }
   calendar.push(rows);at=dest;
  }
 }
 for(let t=0;t<n;t++){
  const before=agent.plan(),state=agent.status();
  let metrics=null,changes=[];
  if(mode==='scheduled')changes=calendar[t];
  if(mode==='reactive'&&t){
   const a=Math.min(before.from,before.to),b=Math.max(before.from,before.to);
   changes=[[a,b,c[a][b],c[a][b]+100]];
  }
  if(changes.length){
   const event={kind:'revision',parent:state.head,seq:state.revision+1,changes:clone(changes)};
   metrics=agent.revise(event);check(metrics.ok,'admit revision '+t);
   events.push(event);revisionWork+=metrics.work;
   for(const [a,b,,v] of changes)c[a][b]=c[b][a]=v;
   check(!agent.commit(before).ok,'stale plan');staleRejected++;
  }
  schedule.push(clone(c));const p=agent.plan(),r=A.oracle([c],p.from,agent.status().remaining);
  check(p.completionCost===r.cost,'fresh exact completion at move '+t);
  referenceWork+=r.work;
  const result=agent.commit(p);check(result.ok,'commit');
  events.push({kind:'move',proposal:p});
  steps.push({step:t,from:p.from,to:p.to,paidEdge:p.edgeCost,completion:p.completionCost,
   freshRelaxations:r.work,revision:metrics?{
    changes:clone(changes),work:metrics.work,directSeeds:metrics.directSeeds,
    evaluated:metrics.evaluated,valueChanges:metrics.valueChanges,
    policyOnlyChanges:metrics.policyOnlyChanges,relaxations:metrics.relaxations,
    parentChecks:metrics.parentChecks}:null});
  frozen+=c[frozenAt][initial[t]];frozenAt=initial[t];
 }
 const verified=A.verifyTrace(s,events);check(verified.ok&&verified.paid===agent.status().paid,'independent replay');
 const hindsight=A.oracle(schedule,0,Array.from({length:n-1},(_,i)=>i+1));
 check(hindsight.cost<=verified.paid&&hindsight.cost<=frozen,'hindsight lower bound for realized schedule');
 return {summary:{n,mode,initialTour:initial,initialStaticMinimum:A.oracle([s.costs],0,Array.from({length:n-1},(_,i)=>i+1)).cost,
  travelled:verified.path,paid:verified.paid,frozenOnRealizedSchedule:frozen,hindsightOnRealizedSchedule:hindsight.cost,
  regretAgainstHindsight:verified.paid-hindsight.cost,initialWork:agent.initialWork,
  initialStates:agent.initialStates,revisionWork,freshRelaxations:referenceWork,
  independentReplayWork:verified.work,staleRejected,steps},events};
}
function campaign(){
 const scheduled=evaluate(source(12,2917),'scheduled'),reactive=evaluate(source(12,2917),'reactive');
 check(reactive.summary.paid>reactive.summary.frozenOnRealizedSchedule,'retain negative reactive control');
 // Test internal dependencies, retired edges, ties, decreases, and
 // transactional safety before and after a move.
 const s=source(10,862917),a=A.createAgent(s),c=clone(s.costs);
 const events=[];let accepted=0,comparisons=0,nonlocalUpdates=0,policyOnlyChanges=0;
 function change(rows,limit){
  const st=a.status(),e={kind:'revision',seq:st.revision+1,parent:st.head,changes:clone(rows)};
  const r=a.revise(e,limit===undefined?{}:{maxWork:limit});
  if(r.ok){accepted++;events.push(e);for(const [u,v,,w] of rows)c[u][v]=c[v][u]=w;
   const p=a.plan(),fresh=A.oracle([c],p.from,a.status().remaining);
   check(p.completionCost===fresh.cost,'fresh after arbitrary revision');comparisons++;
   nonlocalUpdates+=Number(r.parentChecks>0);policyOnlyChanges+=r.policyOnlyChanges;}
  return r;
 }
 let p=a.plan(),st=a.status();
 const wrong={kind:'revision',seq:st.revision+2,parent:st.head,changes:[]};
 check(!a.revise(wrong).ok&&eq(st,a.status()),'gap');
 check(!a.revise({...wrong,seq:st.revision+1,parent:'foreign'}).ok,'foreign');
 check(!change([[1,2,c[1][2]+1,0]]).ok&&eq(st,a.status()),'stale expected value');
 check(!change([[1,2,c[1][2],1],[1,2,c[1][2],2]]).ok,'duplicate edge');
 check(!change([[1,2,c[1][2],-1]]).ok,'invalid negative');
 check(!change([[1,2,c[1][2],0],[2,3,c[2][3]+1,5]]).ok&&eq(st,a.status()),'atomic invalid patch');
 const exhausted=change([[1,2,c[1][2],0]],5);
 check(!exhausted.ok&&exhausted.reason==='work'&&eq(st,a.status())&&eq(p,a.plan()),'rollback after repair starts');
 const internal=change([[1,2,c[1][2],0],[3,4,c[3][4],1000]]);
 check(internal.ok&&internal.parentChecks>0&&internal.valueChanges>0,'nonlocal repair propagates');
 check(!a.commit(p).ok,'stale revision');
 p=a.plan();check(a.commit(p).ok,'first movement');events.push({kind:'move',proposal:p});
 p=a.plan();check(a.commit(p).ok,'second movement');events.push({kind:'move',proposal:p});
 // Edge linking depot to the first visited city has no future dependency.
 const first=a.status().travelled[1],retired=change([[0,first,c[0][first],c[0][first]+500]]);
 check(retired.ok&&retired.evaluated===0,'retired edge');
 let seed=38123;const rand=k=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%k;};
 for(let t=0;t<30;t++){
  const x=rand(10),y=rand(10);if(x===y)continue;
  const u=Math.min(x,y),v=Math.max(x,y);
  const r=change([[u,v,c[u][v],rand(200)]]);check(r.ok,'mixed revision');
 }
 const empty=change([]);check(empty.ok&&empty.evaluated===0,'empty observation');
 while(!a.status().done){const plan=a.plan();check(a.commit(plan).ok,'completion');events.push({kind:'move',proposal:plan});}
 check(A.verifyTrace(s,events).ok,'arbitrary mixed replay');
 const corruptions=[
  x=>{x.find(e=>e.kind==='revision').parent+='x';},
  x=>{x.find(e=>e.kind==='revision').seq++;},
  x=>{x.find(e=>e.kind==='revision').changes[0][2]++;},
  x=>{x.find(e=>e.kind==='move').proposal.completionCost++;},
  x=>{x.find(e=>e.kind==='move').proposal.edgeCost++;},
  x=>{x.find(e=>e.kind==='move').proposal.route[0]=0;},
  x=>{x.find(e=>e.kind==='move').proposal.head+='x';},
  x=>{x.pop();},
  x=>{x.push(clone(x.at(-1)));},
 ];
 for(const mutate of corruptions){const z=clone(scheduled.events);mutate(z);check(!A.verifyTrace(source(12,2917),z).ok,'corrupt trace');}
 // Independent tie control: all edges equal, decrease one internal edge,
 // then return to equality; verify lexicographic policy reconstruction.
 const tie={kind:'symmetric-tsp',costs:Array.from({length:6},(_,i)=>Array.from({length:6},(_,j)=>i===j?0:10))};
 const ta=A.createAgent(tie);
 const x=ta.revise({kind:'revision',seq:1,parent:ta.status().head,changes:[[2,3,10,9]]});
 check(x.ok&&ta.plan().completionCost===59,'tie decrease');
 const y=ta.revise({kind:'revision',seq:2,parent:ta.status().head,changes:[[2,3,9,10]]});
 check(y.ok&&ta.plan().completionCost===60&&eq(ta.plan().route,[1,2,3,4,5,0]),'tie restoration');
 return {schema:'TSP-007',scheduled:scheduled.summary,reactive:reactive.summary,
  controls:{acceptedRevisions:accepted,freshComparisons:comparisons,nonlocalUpdates,policyOnlyChanges,
   internal,retired,empty,rollback:exhausted,corruptedTracesRejected:corruptions.length,
   tieRestoration:true},
  scope:'Causal snapshot-optimal completion, discrete departures, trusted complete delta authority. Hindsight uses the realized sequence of cost matrices, not unknown future information; reactive baseline is not a counterfactual policy experiment. Work counts selected deterministic operations, not wall-clock latency.'};
}
console.log(JSON.stringify(campaign(),null,2));
