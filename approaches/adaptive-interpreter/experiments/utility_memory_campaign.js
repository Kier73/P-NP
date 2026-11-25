const H=require('../src/utility_memory.js'),saved=require('../evidence/projection-residuals.json'),prev=require('../evidence/SG-025.json');
function campaign(H,saved,prev){
 const modes=["cold","all","bounded","utility"],ok=(b,m)=>{if(!b)throw Error(m)},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),copy=x=>JSON.parse(JSON.stringify(x));
 const vars=s=>Array.from({length:s.n},(_,i)=>i+1),holds=(s,w)=>s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0)));
 const enumerate=s=>Array.from({length:2**s.n},(_,k)=>vars(s).map((_,i)=>k>>i&1)).filter(w=>holds(s,w));
 const oracle=(E,q)=>E.some(x=>E.some(y=>!same(x,y)&&q.inputs.every(v=>x[v-1]===y[v-1])&&(q.target===null||x[q.target-1]!==y[q.target-1])))?"SAT":"UNSAT";
 const stat=r=>({status:r.status,exact:r.exact,reused:r.reused,total:r.total,withIndependentObserver:r.withIndependentObserver,heldOut:r.heldOut,memory:r.memory,cost:r.cost,peer:r.peer,repeatedReplay:r.repeatedReplay,batch:r.batch,observations:r.observations});
 const diff={sources:0,observations:0,tamper:0,totals:Object.fromEntries(modes.map(m=>[m,0])),heldOut:Object.fromEntries(modes.map(m=>[m,0])),reused:Object.fromEntries(modes.map(m=>[m,0])),skipped:0};
 let seed=30030,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 function schedule(n,count){const Q=[],seen=new Set();while(Q.length<count){const target=rnd(n+1)||null,inputs=Array.from({length:n},(_,i)=>i+1).filter(v=>v!==target&&rnd(3)===0),q={inputs,target},k=JSON.stringify(q);if(!seen.has(k)){seen.add(k);Q.push(q);}}return Q;}
 for(let i=0;i<48;i++){
  let n=3+rnd(5),s={kind:"cnf",n,clauses:[]};for(let j=0;j<n*(i%4);j++){let c=[];for(let k=0;k<3;k++){let v=1+rnd(n);c.push(rnd(2)?v:-v);}s.clauses.push(c);}if(i%7===0)s.clauses.push([1]);if(i%13===0)s.clauses.push([]);
  const E=enumerate(s),Q=schedule(n,12),expected=Q.map(q=>oracle(E,q));
  for(const mode of modes){
   const r=H.run(s,Q,{mode,capacity:4,proofCapacity:4});ok(r.status==="verified"&&same(expected,r.observations.map(x=>x.status)),"differential "+i+" "+mode);
   diff.observations+=Q.length;diff.totals[mode]+=r.withIndependentObserver;diff.heldOut[mode]+=r.heldOut.work;diff.reused[mode]+=r.reused;if(mode==="utility")diff.skipped+=r.memory.skipped;
   const cp=copy(r.checkpoint);cp.rows[0].status=cp.rows[0].status==="SAT"?"UNSAT":"SAT";ok(H.restore(s,cp).status!=="admitted","forged outcome");diff.tamper++;
  }diff.sources++;
 }
 const denseQ=[{inputs:[],target:1},{inputs:[35],target:1},{inputs:[53],target:1},{inputs:[53,61],target:1},{inputs:[],target:2},{inputs:[],target:3},{inputs:[1],target:2},{inputs:[1,2],target:null},{inputs:[53],target:2},{inputs:[1,61],target:3},{inputs:[2,35],target:null},{inputs:[1,2,53],target:61}];
 const smallQ=[{inputs:[],target:1},{inputs:[2],target:1},{inputs:[3],target:1},{inputs:[2,3],target:1},{inputs:[],target:2},{inputs:[],target:3},{inputs:[1],target:2},{inputs:[1,2],target:null},{inputs:[3],target:2},{inputs:[1,4],target:3},{inputs:[2,4],target:null},{inputs:[1,2,3],target:4}];
 const workloads=[];
 function measure(name,s,Q,opts={}){
  const results={};for(const mode of modes){const r=H.run(s,Q,{mode,capacity:4,proofCapacity:4,...opts});ok(r.status==="verified","workload "+name+" "+mode);results[mode]=stat(r);}
  for(let i=0;i<Q.length;i++){const E=modes.map(m=>results[m].observations[i].status).filter(x=>x!=="UNKNOWN");ok(new Set(E).size<=1,"inconsistent");}
  workloads.push({name,n:s.n,options:opts,intentions:Q,results});
 }
 for(const i of [3,6])measure("saved-"+i,saved.records[i].source,smallQ,{work:300000});
 for(const i of [10,11])measure("saved-"+i,saved.records[i].source,denseQ,{work:1000000});
 const LQ=[{inputs:[],target:null},{inputs:[50],target:null},{inputs:[50,82],target:null},{inputs:[50,82,83],target:null},{inputs:[1,50,82,83],target:null},{inputs:[],target:50},{inputs:[],target:82},{inputs:[],target:83},{inputs:[50],target:82},{inputs:[82],target:83},{inputs:[50,82,83],target:1},{inputs:[50,82],target:83}];
 measure("saved-8-prior-ledger",saved.records[8].source,LQ,{ledger:prev.records[8].certificate.ledger,work:500000});
 // Capacity sensitivity: fixed schedule, no access to its future outcomes.
 const sensitivity=[];for(const capacity of [1,2,4,8,16]){
  const r=H.run(saved.records[11].source,denseQ,{mode:"utility",capacity,proofCapacity:4,work:1000000});
  ok(r.status==="verified","capacity");sensitivity.push({capacity,...stat(r)});
 }
 // A separate receiver admits deltas, rejects stale revisions and corruptions
 // without changing its admitted revision, and reconstructs from a checkpoint.
 const s={kind:"cnf",n:3,clauses:[[-1,-2,3],[1,-3],[2,-3]]},Q=[{inputs:[],target:3},{inputs:[1],target:3},{inputs:[1,2],target:3},{inputs:[1,2],target:null},{inputs:[1],target:2},{inputs:[2],target:3}];
 const r=H.run(s,Q,{mode:"all",batchSize:2}),h=H.open(s);
 ok(h.apply(r.checkpoint.rows[0],{expectedRevision:1}).reason==="stale-revision"&&h.revision()===0,"stale");diff.tamper++;
 for(const row of r.checkpoint.rows){
  const bad=copy(row);bad.revision++;const before=h.revision();ok(h.apply(bad).status!=="admitted"&&h.revision()===before,"wrong revision");diff.tamper++;
  if(row.kind==="pair"){const x=copy(row);x.refs[0].revision=row.revision;ok(h.apply(x).status!=="admitted"&&h.revision()===before,"future pair");diff.tamper++;}
  if(row.kind==="root"&&row.status==="SAT"){const x=copy(row);x.x=x.y.slice();ok(h.apply(x).status!=="admitted"&&h.revision()===before,"identical witnesses");diff.tamper++;}
  ok(h.apply(row).status==="admitted","delta admit");
 }
 const cp=h.checkpoint(),restored=H.restore(s,cp);ok(restored.status==="admitted"&&same(restored.checkpoint(),cp),"restore");
 const bad=copy(cp);bad.source="modified";ok(H.restore(s,bad).status!=="admitted","source swap");diff.tamper++;
 // A returned checkpoint is detached from the admitted closure.
 cp.rows[0].status="UNKNOWN";ok(h.checkpoint().rows[0].status==="SAT","alias isolation");
 const stress={kind:"cnf",n:48,clauses:Array.from({length:48},(_,i)=>[i+1])},SQ=Array.from({length:24},(_,i)=>({target:i+1,inputs:Array.from({length:48},(_,j)=>j+1).filter(v=>v!==i+1&&((v+i*7)%48)<36)}));
 const stressResults={};for(const mode of modes){const r=H.run(stress,SQ,{mode,capacity:4,proofCapacity:4,work:100000,batchSize:8});ok(r.status==="verified"&&r.observations.every(q=>q.status==="UNSAT"),"stress");stressResults[mode]=stat(r);}
 ok(stressResults.utility.memory.skipped>0,"utility skip control");
 return {diff,stress:{intentions:SQ,results:stressResults},workloads:workloads.map(w=>({...w,options:{...w.options,ledger:w.options.ledger?{clauses:w.options.ledger.clauses.length}:null}})),sensitivity,control:{...stat(r),restoredRevision:restored.revision()}};
}
console.log(JSON.stringify(campaign(H,saved,prev),null,2));
