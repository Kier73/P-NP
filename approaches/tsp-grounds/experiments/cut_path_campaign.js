// TSP-002: cut-price Ground, exact prefix-two-frontier reconstruction and refusals.
const C=require('../src/cut_path_ground.js'),T=require('../src/tsp_ground.js');
function campaign(){
 const ok=(v,m)=>{if(!v)throw Error(m)},clone=x=>JSON.parse(JSON.stringify(x));
 let seed=41041;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const dist=pts=>({kind:'symmetric-tsp',costs:pts.map((p,i)=>pts.map((q,j)=>i===j?0:Math.round(Math.hypot(p[0]-q[0],p[1]-q[1]))))});
 const circle=n=>dist(Array.from({length:n},(_,i)=>[Math.round(100000*Math.cos(2*Math.PI*i/n)),Math.round(100000*Math.sin(2*Math.PI*i/n))]));
 const euclidean=n=>dist(Array.from({length:n},()=>[rand(10000),rand(10000)]));
 const nonmetric=n=>{const c=Array.from({length:n},()=>Array(n).fill(0));for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)c[i][j]=c[j][i]=1+rand(30000);return {kind:'symmetric-tsp',costs:c};};
 const paired=n=>dist(Array.from({length:n},(_,i)=>[Math.floor(i/2)*5000+rand(300),i%2*40+rand(300)]));
 const families={circle,euclidean,nonmetric,paired};
 const controls=[],refusals=[],counterpressure=[];
 let paired16=null,nonmetric16=null;
 for(const n of [8,10,12,14,16,18])for(const family of ['circle','euclidean','nonmetric','paired']){
  const s=families[family](n),r=C.solve(s),v=C.verify(s,r),ref=n<=16?T.denseReference(s):null;
  ok(v.ok,"independent cut replay "+n+'/'+family);
  if(ref)ok(ref.status==='OPTIMAL',"dense control "+n+'/'+family);
  if(r.status==='OPTIMAL'){
   ok(family==='paired',"unexpected unqualified family "+n+'/'+family);
   if(ref)ok(r.cost===ref.cost,"source optimum mismatch "+n+'/'+family);
   controls.push({n,family,minimum:r.cost,cutLower:r.lower,slack:r.plan.slack,minCutPrice:Math.min(...r.prices),
    certifiedCuts:r.plan.forcedCuts,work:r.metrics.work,verifierWork:v.work,verifierStates:v.states,
    baselineWork:ref?.work??null,baselineMinimum:ref?.cost??null});
  }else{
   ok(r.status==='UNKNOWN'&&r.reason==='cut-crossing-gap',"refusal class");
   if(ref && r.upper.cost!==ref.cost)counterpressure.push({n,family,restrictedCost:r.upper.cost,globalMinimum:ref.cost});
   refusals.push({n,family,reason:r.reason,lower:r.lower,restrictedCost:r.upper.cost,gap:r.plan.slack,
    certifiedCuts:r.plan.forcedCuts,totalCuts:r.plan.totalCuts,work:r.metrics.work,verified:v.ok});
  }
  if(n===16&&family==='paired')paired16={s,receipt:r};
  if(n===16&&family==='nonmetric')nonmetric16={s,receipt:r};
 }
 ok(paired16?.receipt.status==='OPTIMAL'&&paired16.receipt.cost===70585,"TSP-001 paired counterexample repaired");
 // New 20..128-city family, beyond the bitmask Held-Karp envelope.
 let rand2=2917;const next=n=>{rand2=(Math.imul(rand2,1664525)+1013904223)>>>0;return(rand2>>>8)%n};
 const extended=(n,gap)=>dist(Array.from({length:n},(_,i)=>[Math.floor(i/2)*gap+next(300),i%2*40+next(300)]));
 const scale=[];
 for(const n of [20,24,32,48,64,96,128])for(const gap of [5000,10000]){
  if(Math.ceil(n/2)*gap>750000)continue;
  const s=extended(n,gap),r=C.solve(s,{maxWork:10000000}),v=C.verify(s,r,{maxWork:10000000});
  ok(v.ok,"scaled proof or scoped refusal "+n+'/'+gap);
  if(n<=96||gap===10000)ok(r.status==='OPTIMAL',"qualified scaled family "+n+'/'+gap);
  if(n===128&&gap===5000)ok(r.status==='UNKNOWN'&&r.reason==='cut-crossing-gap',"large counterpressure");
  scale.push({n,gap,status:r.status,reason:r.reason??null,restrictedCost:r.upper.cost,
   lower:r.lower,slack:r.plan.slack,minPrice:Math.min(...r.prices),
   certifiedCuts:r.plan.forcedCuts,totalCuts:r.plan.totalCuts,
   work:r.metrics.work,independentReplay:v.work,states:v.states,verified:v.ok});
 }
 // Independent exhaustive tour oracle for small random input:
 // the two-frontier DP must equal the optimum over exactly the tours
 // crossing every prefix cut twice, not merely find *a* valid tour.
 let seed3=222002;const rr=n=>{seed3=(Math.imul(seed3,1664525)+1013904223)>>>0;return(seed3>>>8)%n};
 const oracle={sources:0,allTours:0,qualified:0,nonqualified:0,cutConstrainedTours:0,mismatches:0};
 for(const n of [4,6,8])for(let sample=0;sample<9;sample++){
  const costs=Array.from({length:n},()=>Array(n).fill(0));
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)costs[i][j]=costs[j][i]=sample%3===0?rr(6):1+rr(25000);
  const s={kind:'symmetric-tsp',costs},receipt=C.solve(s),proof=C.verify(s,receipt);
  ok(proof.ok,'oracle receipt');
  let full=Infinity,restricted=Infinity;
  function enumerate(prefix,left){
   if(!left.length){
    const tour=[0,...prefix],cost=T.tourCost(s,tour);oracle.allTours++;
    if(cost<full)full=cost;
    if(C.cutCounts(tour,receipt.groups).every(v=>v===2)){
     oracle.cutConstrainedTours++;restricted=Math.min(restricted,cost);
    }
    return;
   }
   for(const v of left)enumerate([...prefix,v],left.filter(x=>x!==v));
  }
  enumerate([],Array.from({length:n-1},(_,i)=>i+1));
  ok(receipt.upper.cost===restricted,'restricted tour DP vs brute oracle '+n+'/'+sample);
  if(receipt.status==='OPTIMAL'){
   ok(receipt.cost===full,'qualified optimal source vs brute');oracle.qualified++;
  }else oracle.nonqualified++;
  oracle.sources++;
 }
 const tamper={source:false,groups:false,price:false,lower:false,tour:false,cost:false,method:false,forcedClaim:false,budget:false,odd:false,alteredMatrix:false};
 const s=paired16.s,r=paired16.receipt;
 let z=clone(r);z.source+='!';tamper.source=!C.verify(s,z).ok;
 z=clone(r);z.groups[1][0]=z.groups[0][0];tamper.groups=!C.verify(s,z).ok;
 z=clone(r);z.prices[0]+=999999;tamper.price=!C.verify(s,z).ok;
 z=clone(r);z.lower++;tamper.lower=!C.verify(s,z).ok;
 z=clone(r);[z.tour[1],z.tour[3]]=[z.tour[3],z.tour[1]];tamper.tour=!C.verify(s,z).ok;
 z=clone(r);z.cost++;tamper.cost=!C.verify(s,z).ok;
 z=clone(r);z.method='guessed-optimum';tamper.method=!C.verify(s,z).ok;
 z=clone(nonmetric16.receipt);z.status='OPTIMAL';z.cost=z.upper.cost;z.tour=z.upper.tour;tamper.forcedClaim=!C.verify(nonmetric16.s,z).ok;
 tamper.budget=C.solve(s,{maxWork:0}).status==='UNKNOWN';
 const odd={kind:'symmetric-tsp',costs:Array.from({length:7},(_,i)=>Array.from({length:7},(_,j)=>i===j?0:1))};
 tamper.odd=C.solve(odd).reason==='odd-order';
 const altered=clone(s);altered.costs[0][1]++;altered.costs[1][0]++;
 tamper.alteredMatrix=!C.verify(altered,r).ok;
 ok(Object.values(tamper).every(Boolean),'all adversarial receipt refusals');
 const result={schema:'TSP-002',theorem:'nonnegative source-valid nested cut prices + U < L+2*minPrice forces exactly two crossings for every U-or-better tour',controls,
  scale,refusals,counterpressure,oracle,tamper,takeaway:{sameTSP001Paired16Minimum:70585,
   sameTSP001Paired16DenseWork:3932190,oldTSP001Paired16Work:3972437,newGroundWork:r.metrics.work,
   newIndependentVerifierWork:C.verify(s,r).work,
   largeQualified:scale.filter(x=>x.status==='OPTIMAL').length,
   qualifiedNoSubsetDP:true,arbitraryNonmetricAcceptedAsInput:true,
   claim:'exact source-qualified family; general TSP complexity remains open'}};
 return result;
}
console.log(JSON.stringify(campaign(),null,2));
