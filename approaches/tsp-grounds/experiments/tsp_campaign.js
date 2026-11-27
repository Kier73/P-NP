// TSP-001: exact proof-carrying edge Ground, independent verifier and counterexamples.
const T=require('../src/tsp_ground.js');
function campaign(){
  const check=(v,m)=>{if(!v)throw Error(m)};
  let seed=41041;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
  const dist=pts=>({kind:'symmetric-tsp',costs:pts.map((p,i)=>pts.map((q,j)=>i===j?0:Math.round(Math.hypot(p[0]-q[0],p[1]-q[1]))))});
  const circle=n=>dist(Array.from({length:n},(_,i)=>[Math.round(100000*Math.cos(2*Math.PI*i/n)),Math.round(100000*Math.sin(2*Math.PI*i/n))]));
  const euclidean=n=>dist(Array.from({length:n},()=>[rand(10000),rand(10000)]));
  const paired=n=>dist(Array.from({length:n},(_,i)=>[Math.floor(i/2)*5000+rand(300),i%2*40+rand(300)]));
  const nonmetric=n=>{const c=Array.from({length:n},()=>Array(n).fill(0));for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)c[i][j]=c[j][i]=1+rand(30000);return {kind:'symmetric-tsp',costs:c};};
  const build={circle,euclidean,paired,nonmetric};
  const headline=[],proven=Array(4).fill(0),counterexamples=[];
  for(const n of [8,10,12,14,16,18])for(const family of ['circle','euclidean','nonmetric','paired']){
    const s=build[family](n),r=T.solve(s,{rounds:24}),v=T.verify(s,r),ref=n<=16?T.denseReference(s):null;
    check(r.status==='OPTIMAL'&&v.ok,`headline ${n}/${family}`);
    if(ref)check(ref.status==='OPTIMAL'&&ref.cost===r.cost,`baseline ${n}/${family}`);
    if(family==='circle')check(r.method==='degree-two-ground'&&r.counts.allowed===n,`cycle collapse ${n}`);
    if(family==='paired'&&n>=12)check(r.method==='dense-held-karp',`poor dual should not prune ${n}`);
    if(ref&&r.metrics.work>ref.work)counterexamples.push({n,family,groundWork:r.metrics.work,referenceWork:ref.work});
    if(n>=14)headline.push({n,family,optimalCost:r.cost,initialTourCost:r.upper.cost,dualBound:r.dualLower,
      method:r.method,excluded:r.counts.excluded,originalEdges:r.counts.edges,groundWork:r.metrics.work,
      denseReferenceWork:ref?.work??null,independentVerified:v.ok,verifierWork:v.work,
      dpStates:r.metrics.dpStates,dpTransitions:r.metrics.dpTransitions});
    proven[['circle','euclidean','nonmetric','paired'].indexOf(family)]++;
  }
  const randomChecks={count:0,suboptimalUpper:0,degreeTwo:0,sparseDP:0,denseDP:0,metric:0,nonmetric:0};
  for(let n=3;n<=11;n++)for(let i=0;i<8;i++){
    const family=['euclidean','nonmetric','paired','circle'][i%4],s=build[family](n),r=T.solve(s,{rounds:12}),ref=T.denseReference(s),v=T.verify(s,r);
    check(ref.status==='OPTIMAL'&&r.status==='OPTIMAL'&&r.cost===ref.cost&&v.ok,`differential ${n}/${i}`);
    randomChecks.count++;randomChecks.suboptimalUpper+=Number(r.upper.cost>r.cost);
    randomChecks.degreeTwo+=Number(r.method==='degree-two-ground');
    randomChecks.sparseDP+=Number(r.method==='sparse-held-karp');
    randomChecks.denseDP+=Number(r.method==='dense-held-karp');
    randomChecks[family==='nonmetric'?'nonmetric':'metric']++;
  }
  // Exhaustive min-tour-with-edge oracle for the Lagrangian forced 1-tree.
  const forcedBounds={graphs:0,edges:0,potentialChecks:0,tourChecks:0};
  for(let n of [5,6,7])for(let sample=0;sample<4;sample++){
    const s=sample%2?nonmetric(n):euclidean(n),perms=[];
    function enumerate(path,unused){if(!unused.length){perms.push([0,...path]);return;}for(const v of unused)enumerate([...path,v],unused.filter(x=>x!==v));}
    enumerate([],Array.from({length:n-1},(_,i)=>i+1));
    for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){
      let forcedBest=Infinity;for(const t of perms){forcedBounds.tourChecks++;
        if(t.some((v,i)=>Math.min(v,t[(i+1)%n])===a&&Math.max(v,t[(i+1)%n])===b))forcedBest=Math.min(forcedBest,T.tourCost(s,t));}
      for(let k=0;k<3;k++){
        const p=Array.from({length:n},()=>rand(101)-50),m={tick(){}};
        const b1=T.oneTree(s,p,{a,b},m).lower,b2=T.oneTreeIndependent(s,p,{a,b},m);
        const basis=T.primBasis(s,p,m),b3=T.forcedFromBasis(s,p,{a,b},basis,m);
        check(b1===b2&&b2===b3&&b1<=forcedBest,'forced 1-tree soundness');forcedBounds.potentialChecks++;
      }
      forcedBounds.edges++;
    }
    forcedBounds.graphs++;
  }
  const largeStructural=[];
  for(const n of [24,32,48,64]){
    const s=circle(n),r=T.solve(s,{rounds:8}),v=T.verify(s,r);
    check(r.status==='OPTIMAL'&&r.method==='degree-two-ground'&&r.counts.allowed===n&&v.ok,`large circle certificate ${n}`);
    largeStructural.push({n,edges:r.counts.edges,excluded:r.counts.excluded,remaining:r.counts.allowed,optimalCost:r.cost,method:r.method,groundWork:r.metrics.work,verifierWork:v.work,verified:v.ok});
  }
  const degenerate=[];
  for(const n of [3,7,10])for(const value of [0,1000000]){
    const s={kind:'symmetric-tsp',costs:Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?0:value))};
    const r=T.solve(s),v=T.verify(s,r),dense=T.denseReference(s);
    check(v.ok&&r.status==='OPTIMAL'&&r.cost===n*value&&dense.cost===r.cost,'degenerate uniform weights');
    degenerate.push({n,weight:value,result:r.cost,method:r.method,work:r.metrics.work});
  }
  const backendEnvelope=T.solve({kind:'symmetric-tsp',costs:Array.from({length:20},(_,i)=>Array.from({length:20},(_,j)=>i===j?0:1))});
  check(backendEnvelope.status==='UNKNOWN'&&backendEnvelope.reason==='exact-backend-envelope','bounded DP must refuse, not claim optimality');
  const ring=circle(16),original=T.solve(ring,{rounds:24}),clone=x=>JSON.parse(JSON.stringify(x));
  check(original.method==='degree-two-ground'&&original.excluded.length,'expected structural certificate');
  const tamper={source:false,cost:false,upper:false,edgeLower:false,duplicate:false,potential:false,method:false,tour:false,budget:false};
  let q=clone(original);q.source+='forged';tamper.source=!T.verify(ring,q).ok;
  q=clone(original);q.cost++;tamper.cost=!T.verify(ring,q).ok;
  q=clone(original);q.upper.cost--;tamper.upper=!T.verify(ring,q).ok;
  q=clone(original);q.excluded[0].lower++;tamper.edgeLower=!T.verify(ring,q).ok;
  q=clone(original);q.excluded.push(clone(q.excluded[0]));tamper.duplicate=!T.verify(ring,q).ok;
  q=clone(original);q.excluded[0].potential=999;tamper.potential=!T.verify(ring,q).ok;
  q=clone(original);q.method='made-up';tamper.method=!T.verify(ring,q).ok;
  q=clone(original);[q.tour[1],q.tour[3]]=[q.tour[3],q.tour[1]];tamper.tour=!T.verify(ring,q).ok;
  const low=T.solve(ring,{maxWork:0});tamper.budget=low.status==='UNKNOWN'&&low.reason==='work';
  check(Object.values(tamper).every(Boolean),'must reject each forged proof');
  const changed=clone(ring);changed.costs[0][1]++;changed.costs[1][0]++;
  check(!T.verify(changed,original).ok,'source binding');
  return {schema:'TSP-001',domain:'symmetric complete nonnegative safe-integer edge costs; depot fixed at 0',
    headline,largeStructural,randomChecks,forcedBounds,proven,degenerate,tamper,counterexamples,
    takeaway:{allHeadlineOptimal:true,sourceTamperRejected:true,exhaustiveGroundIndependent:true,backendEnvelope:'scoped UNKNOWN on 20-city uniform cost source',
      proofModes:['degree-two-ground','sparse-held-karp','dense-held-karp'],
      researchScope:'finite exact benchmark; no universal polynomial-time TSP claim'}};
}
console.log(JSON.stringify(campaign(),null,2));
