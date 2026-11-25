const H=require('../src/residual_potential.js'),P=require('../src/intention_portfolio.js'),C=require('../src/conflict_ground.js'),W=require('../src/watched_refutation.js'),saved=require('../evidence/SG-033-holdout.json');
function campaign(H,P,C,W,saved){
 const ok=(b,m)=>{if(!b)throw Error(m)},copy=x=>JSON.parse(JSON.stringify(x)),holds=(s,w)=>s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0)));
 let seed=3403401;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;};
 function random(n,m,planted){const w=Array.from({length:n},()=>rnd(2)),clauses=[];for(let k=0;k<m;k++){let V=new Set();while(V.size<3)V.add(1+rnd(n));const c=[...V].map(v=>rnd(2)?v:-v);if(planted&&!c.some(l=>w[Math.abs(l)-1]===Number(l>0)))c[0]*=-1;clauses.push(c);}return {kind:"cnf",n,clauses};}
 const stat=r=>({status:r.status,reason:r.reason??null,method:r.method??null,metrics:r.metrics,...(r.status==="SAT"?{witness:r.witness}:{})});
 function test(s,policies){let out={};for(let policy of policies){const r=policy==="prior"?P.run(s):H.run(s,{policy});ok(r.metrics.work<=P.cap(s),"envelope");if(r.status!=="UNKNOWN")ok(H.verify(s,r),"replay");out[policy]=stat(r);}ok(new Set(Object.values(out).filter(r=>r.status!=="UNKNOWN").map(r=>r.status)).size<=1,"disagreement");return out;}
 const diff={sources:128,decisions:0,SAT:0,UNSAT:0,unknown:0,tamper:0,watchedProposals:0};
 for(let i=0;i<128;i++){const n=3+rnd(5),s=random(n,n*(i%5),false);if(i%9===0)s.clauses.push([]);if(i%13===0)s.clauses.push([1,1,-1]);if(i%17===0)s.clauses.push([1,1]);
 let sat=false;for(let k=0;k<2**n;k++)if(holds(s,Array.from({length:n},(_,j)=>k>>j&1))){sat=true;break;}
 for(const policy of ["watched","weighted-watched","composed"]){const r=H.run(s,{policy});if(r.status==="UNKNOWN"){diff.unknown++;continue;}ok(r.status===(sat?"SAT":"UNSAT")&&H.verify(s,r),"oracle "+i);diff.decisions++;diff[r.status]++;const q=copy(r);if(r.status==="SAT")q.witness=[];else if(r.method==="hall")q.hall.proof.groups=[];else q.learned.pop();ok(!H.verify(s,q),"tamper");diff.tamper++;}
 const q=C.propose(s,{work:Math.min(P.cap(s),20000000),propagation:"watched"});if(q.status==="proposal"){ok(q.decision===(sat?"SAT":"UNSAT"),"proposal oracle");ok(C.verify(s,{...q,status:"exact"},20000000),"independent old checker");diff.watchedProposals++;}
 }
 const previous=saved.records.map(x=>({n:x.n,j:x.j,planted:x.planted,prior:x.policies.composed.status,policies:test(x.source,["prior","weighted","watched","weighted-watched","composed"])}));
 const fresh=[];for(const n of [24,48,96,192,384])for(let j=0;j<4;j++){const planted=j>=2,s=random(n,Math.floor(4.26*n),planted),policies=test(s,["prior","weighted-watched","composed"]);if(planted)ok(Object.values(policies).every(r=>r.status!=="UNSAT"),"planted");fresh.push({n,j,planted,source:s,policies});}
 const controls=[];
 function pigeon(k){let n=k*(k+1),clauses=[];const v=(p,h)=>p*k+h+1;for(let p=0;p<=k;p++){let L=Array.from({length:k},(_,h)=>v(p,h));if(k<=3)clauses.push(L);else{let a=++n;clauses.push([L[0],L[1],a]);for(let j=2;j<k-2;j++){let b=++n;clauses.push([-a,L[j],b]);a=b;}clauses.push([-a,L[k-2],L[k-1]]);}}for(let h=0;h<k;h++)for(let p=0;p<=k;p++)for(let q=p+1;q<=k;q++)clauses.push([-v(p,h),-v(q,h)]);return {kind:"cnf",n,clauses};}
 for(const k of [3,6,16,32]){const s=pigeon(k),sign=Array.from({length:s.n},()=>rnd(2)?1:-1);s.clauses=s.clauses.map(c=>c.map(l=>l*sign[Math.abs(l)-1]));let r=H.run(s);ok(r.status==="UNSAT"&&r.method==="hall"&&H.verify(s,r),"retained hall");controls.push({k,n:s.n,m:s.clauses.length,...stat(r)});}
 // Fixed cap and direct proof safety.
 ok(H.run({kind:"cnf",n:3,clauses:[[1]]},{work:0}).status==="UNKNOWN","zero work");ok(C.propose({kind:"cnf",n:3,clauses:[[1]]},{work:0,propagation:"watched",initialPhase:[0,0,0]}).status==="UNKNOWN","zero phase");
 return {seed:3403401,diff,previous,fresh,controls};
}
console.log(JSON.stringify(campaign(H,P,C,W,saved),null,2));
