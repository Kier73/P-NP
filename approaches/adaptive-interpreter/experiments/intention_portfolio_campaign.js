const H=require('../src/intention_portfolio.js'),C=require('../src/conflict_ground.js'),D=require('../src/demand_refutation.js'),M=require('../src/ground_memory.js'),W=require('../src/watched_refutation.js'),saved=require('../evidence/projection-residuals.json');
function campaign(H,C,D,M,W,saved){
 const ok=(b,m)=>{if(!b)throw Error(m)},copy=x=>JSON.parse(JSON.stringify(x));
 const stat=r=>({status:r.status,reason:r.reason??null,method:r.method??null,metrics:r.metrics});
 const modes=["conflict","repair","hybrid","short","composed"];
 function compare(s,policies=modes){let out={};for(const policy of policies){const r=H.run(s,{policy});ok(r.metrics.work<=H.cap(s),"cap");if(r.status!=="UNKNOWN")ok(H.verify(s,r),"replay");out[policy]={...stat(r),...(r.status==="SAT"?{witness:r.witness}:{}),...(r.status==="UNSAT"?(r.method==="hall"?{hall:r.hall,signs:r.signs}:{learned:r.learned}):{})};}ok(new Set(Object.values(out).filter(r=>r.status!=="UNKNOWN").map(r=>r.status)).size<=1,"disagreement");return out;}
 const dense=saved.records.map((x,i)=>({i,n:x.source.n,cap:H.cap(x.source),policies:compare(x.source)}));ok(dense.every(x=>x.policies.short.status!=="UNKNOWN"&&x.policies.composed.status!=="UNKNOWN"),"development coverage");
 const holds=(s,w)=>s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0)));
 let seed=33034,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;};
 function random(n,m,planted=false){const w=Array.from({length:n},()=>rnd(2)),clauses=[];for(let j=0;j<m;j++){let V=new Set();while(V.size<3)V.add(1+rnd(n));const c=[...V].map(v=>rnd(2)?v:-v);if(planted&&!c.some(l=>w[Math.abs(l)-1]===Number(l>0)))c[0]*=-1;clauses.push(c);}return {source:{kind:"cnf",n,clauses},planted};}
 const diff={sources:96,observations:0,SAT:0,UNSAT:0,unknown:0,tamper:0};
 for(let i=0;i<96;i++){const n=3+rnd(5),{source:s}=random(n,n*(i%5));if(i%11===0)s.clauses.push([]);let oracle=false;for(let k=0;k<2**n;k++)if(holds(s,Array.from({length:n},(_,j)=>k>>j&1))){oracle=true;break;}
  for(const [policy,proofPolicy] of [["conflict","indexed"],["short","indexed"],["short","demand"],["composed","watched"]]){let r=H.run(s,{policy,proofPolicy});diff.observations++;if(r.status==="UNKNOWN"){diff.unknown++;continue;}ok(r.status===(oracle?"SAT":"UNSAT")&&H.verify(s,r),"oracle");diff[r.status]++;let bad=copy(r);if(r.status==="SAT")bad.witness=[];else if(bad.method==="hall")bad.hall.proof.groups=[];else bad.learned.pop();ok(!H.verify(s,bad),"tamper");diff.tamper++;}
 }
 // Frozen short policy; source order and SAT status are not given to it.
 const fresh=[];for(const n of [24,48,96])for(let j=0;j<6;j++){const {source:s,planted}=random(n,Math.floor(4.26*n),j>=3);const policies=compare(s,["conflict","short","composed"]);if(planted)ok(Object.values(policies).every(r=>r.status!=="UNSAT"),"planted");fresh.push({n,j,planted,source:s,policies});}
 // Exact equisatisfiable Tseitin chain for each long pigeon clause.
 function pigeon(k){let n=k*(k+1),clauses=[];const v=(p,h)=>p*k+h+1;for(let p=0;p<=k;p++){const L=Array.from({length:k},(_,h)=>v(p,h));if(k<=3)clauses.push(L);else{let a=++n;clauses.push([L[0],L[1],a]);for(let j=2;j<k-2;j++){let b=++n;clauses.push([-a,L[j],b]);a=b;}clauses.push([-a,L[k-2],L[k-1]]);}}
  for(let h=0;h<k;h++)for(let p=0;p<=k;p++)for(let q=p+1;q<=k;q++)clauses.push([-v(p,h),-v(q,h)]);return {kind:"cnf",n,clauses};}
 const hard=[];for(const k of [3,4,5,6,7,8,10]){const s=pigeon(k),policies=compare(s,["conflict","short","composed"]);ok(Object.values(policies).every(r=>r.status!=="SAT"),"pigeon");hard.push({k,n:s.n,m:s.clauses.length,cap:H.cap(s),policies});}
 const signed=[];
 let renameSeed=33337;const rr=n=>{renameSeed=(Math.imul(renameSeed,1664525)+1013904223)>>>0;return(renameSeed>>>8)%n;};
 function rename(s){const p=Array.from({length:s.n},(_,i)=>i+1),sign=p.map(()=>rr(2)?1:-1);for(let i=p.length-1;i>0;i--){let j=rr(i+1);[p[i],p[j]]=[p[j],p[i]];}const clauses=s.clauses.map(c=>c.map(l=>Math.sign(l)*sign[Math.abs(l)-1]*p[Math.abs(l)-1]));for(let i=clauses.length-1;i>0;i--){let j=rr(i+1);[clauses[i],clauses[j]]=[clauses[j],clauses[i]];}return {kind:"cnf",n:s.n,clauses};}
 for(const k of [3,6,10,16,24,32])for(const hidden of [false,true]){let s=pigeon(k);if(hidden)s=rename(s);const r=H.run(s,{policy:"composed"});ok(r.status==="UNSAT"&&r.method==="hall"&&H.verify(s,r),"signed hall");const bad=copy(r);bad.signs[0]*=-1;ok(!H.verify(s,bad),"sign tamper");diff.tamper++;signed.push({k,hidden,n:s.n,m:s.clauses.length,cap:H.cap(s),...stat(r)});}
 const demand=[];
 for(const i of [1,9]){const s=saved.records[i].source,r=C.propose(s,{work:3000000});ok(r.status==="proposal"&&r.decision==="UNSAT","proposal");let indexed={},a={};ok(M.verifyLedger(s,{source:r.source,revision:0,clauses:r.learned},20000000,indexed)&&D.check(s,r.learned,20000000,a),"proof compare");const w={};ok(W.check(s,r.learned,20000000,w),"watched proof");demand.push({i,indexed,demand:a,watched:w});}
 // An unused invalid row may be ignored; a needed invalid row must fail.
 const s={kind:"cnf",n:3,clauses:[[1],[-1]]},rows=[[2],[]],a={};ok(D.check(s,rows,10000,a)&&a.checked===1,"unused row");
 const s2={kind:"cnf",n:2,clauses:[[1]]};ok(!D.check(s2,[[-1],[]],10000,{}),"needed forgery");ok(!W.check(s2,[[-1],[]],10000,{}),"watched forgery");diff.tamper+=2;
 // Many redundant RUP rows are valid, but not needed for the conclusion.
 const S={kind:"cnf",n:128,clauses:[[1],[-1]]},R=Array.from({length:4096},(_,i)=>[2+(i%127)]).concat([[]]),ia={},da={};
 ok(M.verifyLedger(S,{source:JSON.stringify(S),revision:0,clauses:R},20000000,ia)&&D.check(S,R,20000000,da),"redundant proof");
 const phaseRefusal=C.propose({kind:"cnf",n:3,clauses:[[1]]},{work:0,initialPhase:[1,0,0]});ok(phaseRefusal.status==="UNKNOWN","phase cap");
 const tiny=H.run({kind:"cnf",n:3,clauses:[[1]]},{work:0});ok(tiny.status==="UNKNOWN","budget");
 return {dense,diff,fresh,hard,signed,demand,dependencyControl:{unusedInvalid:a,indexed:ia,demand:da}};
}
console.log(JSON.stringify(campaign(H,C,D,M,W,saved),null,2));
