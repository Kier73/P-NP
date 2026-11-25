// SG-034: adaptive clause potential and independent watched conflict realization.
function makePotential(H,C,W){
"use strict";
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=4096&&Array.isArray(s.clauses)&&s.clauses.length<=50000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=3&&c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n));
const bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses});
function repair(s,cap,seed=33033){
 if(!valid(s)||!Number.isSafeInteger(cap)||cap<0||cap>H.cap(s)||!Number.isInteger(seed)||seed<0||seed>4294967295)throw Error("options");
 let work=0,flips=0,updates=0,best=Infinity,bestPhase=null;const tick=(k=1)=>{if(work+k>cap)throw Error("cap");work+=k},rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 const A=[],O=Array.from({length:s.n},()=>[]),w=Array.from({length:s.n},()=>rnd(2)),weight=[],count=[],bad=[],idx=[];
 function add(i){idx[i]=bad.length;bad.push(i)}function del(i){let j=idx[i],z=bad.pop();if(j<bad.length){bad[j]=z;idx[z]=j}idx[i]=-1}
 const metrics=()=>({work,flips,updates,bestEnergy:Number.isFinite(best)?best:null});
 try{tick(s.n);for(const c0 of s.clauses){tick(c0.length+1);const c=[...new Set(c0)];if(c.some(l=>c.includes(-l)))continue;if(!c.length)return {status:"UNKNOWN",reason:"empty-clause",phase:null,metrics:metrics()};let i=A.length;A.push(c);weight.push(1);count.push(0);idx.push(-1);for(let l of c){let v=Math.abs(l)-1;O[v].push([i,l]);if(w[v]===Number(l>0))count[i]++}if(!count[i])add(i)}
 while(bad.length){if(bad.length<best){tick(s.n);best=bad.length;bestPhase=w.slice();}
 const c=A[bad[rnd(bad.length)]],choices=[];for(let l of c){let v=Math.abs(l)-1,d=0;for(let [i,t] of O[v]){tick();if(count[i]===0)d-=weight[i];else if(count[i]===1&&w[v]===Number(t>0))d+=weight[i]}choices.push([v,d])}
 const d=Math.min(...choices.map(a=>a[1]));
 // The old potential selects this transition; weights for the next
 // transition are updated only after the old deltas have been evaluated.
 if(d>=0){tick(bad.length);for(let i of bad)weight[i]++;updates++;if(updates%50===0){tick(A.length);for(let i=0;i<A.length;i++)weight[i]=Math.max(1,Math.floor(weight[i]*.8));}}
 const B=choices.filter(a=>a[1]===d),v=(rnd(10)===0?choices[rnd(choices.length)]:B[rnd(B.length)])[0];tick(O[v].length+1);for(let [i,l] of O[v]){let old=count[i];count[i]+=w[v]===Number(l>0)?-1:1;if(!old&&count[i])del(i);if(old&&!count[i])add(i)}w[v]^=1;flips++;
 }
 best=0;return {status:"SAT",witness:w.slice(),phase:w.slice(),metrics:metrics()};
 }catch(e){if(e.message!=="cap")throw e}
 return {status:"UNKNOWN",reason:"repair-cap",phase:bestPhase,metrics:metrics()};
}
function run(s,{work=H.cap(s),policy="composed",seed=33033}={}){
 if(!valid(s)||!Number.isSafeInteger(work)||work<0||work>H.cap(s)||!["weighted","watched","weighted-watched","composed"].includes(policy))throw Error("options");
 const reserve=Math.min(work,H.length(s)-1);let used=0,attempts=[],phase=null;
 function finish(status,body,method){const r={source:bind(s),status,...body,method,proofPolicy:"watched"},a={};const yes=H.verify(s,r,work-used,a);used+=a.work??0;return {status:yes?status:"UNKNOWN",...(yes?r:{reason:"verification-cap"}),metrics:{work:used,cap:work,attempts,verification:a.work??0,proofAudit:a}};}
 if(policy==="composed"){
 const allowance=Math.min(work,Math.max(Math.floor(work/32),32*H.length(s)));
 const r=H.run(s,{work:allowance,policy:"signed-hall",proofPolicy:"watched"});used+=r.metrics.work;
 attempts.push({method:"signed-hall",status:r.status,work:r.metrics.work,details:r.metrics.attempts});
 if(r.status!=="UNKNOWN")return {...r,metrics:{work:used,cap:work,attempts,verification:r.metrics.verification,proofAudit:r.metrics.proofAudit}};
 }
 if(policy!=="watched"){
 const allowance=policy==="weighted"?work-reserve:Math.min(Math.max(0,work-used-reserve),Math.floor(work/4));
 const r=repair(s,allowance,seed);used+=r.metrics.work;phase=r.phase;attempts.push({method:"weighted-potential",status:r.status,...r.metrics});
 if(r.status==="SAT")return finish("SAT",{witness:r.witness},"weighted-potential");
 if(policy==="weighted")return {status:"UNKNOWN",reason:r.reason,metrics:{work:used,cap:work,attempts}};
 }
 const room=Math.max(0,work-used-reserve),r=C.propose(s,{work:room,propagation:"watched",initialPhase:phase});used+=r.metrics.work;
 attempts.push({method:"watched-conflict",status:r.status,decision:r.decision??null,...r.metrics});
 if(r.status==="proposal")return finish(r.decision,r.decision==="SAT"?{witness:r.witness}:{learned:r.learned},"watched-conflict");
 return {status:"UNKNOWN",reason:r.reason,metrics:{work:used,cap:work,attempts}};
}
return {repair,run,verify:H.verify};
}
module.exports=makePotential(require('./intention_portfolio.js'),require('./conflict_ground.js'),require('./watched_refutation.js'));
