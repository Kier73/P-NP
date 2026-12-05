// SG-023: conflict-directed alternative SAT language with independent RUP replay.
function makeConflict(){
"use strict";
const ok=(b,m)=>{if(!b)throw Error(m)},bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses}),canon=c=>[...new Set(c)].sort((a,b)=>a-b);
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=4096&&Array.isArray(s.clauses)&&s.clauses.length<=50000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=12&&c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n));
function meter(limit){ok(Number.isSafeInteger(limit)&&limit>=0&&limit<=20000000,"budget");return{work:0,tick(n=1){if(this.work+n>limit)throw Error("work");this.work+=n}}}
function verify(s,r,limit=10000000,audit=null){let M;try{M=meter(limit);if(!valid(s)||r?.source!==bind(s)||r.status!=="exact")return false;if(r.decision==="SAT"){let a=r.witness;if(!Array.isArray(a)||a.length!==s.n||!a.every(x=>x===0||x===1))return false;for(let c of s.clauses){M.tick(c.length+1);if(!c.some(l=>a[Math.abs(l)-1]===Number(l>0)))return false}return true}
if(r.decision!=="UNSAT"||!Array.isArray(r.learned)||!r.learned.length||r.learned.length>100000||r.learned.at(-1).length!==0)return false;let C=s.clauses.map(c=>canon(c));for(let q of r.learned){if(!Array.isArray(q)||q.length>s.n||!q.every(l=>Number.isInteger(l)&&l&&Math.abs(l)<=s.n)||JSON.stringify(q)!==JSON.stringify(canon(q))||q.some(l=>q.includes(-l)))return false;
let a=Array(s.n+1).fill(-1);for(let l of q)a[Math.abs(l)]=Number(l<0);let conflict=false,changed=true;while(changed&&!conflict){changed=false;for(let c of C){M.tick(c.length+1);let u=0,last=0,sat=false;for(let l of c){let v=a[Math.abs(l)];if(v===Number(l>0)){sat=true;break}if(v===-1){u++;last=l}}if(sat)continue;if(!u){conflict=true;break}if(u===1){a[Math.abs(last)]=Number(last>0);changed=true}}}if(!conflict)return false;C.push(q)}return true
}catch{return false}finally{if(audit&&M)audit.work=M.work}}
function solve(s,{work=5000000,verification=10000000,clauseCap=100000,retainLearned=false,initialPhase=null,propagation="indexed",diagnostics=false,branching="activity"}={},proposalOnly=false){ok(["indexed","watched"].includes(propagation)&&["activity","occurrence"].includes(branching)&&valid(s)&&Number.isInteger(clauseCap)&&clauseCap>=1&&clauseCap<=100000,"source");let M=meter(work),source=bind(s),C=[],learned=[],occ=Array.from({length:2*s.n+1},()=>[]),a=Array(s.n+1).fill(-1),lev=Array(s.n+1).fill(0),why=Array(s.n+1).fill(-1),phase=Array(s.n+1).fill(1),score=Array(s.n+1).fill(0),occurrence=Array(s.n+1).fill(0),clauseUse=[],trail=[],starts=[],watch=Array.from({length:2*s.n+1},()=>[]),positions=[],head=0,decisions=0,conflicts=0,propagations=0,jumps=0,inc=1;
function diagnosticSummary(){const bins={};let unused=0,propagationUses=0,analysisUses=0;for(let i=0;i<clauseUse.length;i++){const q=clauseUse[i];if(!q.learned)continue;const k=String(q.size);bins[k]=(bins[k]||0)+1;if(!q.propagations&&!q.analysis&&!q.conflicts)unused++;propagationUses+=q.propagations;analysisUses+=q.analysis;}const top=[];for(let v=1;v<=s.n;v++)if(occurrence[v])top.push({variable:v,occurrence:occurrence[v],activity:score[v]});top.sort((x,y)=>y.activity-x.activity||x.variable-y.variable);return {branching,learnedClauseSizeHistogram:bins,learnedNeverReused:unused,learnedPropagationUses:propagationUses,learnedReasonUses:analysisUses,learnedConflictTriggers:clauseUse.filter(q=>q.learned).reduce((n,q)=>n+q.conflicts,0),learnedAssertingUses:clauseUse.filter(q=>q.learned).reduce((n,q)=>n+q.assertingUses,0),topVariables:top.slice(0,10),activityIncrement:inc,activityHasDecay:false};}
function metrics(){return {work:M.work,decisions,conflicts,propagations,jumps,learned:learned.length,...(diagnostics?{diagnostics:diagnosticSummary()}: {})}}
function add(c,learn=false,asserting=null){let id=C.length;C.push(c);clauseUse.push({learned:learn,size:c.length,propagations:0,analysis:0,conflicts:0,assertingUses:0});for(let l of c){M.tick();occ[l+s.n].push(id);if(!learn){score[Math.abs(l)]++;occurrence[Math.abs(l)]++}}if(propagation==="watched"){let p=null;if(c.length>=2){let i=0,j=1;if(asserting!==null){i=c.indexOf(asserting);j=i===0?1:0;for(let k=0;k<c.length;k++){M.tick();if(k!==i&&lev[Math.abs(c[k])]>lev[Math.abs(c[j])])j=k;}}p=[i,j];M.tick(2);watch[c[i]+s.n].push(id);watch[c[j]+s.n].push(id)}positions.push(p)}if(learn){if(learned.length>=clauseCap)throw Error("clause-cap");learned.push(c)}return id}
function put(l,id){let v=Math.abs(l),x=Number(l>0);if(a[v]!==-1)return a[v]===x;M.tick();a[v]=x;phase[v]=x;lev[v]=starts.length;why[v]=id;trail.push(l);if(id>=0){propagations++;if(clauseUse[id].learned&&clauseUse[id].assertingUses===0)clauseUse[id].assertingUses++;else clauseUse[id].propagations++}return true}
function propagateIndexed(){while(head<trail.length){let l=trail[head++];for(let id of occ[-l+s.n]){let c=C[id],n=0,u=0,yes=false;M.tick(c.length+1);for(let t of c){let x=a[Math.abs(t)];if(x===Number(t>0)){yes=true;break}if(x===-1){u=t;n++}}if(yes)continue;if(!n)return id;if(n===1&&!put(u,id))return id}}return -1}
function propagateWatched(){
 const value=l=>a[Math.abs(l)]===-1?-1:Number(a[Math.abs(l)]===Number(l>0));
 while(head<trail.length){const l=-trail[head++],L=watch[l+s.n];let k=0;while(k<L.length){
  M.tick();const id=L[k],c=C[id],p=positions[id],b=c[p[0]]===l?0:1;
  ok(c[p[b]]===l,"watch index");
  const other=c[p[1-b]],z=value(other);if(z===1){k++;continue;}
  let r=-1;for(let j=0;j<c.length;j++){M.tick();if(j!==p[0]&&j!==p[1]&&value(c[j])!==0){r=j;break;}}
  if(r>=0){M.tick();p[b]=r;L[k]=L[L.length-1];L.pop();watch[c[r]+s.n].push(id);continue;}
  if(z===0||!put(other,id))return id;k++;
 }}
 return -1;
}
function propagate(){return propagation==="watched"?propagateWatched():propagateIndexed()}
function back(level){if(starts.length<=level)return;let cut=starts[level];while(trail.length>cut){M.tick();let v=Math.abs(trail.pop());a[v]=-1;lev[v]=0;why[v]=-1}starts.length=level;head=Math.min(head,cut);jumps++}
function finish(decision){let r={source,status:"exact",decision,...(decision==="SAT"?{witness:a.slice(1),...(retainLearned?{consequences:learned}: {})}:{learned}),metrics:metrics()},audit={work:0};if(proposalOnly)return {...r,status:"proposal"};if(!verify(s,r,verification,audit))return {source,status:"UNKNOWN",reason:"verification-refused",metrics:metrics(),verificationWork:audit.work};r.verificationWork=audit.work;return r}
try{if(initialPhase!==null){ok(Array.isArray(initialPhase)&&initialPhase.length===s.n&&initialPhase.every(b=>b===0||b===1),"initial phase");for(let v=1;v<=s.n;v++){M.tick();phase[v]=initialPhase[v-1]}}
let units=[];for(let c0 of s.clauses){M.tick(c0.length+1);let c=canon(c0);if(c.some(l=>c.includes(-l)))continue;let id=add(c);if(!c.length){learned.push([]);return finish("UNSAT")}if(c.length===1)units.push([c[0],id])}for(let [l,id] of units)if(!put(l,id)){learned.push([]);return finish("UNSAT")}
while(true){let id=propagate();if(id>=0){conflicts++;clauseUse[id].conflicts++;if(!starts.length){learned.push([]);return finish("UNSAT")}
let L=new Set(C[id]),current=starts.length,at=trail.length-1;function count(){let n=0;for(let l of L){M.tick();if(lev[Math.abs(l)]===current)n++}return n}
while(count()>1){while(at>=0&&!L.has(-trail[at])){M.tick();at--}ok(at>=0,"analysis");let t=trail[at--],v=Math.abs(t),r=why[v];ok(r>=0,"reason");clauseUse[r].analysis++;L.delete(-t);for(let l of C[r]){M.tick();if(l!==t)L.add(l)}}
let c=canon([...L]),u=c.find(l=>lev[Math.abs(l)]===current);ok(u!==undefined&&!c.some(l=>L.has(-l)),"asserting clause");let level=0;for(let l of c){M.tick();let v=Math.abs(l);score[v]+=inc;if(l!==u)level=Math.max(level,lev[v])}inc*=1.05;if(inc>1e100){for(let v=1;v<=s.n;v++){M.tick();score[v]*=1e-100}inc*=1e-100}let j=add(c,true,u);back(level);ok(put(u,j),"assertion");continue}
let v=0;for(let j=1;j<=s.n;j++){M.tick();if(a[j]===-1&&(!v||(branching==="occurrence"?occurrence[j]:score[j])>(branching==="occurrence"?occurrence[v]:score[v])))v=j}if(!v)return finish("SAT");starts.push(trail.length);decisions++;put(phase[v]?v:-v,-1)}
}catch(e){if(["work","clause-cap"].includes(e.message))return {source,status:"UNKNOWN",reason:e.message,metrics:metrics(),...(retainLearned?{consequences:learned}: {})};throw e}}
return {solve:(s,o)=>solve(s,o),propose:(s,o)=>solve(s,o,true),verify}
}
module.exports=makeConflict();
