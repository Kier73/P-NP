"use strict";
function solve(source,{cap=3000000,seed=2602,depth=3,noise=15,strict=true,audit=false}={}){
 if(!Number.isSafeInteger(source.n)||source.n<0||!Array.isArray(source.clauses)||source.clauses.some(c=>!Array.isArray(c)||c.length>3||c.some(l=>!Number.isSafeInteger(l)||!l||Math.abs(l)>source.n)))throw Error("source");
 if(!Number.isSafeInteger(cap)||cap<0||!Number.isInteger(depth)||depth<1||depth>3||!Number.isInteger(seed)||seed<0||seed>4294967295||!Number.isInteger(noise)||noise<0||noise>100||typeof strict!=="boolean"||typeof audit!=="boolean")throw Error("options");
 const n=source.n,C=[],O=[],w=[],count=[],bad=[],idx=[],weight=[];
 let work=0,flips=0,sections=0,updates=0,best=null,steps=0,trialFlips=0,guardChecks=0,rollbacks=0,strictSections=0,log=[],initial=null;
 const tick=(k=1)=>{if(work+k>cap)throw Error("cap");work+=k;};
 const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;};
 const truth=l=>w[Math.abs(l)-1]===Number(l>0);
 const add=i=>{idx[i]=bad.length;bad.push(i);},del=i=>{let j=idx[i],z=bad.pop();if(j<bad.length){bad[j]=z;idx[z]=j;}idx[i]=-1;};
 function init(){for(const raw of source.clauses){tick(raw.length+1);const c=[...new Set(raw)];if(c.some(l=>c.includes(-l)))continue;if(!c.length)return false;C.push(c);}for(let v=0;v<n;v++){tick();w.push(rnd(2));O.push([]);}for(let i=0;i<C.length;i++){tick(2*C[i].length+1);count.push(C[i].filter(truth).length);idx.push(-1);weight.push(1);if(!count[i])add(i);for(const l of C[i])O[Math.abs(l)-1].push([i,l]);}return true;}
 function flip(v){tick();for(const [i,l] of O[v]){tick();const t=truth(l);if(t&&count[i]===1)add(i);if(!t&&count[i]===0)del(i);count[i]+=t?-1:1;}w[v]^=1;}
 function delta(v){let d=0;for(const [i,l] of O[v]){tick();const t=truth(l);if(t&&count[i]===1)d+=weight[i];if(!t&&count[i]===0)d-=weight[i];}return d;}
 function guard(before,target){guardChecks++;if(count[target]===0||bad.length>=before.size)return false;for(const i of bad){tick();if(!before.has(i))return false;}return true;}
 function chain(v,level,seen,before,target,trace){
  flip(v);trialFlips++;seen.add(v);trace.push(v);
  if(bad.length<before.size&&(!strict||guard(before,target)))return true;
  if(level>1){
   let blockers=[];for(const [i] of O[v]){tick();if(count[i]===0&&(!strict||!before.has(i)))blockers.push(i);}
   if(blockers.length){const c=C[blockers[rnd(blockers.length)]],options=[];for(const l of c){let u=Math.abs(l)-1;if(!seen.has(u))options.push([u,delta(u)]);}options.sort((a,b)=>a[1]-b[1]||a[0]-b[0]);for(const [u] of options){if(chain(u,level-1,seen,before,target,trace))return true;}}
  }
  flip(v);rollbacks++;seen.delete(v);trace.pop();return false;
 }
 const out=status=>({status,witness:status==="SAT"?w:null,work,flips,sections,strictSections,updates,best,steps,trialFlips,guardChecks,rollbacks,...(audit?{initial,log}:{})});
 try{
 if(!init())return out("UNKNOWN");best=bad.length;if(audit){tick(n);initial=w.slice();}
 while(bad.length){
  tick();steps++;let i=bad[rnd(bad.length)],opts=C[i].map(l=>{const v=Math.abs(l)-1;return [v,delta(v)];});opts.sort((a,b)=>a[1]-b[1]||a[0]-b[0]);
  let success=false;
  if(depth>1&&opts[0][1]>=0&&steps%4===0){tick(bad.length);const before=new Set(bad),trace=[];for(const [v] of opts){if(chain(v,depth,new Set(),before,i,trace)){sections++;const preserved=guard(before,i);if(preserved)strictSections++;if(audit){tick(trace.length+1);log.push({kind:'section',target:i,vars:trace.slice(),before:before.size,after:bad.length,preserved});}flips+=trace.length;success=true;break;}}}
  if(!success){if(opts[0][1]>=0){updates++;for(const j of bad){tick();weight[j]++;}if(updates%64===0){for(let j=0;j<weight.length;j++){tick();weight[j]=Math.max(1,Math.floor(weight[j]*.8));}}}
   let v=rnd(100)<noise?opts[rnd(opts.length)][0]:opts[0][0];flip(v);if(audit){tick(2);log.push({kind:'flip',vars:[v]});}flips++;}
  best=Math.min(best,bad.length);
 }
 for(const c of source.clauses){tick(c.length+1);if(!c.some(truth))throw Error("witness");}
 return out("SAT");
 }catch(e){if(e.message!=="cap")throw e;return out("UNKNOWN");}
}
function verify(source,r){
 if(r.status!=="SAT"||!Array.isArray(r.witness)||r.witness.length!==source.n||!r.witness.every(b=>b===0||b===1))return false;
 return source.clauses.every(c=>c.some(l=>r.witness[Math.abs(l)-1]===Number(l>0)));
}
function verifyAudit(source,r){
 if(!verify(source,r)||!Array.isArray(r.initial)||r.initial.length!==source.n||!r.initial.every(b=>b===0||b===1)||!Array.isArray(r.log))return {ok:false};
 const C=source.clauses.map(c=>[...new Set(c)]).filter(c=>!c.some(l=>c.includes(-l))),w=r.initial.slice();
 const unsat=()=>new Set(C.flatMap((c,i)=>c.some(l=>w[Math.abs(l)-1]===Number(l>0))?[]:[i]));
 let sections=0,preserved=0,flips=0,broken=0,repaired=0,changed=0;
 for(const t of r.log){
  if(!Array.isArray(t.vars)||!t.vars.length||t.vars.length>3||new Set(t.vars).size!==t.vars.length||!t.vars.every(v=>Number.isInteger(v)&&v>=0&&v<source.n))return {ok:false};
  if(t.kind==="flip"){if(t.vars.length!==1)return {ok:false};w[t.vars[0]]^=1;flips++;continue;}
  if(t.kind!=="section")return {ok:false};
  const a=unsat();for(const v of t.vars)w[v]^=1;const b=unsat();
  const d=[...a].filter(i=>!b.has(i)),p=[...b].filter(i=>!a.has(i));
  const yes=a.has(t.target)&&!b.has(t.target)&&p.length===0&&d.length>0;
  if(b.size>=a.size||a.size!==t.before||b.size!==t.after||yes!==t.preserved)return {ok:false};
  // Independently verify that the change in violated clauses is restricted to the union of incident scopes.
  const B=new Set(t.vars);for(const i of [...d,...p]){if(!C[i].some(l=>B.has(Math.abs(l)-1)))return {ok:false};changed++;}
  sections++;preserved+=Number(yes);flips+=t.vars.length;broken+=p.length;repaired+=d.length;
 }
 return {ok:w.every((b,i)=>b===r.witness[i])&&sections===r.sections&&preserved===r.strictSections&&flips===r.flips,sections,preserved,flips,broken,repaired,changed};
}
module.exports={solve,verify,verifyAudit};
