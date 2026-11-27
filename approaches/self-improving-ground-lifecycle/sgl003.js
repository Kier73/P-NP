"use strict";
function campaign(C,W,apiOnly){
"use strict";
const ok=(p,m)=>{if(!p)throw Error(m)},canon=c=>[...new Set(c)].sort((a,b)=>a-b),key=c=>canon(c).join(","),same=(a,b)=>key(a)===key(b),taut=c=>c.some(x=>c.includes(-x)),copy=x=>JSON.parse(JSON.stringify(x));
function meter(cap=20000000){return {work:0,tick(n=1){if(this.work+n>cap)throw Error("budget");this.work+=n;}}}
const weight=s=>s.n+s.clauses.reduce((w,c)=>w+c.length+1,0),qsource=(s,a,b)=>({...s,clauses:[...s.clauses,[a],[-b]]});
function native(s,a,b){const q=qsource(s,a,b),r=C.solve(q,{propagation:"watched"}),audit={};ok(r.status==="exact","native exact");ok(r.decision==="UNSAT"?W.check(q,r.learned,20000000,audit):C.verify(q,r,10000000,audit),"native audit");return {r,work:weight(q)+r.metrics.work+r.verificationWork+audit.work};}
function form(s,a,b,proof){
 const M=meter(),target=canon([-a,b]),q=qsource(s,a,b),audit={};
 ok(proof.status==="exact"&&proof.decision==="UNSAT"&&proof.source===JSON.stringify(q)&&W.check(q,proof.learned,20000000,audit),"input proof");
 M.tick(weight(q)+audit.work);
 const nodes=s.clauses.map((c,i)=>({op:"source",i,c:canon(c)})),active=nodes.map((_,i)=>i);
 function add(row){M.tick(row.c.length+1);nodes.push(row);return nodes.length-1;}
 function derive(t){
  const A=new Map(),trail=[],reason=new Map();for(const l of t){A.set(Math.abs(l),-l);M.tick();}
  let changed=true,conflict=-1;
  while(changed&&conflict<0){changed=false;for(const i of active){const c=nodes[i].c;M.tick(c.length+1);if(c.some(l=>A.get(Math.abs(l))===l))continue;const u=c.filter(l=>!A.has(Math.abs(l)));if(!u.length){conflict=i;break;}if(u.length===1){const l=u[0];A.set(Math.abs(l),l);trail.push(l);reason.set(l,i);changed=true;}}}
  ok(conflict>=0,"lifted RUP failed");let i=conflict;
  for(let j=trail.length-1;j>=0;j--){const l=trail[j],r=reason.get(l),c=nodes[i].c;M.tick(c.length+1);if(!c.includes(-l))continue;
   const d=nodes[r].c,res=canon([...c.filter(x=>x!==-l),...d.filter(x=>x!==l)]);ok(!taut(res),"taut resolvent");i=add({op:"resolve",left:i,right:r,pivot:l,c:res});}
  ok(nodes[i].c.every(l=>t.includes(l)),"assumption discharge");
  if(!same(nodes[i].c,t))i=add({op:"weaken",parent:i,c:t});return i;
 }
 let last=-1;
 for(const row of proof.learned){const t=canon([...row,...target]);M.tick(t.length+1);if(taut(t))continue;last=derive(t);active.push(last);}
 ok(last>=0&&same(nodes[last].c,target),"terminal");
 const seen=new Set(),todo=[last];while(todo.length){const i=todo.pop();if(seen.has(i))continue;seen.add(i);M.tick();const n=nodes[i];if(n.op==="resolve")todo.push(n.left,n.right);if(n.op==="weaken")todo.push(n.parent);}
 const ren=new Map(),out=[];for(const i of [...seen].sort((a,b)=>a-b)){const n=copy(nodes[i]);if(n.op==="resolve"){n.left=ren.get(n.left);n.right=ren.get(n.right);}if(n.op==="weaken")n.parent=ren.get(n.parent);ren.set(i,out.length);out.push(n);M.tick(n.c.length+1);}
 return {program:out,work:M.work};
}
function sourceIndex(s){
 const M=meter(),all=new Map(),pairs=new Map();M.tick(weight(s));
 for(let i=0;i<s.clauses.length;i++){const c=canon(s.clauses[i]);all.set(key(c),i);for(let j=0;j<c.length;j++)for(let k=j+1;k<c.length;k++){M.tick();const id=key([c[j],c[k]]);if(!pairs.has(id))pairs.set(id,[]);pairs.get(id).push(i);}}
 return {all,pairs,work:M.work};
}
// Independent receiver checks the original rows and each resolution/weakening identity.
function verify(s,a,b,p){
 const M=meter();try{
  if(!Array.isArray(p)||!p.length||p.length>4096)return {valid:false,work:M.work};
  for(let i=0;i<p.length;i++){const n=p[i];if(!Array.isArray(n.c)||n.c.length>s.n||n.c.some(l=>!Number.isInteger(l)||!l||Math.abs(l)>s.n)||JSON.stringify(canon(n.c))!==JSON.stringify(n.c)||taut(n.c))return {valid:false,work:M.work};M.tick(n.c.length+1);
   const prev=j=>Number.isInteger(j)&&j>=0&&j<i;
   if(n.op==="source"){if(!Number.isInteger(n.i)||n.i<0||n.i>=s.clauses.length||!same(s.clauses[n.i],n.c))return {valid:false,work:M.work};M.tick(s.clauses[n.i].length+1);}
   else if(n.op==="resolve"){if(!prev(n.left)||!prev(n.right)||!Number.isInteger(n.pivot))return {valid:false,work:M.work};const l=p[n.left].c,r=p[n.right].c;if(!l.includes(-n.pivot)||!r.includes(n.pivot))return {valid:false,work:M.work};const v=new Set(l);v.delete(-n.pivot);for(const x of r)if(x!==n.pivot)v.add(x);M.tick(l.length+r.length);if(v.size!==n.c.length||n.c.some(x=>!v.has(x)))return {valid:false,work:M.work};}
   else if(n.op==="weaken"){if(!prev(n.parent)||p[n.parent].c.some(x=>!n.c.includes(x)))return {valid:false,work:M.work};M.tick(p[n.parent].c.length);}
   else return {valid:false,work:M.work};
  }
  return {valid:same(p.at(-1).c,[-a,b]),work:M.work};
 }catch{return {valid:false,work:M.work};}
}
function abstract(a,b,p){
 const M=meter(),slots=new Map([[Math.abs(a),Math.sign(a)],[Math.abs(b),2*Math.sign(b)]]);let k=2;
 for(const n of p)for(const l of n.c){M.tick();if(!slots.has(Math.abs(l)))slots.set(Math.abs(l),++k);}
 ok(k<=8,"template width");const lit=l=>Math.sign(l)*slots.get(Math.abs(l));
 const program=p.map(n=>{const q={...n,c:canon(n.c.map(lit))};if(n.op==="source")delete q.i;if(n.op==="resolve")q.pivot=lit(n.pivot);return q;});
 const roots=program.filter(n=>n.op==="source").map(n=>n.c);
 // Only the measured local anchored language is admitted by this matcher.
 ok(roots.every(c=>c.includes(-1)&&c.includes(2)),"unanchored proof: refuse");
 return {template:{program,roots,width:k},work:M.work};
}
function match(s,index,a,b,T){
 const M=meter(200000),map=new Map([[1,a],[2,b]]),used=new Set([Math.abs(a),Math.abs(b)]),rows=index.pairs.get(key([-a,b]))||[];
 const translate=l=>Math.sign(l)*map.get(Math.abs(l));
 function rootAt(i){
  M.tick();if(i===T.roots.length)return true;const c=T.roots[i];
  if(c.every(l=>map.has(Math.abs(l)))){M.tick(c.length);return index.all.has(key(c.map(translate)))&&rootAt(i+1);}
  for(const id of rows){const d=canon(s.clauses[id]);M.tick(d.length+1);if(c.length!==d.length||c.some(l=>map.has(Math.abs(l))&&!d.includes(translate(l))))continue;
   const free=c.filter(l=>!map.has(Math.abs(l))),available=d.filter(l=>!used.has(Math.abs(l)));
   if(free.length!==available.length)continue;
   function assign(j){M.tick();if(j===free.length)return rootAt(i+1);const l=free[j];for(const x of available){M.tick();if(used.has(Math.abs(x)))continue;map.set(Math.abs(l),Math.sign(l)*x);used.add(Math.abs(x));if(assign(j+1))return true;used.delete(Math.abs(x));map.delete(Math.abs(l));}return false;}
   if(assign(0))return true;
  }
  return false;
 }
 try{if(!rootAt(0))return {program:null,work:M.work};const program=T.program.map(n=>{M.tick(n.c.length+1);const q={...n,c:canon(n.c.map(translate))};if(n.op==="source")q.i=index.all.get(key(q.c));if(n.op==="resolve")q.pivot=translate(n.pivot);return q;});return {program,work:M.work};}catch(e){if(e.message==="budget")return {program:null,work:M.work};throw e;}
}
function fixture(seed,groups,kind,broken=false){
 let x=seed>>>0;const rng=()=>x=(Math.imul(x,1664525)+1013904223)>>>0;
 const width=kind===2?4:5,n=groups*(width+4),perm=Array.from({length:n},(_,i)=>i+1);
 for(let i=n-1;i;i--){const j=rng()%(i+1);[perm[i],perm[j]]=[perm[j],perm[i]];}
 const clauses=[],queries=[];
 for(let i=0;i<groups;i++){
  const z=perm.slice(i*(width+4),(i+1)*(width+4)).map(v=>rng()&1?v:-v),[a,b,g,h,j,k,l]=z;
  // Two source languages, not supplied to the learner. First exhaustive gate;
  // second implication chain inside a guarded contradiction of mixed widths.
  let core=kind===2?[[g,h],[-g,h],[g,-h],[-g,-h]]:[[g,h],[-g,h],[-h,j],[-j]];
  if(broken&&i%4===0)core=core.slice(0,-1);
  for(const r of core)clauses.push([-a,b,...r]);
  // Decoys sharing both anchors, and unrelated source rows.
  clauses.push([-a,b,k],[-a,b,k,l],[k,l]);
  queries.push({a,b,expected:broken&&i%4===0?"SAT":"UNSAT"});
 }
 for(let i=clauses.length-1;i;i--){const j=rng()%(i+1);[clauses[i],clauses[j]]=[clauses[j],clauses[i]];}
 return {s:{kind:"cnf",n,clauses},queries};
}
if(apiOnly)return {fixture,sourceIndex,match,verify,native};
const templates=[],training=[];
for(const kind of [2,3]){const {s,queries}=fixture(137+kind,1,kind),{a,b}=queries[0],d=native(s,a,b);ok(d.r.decision==="UNSAT","training decision");const f=form(s,a,b,d.r),v=verify(s,a,b,f.program);ok(v.valid,"formed program");const t=abstract(a,b,f.program);templates.push(t.template);training.push({kind,source:s,a,b,proofRows:d.r.learned.length,program:f.program,template:t.template,native:d.work,formation:f.work,admission:v.work,abstraction:t.work,total:d.work+f.work+v.work+t.work});}
const rows=[];
for(const [seed,groups,kind] of [[3929,16,2],[971,32,3],[857,48,2],[379,64,3]]){
 const {s,queries}=fixture(seed,groups,kind,true),idx=sourceIndex(s);let cold=0,warm=idx.work,local=idx.work,compact=idx.work,transferred=0,fallback=0,rejected=0,sat=0,unsat=0,matchWork=0,replayWork=0;
 for(const {a,b,expected} of queries){
  const d=native(s,a,b);cold+=d.work;ok(d.r.decision===expected,"held original result");
  if(expected==="SAT")sat++;else unsat++;
  // Local baseline: solve the full anchored slice, verify original membership.
  const ids=idx.pairs.get(key([-a,b]))||[],slice={kind:"cnf",n:s.n,clauses:ids.map(i=>s.clauses[i])};
  const loc=native(slice,a,b);local+=loc.work+ids.reduce((n,i)=>n+s.clauses[i].length+1,0);
  if(loc.r.decision==="SAT"){const f=native(s,a,b);local+=f.work;ok(f.r.decision===expected,"local SAT fallback");}else ok(expected==="UNSAT","local proof");
  // Compact local source: remap exactly the slice variables and anchors;
  // independently check the renaming and reverse map against original rows.
  const vars=[...new Set([Math.abs(a),Math.abs(b),...slice.clauses.flat().map(Math.abs)])].sort((x,y)=>x-y),ren=new Map(vars.map((v,i)=>[v,i+1]));
  const remap=l=>Math.sign(l)*ren.get(Math.abs(l)),unmap=l=>Math.sign(l)*vars[Math.abs(l)-1];
  const small={kind:"cnf",n:vars.length,clauses:slice.clauses.map(c=>c.map(remap))};
  compact+=vars.length+2+2*small.clauses.reduce((n,c)=>n+c.length+1,0);
  ok(unmap(remap(a))===a&&unmap(remap(b))===b&&small.clauses.every((c,i)=>same(c.map(unmap),s.clauses[ids[i]])),"compact source identity");
  const dsmall=native(small,remap(a),remap(b));compact+=dsmall.work;
  if(dsmall.r.decision==="SAT"){const f=native(s,a,b);compact+=f.work;ok(f.r.decision===expected,"compact SAT fallback");}else ok(expected==="UNSAT","compact proof");
  let p=null;
  for(const T of templates){const m=match(s,idx,a,b,T);warm+=m.work;matchWork+=m.work;if(m.program){p=m.program;break;}}
  if(p){const v=verify(s,a,b,p);ok(v.valid&&expected==="UNSAT","transferred proof");warm+=v.work;replayWork+=v.work;transferred++;
   const bad=copy(p),r=bad.find(n=>n.op==="resolve");r.pivot=-r.pivot;ok(!verify(s,a,b,bad).valid,"forged pivot");ok(!verify(s,b,a,p).valid,"changed intention");const altered=copy(s);altered.clauses[p.find(n=>n.op==="source").i]=[a];ok(!verify(altered,a,b,p).valid,"changed source row");rejected+=3;
  }else{const f=native(s,a,b);ok(f.r.decision===expected,"fallback");warm+=f.work;fallback++;}
 }
 rows.push({seed,kind,groups,variables:s.n,clauses:s.clauses.length,cold,warm,local,compact,index:idx.work,matchWork,replayWork,transferred,fallback,rejected,sat,unsat});
}
const totals={};for(const k of ["groups","cold","warm","local","compact","index","matchWork","replayWork","transferred","fallback","rejected","sat","unsat"])totals[k]=rows.reduce((a,r)=>a+r[k],0);totals.training=training.reduce((a,r)=>a+r.total,0);totals.withTraining=totals.warm+totals.training;
return {version:"SGL-003",training,rows,totals};
}
module.exports=campaign;
if(require.main===module)console.log(JSON.stringify(campaign(require("../adaptive-interpreter/src/conflict_ground.js"),require("../adaptive-interpreter/src/watched_refutation.js")),null,2));
