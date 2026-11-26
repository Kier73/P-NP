"use strict";
// SGL-001: exact proof formation and composition from prior intentions.
function campaign(C,W){
"use strict";
const assert=(b,m)=>{if(!b)throw Error(m)},clone=x=>JSON.parse(JSON.stringify(x)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const key=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses}),weight=s=>s.n+s.clauses.reduce((a,c)=>a+c.length+1,0);
const validLit=(s,v)=>Number.isInteger(v)&&v!==0&&Math.abs(v)<=s.n;
const query=(s,a,b)=>({kind:"cnf",n:s.n,clauses:[...s.clauses,[a],[-b]]});
function root(s,a,b){
 assert(validLit(s,a)&&validLit(s,b)&&a!==b,"intention");
 const q=query(s,a,b),r=C.solve(q,{propagation:"watched"}),audit={};
 assert(r.status==="exact","native exact");
 let extra=0;
 if(r.decision==="UNSAT"){assert(W.check(q,r.learned,20000000,audit),"native watched replay");extra=audit.work;}
 else {assert(C.verify(q,r,10000000,audit),"native witness replay");extra=audit.work;}
 return {a,b,proof:r,work:weight(q)+r.metrics.work+r.verificationWork+extra};
}
function open(s,packet){
 if(!packet||packet.source!==key(s)||!Array.isArray(packet.roots)||packet.roots.length>128)return null;
 const roots=[],edges=new Map(),idx=new Set();let work=weight(s);
 for(const rec of packet.roots){
  const {a,b,proof}=rec;
  if(!validLit(s,a)||!validLit(s,b)||a===b||proof?.status!=="exact"||proof.decision!=="UNSAT"||proof.source!==key(query(s,a,b)))return null;
  const q=query(s,a,b),audit={};if(!W.check(q,proof.learned,20000000,audit))return null;
  work+=weight(q)+audit.work;const i=roots.length;roots.push({a,b});
  for(const [u,v] of [[a,b],[-b,-a]]){if(!edges.has(u))edges.set(u,[]);edges.get(u).push({u,v,i});idx.add(u+":"+v+":"+i);work+=3;}
 }
 return {roots,edges,idx,work};
}
function search(h,a,b){
 let work=1;const queue=[a],seen=new Set([a]),prev=new Map();let found=false;
 for(let j=0;j<queue.length&&!found;j++){work++;for(const e of h.edges.get(queue[j])||[]){work++;if(seen.has(e.v))continue;seen.add(e.v);prev.set(e.v,e);queue.push(e.v);if(e.v===b){found=true;break;}}}
 if(!found)return {path:null,work};const path=[];for(let v=b;v!==a;){const e=prev.get(v);path.unshift(e);v=e.u;work++;}return {path,work};
}
function verifyPath(h,a,b,path){
 let work=1,u=a;
 if(!Array.isArray(path)||!path.length||path.length>256)return {ok:false,work};
 for(const e of path){work+=4;if(!e||e.u!==u||!Number.isInteger(e.i)||!h.idx.has(e.u+":"+e.v+":"+e.i))return {ok:false,work};u=e.v;}
 return {ok:u===b,work};
}
// Direct comparator: resolve complementary ternary clauses sharing two signed literals.
function compile(s){
 const map=new Map(),edges=new Map(),idx=new Set(),roots=[];let work=weight(s);
 for(let i=0;i<s.clauses.length;i++){
  const c=s.clauses[i];if(c.length!==3||new Set(c.map(Math.abs)).size!==3)continue;
  for(let k=0;k<3;k++){work+=4;const p=c.filter((_,j)=>j!==k).sort((a,b)=>a-b),id=p.join(",")+":"+Math.abs(c[k]),prev=map.get(id);
   if(prev&&prev.g===-c[k]){
    const d=s.clauses[prev.i];work+=6;
    assert(d.includes(-c[k])&&p.every(l=>d.includes(l)&&c.includes(l)),"resolution admission");
    const j=roots.length;roots.push({a:-p[0],b:p[1]});
    for(const [u,v] of [[-p[0],p[1]],[-p[1],p[0]]]){if(!edges.has(u))edges.set(u,[]);edges.get(u).push({u,v,i:j});idx.add(u+":"+v+":"+j);work+=3;}
   }else if(!prev)map.set(id,{g:c[k],i});
  }
 }
 return {roots,edges,idx,work};
}
function fixture(seed,segments,span,gates){
 let x=seed>>>0;const next=()=>{x=(Math.imul(x,1664525)+1013904223)>>>0;return x;};
 const L=segments*span+1,n=L+gates*(L-1),perm=Array.from({length:n},(_,i)=>i+1);
 for(let i=n-1;i>0;i--){const j=next()%(i+1);[perm[i],perm[j]]=[perm[j],perm[i]];}
 const nodes=perm.slice(0,L),clauses=[];
 for(let i=0;i<L-1;i++){const a=nodes[i],b=nodes[i+1],gs=perm.slice(L+i*gates,L+(i+1)*gates);for(let mask=0;mask<2**gates;mask++)clauses.push([-a,b,...gs.map((g,j)=>mask&(1<<j)?g:-g)]);}
 for(let i=clauses.length-1;i>0;i--){const j=next()%(i+1);[clauses[i],clauses[j]]=[clauses[j],clauses[i]];}
 return {s:{kind:"cnf",n,clauses},nodes,landmarks:nodes.filter((_,i)=>i%span===0)};
}
function run(seed,segments,span,gates){
 const {s,nodes,landmarks:L}=fixture(seed,segments,span,gates);
 const packet={source:key(s),roots:[]};let train=0;
 const d=compile(s);let directTrain=0;
 function directQuery(a,b,expected){const t=search(d,a,b);let w=t.work;if(t.path){const v=verifyPath(d,a,b,t.path);assert(v.ok&&expected==="UNSAT","direct resolution");w+=v.work;}else{const f=root(s,a,b);assert(f.proof.decision===expected,"direct fallback");w+=f.work;}return w;}
 for(let i=0;i<L.length-1;i++){const r=root(s,L[i],L[i+1]);assert(r.proof.decision==="UNSAT","training");train+=r.work;packet.roots.push({a:r.a,b:r.b,proof:r.proof});directTrain+=directQuery(r.a,r.b,"UNSAT");}
 const h=open(s,packet),peer=open(s,clone(packet));assert(h&&peer,"independent restore");
 const bad=clone(packet);bad.roots[0].b=L[2];assert(open(s,bad)===null,"changed intention");
 const forged=clone(packet);forged.roots[0].proof.learned=[[1,-1],[]];assert(open(s,forged)===null,"forged root");
 const changed=clone(s);changed.clauses.pop();assert(open(changed,packet)===null,"changed source");
 const held=[];
 for(let i=0;i<L.length;i++)for(let j=i+2;j<L.length;j++)held.push([L[i],L[j],"composition"],[-L[j],-L[i],"contraposition"]);
 for(let i=0;i<segments;i++){held.push([L[i+1],L[i],"reverse"],[nodes[i*span+1],L[i+1],"untrained"]);}
 let cold=0,warm=0,direct=0,composed=0,shifted=0,novel=0,maxPath=0,refusals=0,sat=0,unsat=0,paidAt=null;
 const cumulative=[];let cumulativeCold=train,cumulativeWarm=train+h.work+peer.work;
 for(const [a,b,kind] of held){
  const r=root(s,a,b);cold+=r.work;cumulativeCold+=r.work;
  const expected=kind==="reverse"?"SAT":"UNSAT";assert(r.proof.decision===expected,"fixture decision");
  if(expected==="SAT")sat++;else unsat++;
  const p=search(h,a,b);let cost=p.work;
  if(p.path){const v=verifyPath(peer,a,b,p.path);assert(v.ok&&expected==="UNSAT","qualified composition");cost+=v.work;composed++;maxPath=Math.max(maxPath,p.path.length);assert(p.path.length>=2,"novel target");novel++;
   const fake=clone(p.path);fake[0].i=999;assert(!verifyPath(peer,a,b,fake).ok,"path tamper");refusals++;
  }else{const f=root(s,a,b);assert(f.proof.decision===expected,"warm fallback");cost+=f.work;shifted++;}
  warm+=cost;cumulativeWarm+=cost;
  direct+=directQuery(a,b,expected);
  if(paidAt===null&&cumulativeWarm<=cumulativeCold)paidAt=cumulative.length+1;
  cumulative.push({kind,cold:cumulativeCold,warm:cumulativeWarm});
 }
 return {seed,gates,variables:s.n,clauses:s.clauses.length,training:packet.roots.length,held:held.length,sat,unsat,composed,novel,shifted,maxPath,refusals:refusals+3,train,admit:h.work,peerRestore:peer.work,coldHeld:cold,warmHeld:warm,coldTotal:train+cold,warmTotal:train+h.work+peer.work+warm,directCompile:d.work,directTrain,directHeld:direct,directTotal:d.work+directTrain+direct,paidAt,packetChars:JSON.stringify(packet).length,cumulative};
}
const rows=[run(29,8,6,1),run(517,12,8,1),run(8881,16,10,1),run(2027,8,6,2)];
const totals={};for(const k of ["training","held","sat","unsat","composed","novel","shifted","refusals","train","admit","peerRestore","coldHeld","warmHeld","coldTotal","warmTotal","directCompile","directTrain","directHeld","directTotal","packetChars"])totals[k]=rows.reduce((s,r)=>s+r[k],0);
return {version:"SGL-001",rows,totals};
}
module.exports=campaign;
if(require.main===module) console.log(JSON.stringify(campaign(require("../adaptive-interpreter/src/conflict_ground.js"),require("../adaptive-interpreter/src/watched_refutation.js")),null,2));
