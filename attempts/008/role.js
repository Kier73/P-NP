"use strict";
const {verify}=require("../007/capacity.js");
function role(s,{cap=3000000}={}){
 if(!Number.isSafeInteger(s.n)||s.n<0||!Array.isArray(s.clauses)||s.clauses.some(c=>!Array.isArray(c)||c.some(l=>!Number.isSafeInteger(l)||!l||Math.abs(l)>s.n)))throw Error("source");
 if(!Number.isSafeInteger(cap)||cap<0)throw Error("cap");
 let work=0,joins=0,roles=0,augment=0;const tick=(k=1)=>{if(work+k>cap)throw Error("work");work+=k;};
 const nodes=[],active=new Map(),occ=new Map();
 const out=(status,certificate=null,witness=null,reason=null)=>({status,certificate,witness,reason,metrics:{work,joins,roles,augment}});
 const clean=c=>[...new Set(c)].sort((a,b)=>a-b);
 function add(c,p){let id=nodes.length;nodes.push({clause:c,...p});active.set(id,c);for(const l of c){if(!occ.has(l))occ.set(l,new Set());occ.get(l).add(id);}return id;}
 function remove(id){for(const l of active.get(id))occ.get(l).delete(id);active.delete(id);}
 try{
 for(let i=0;i<s.clauses.length;i++){const c=clean(s.clauses[i]);tick(c.length+1);if(!c.length)return out("UNSAT",{kind:"empty",source:i});if(!c.some(l=>c.includes(-l)))add(c,{source:i});}
 const todo=Array.from({length:s.n},(_,i)=>i+1);
 for(let k=0;k<todo.length;k++){tick();let v=todo[k],p=occ.get(v),n=occ.get(-v);if(p?.size!==1||n?.size!==1)continue;const a=[...p][0],b=[...n][0],A=active.get(a),B=active.get(b);if(A.length<3||B.length<3)continue;tick(A.length+B.length+1);const c=clean([...A.filter(l=>l!==v),...B.filter(l=>l!==-v)]);if(c.some(l=>c.includes(-l)))continue;remove(a);remove(b);add(c,{parents:[a,b],pivot:v});joins++;for(const l of c)todo.push(Math.abs(l));}
 const edges=new Map(),seeds=new Map(),labels=new Map();
 const set=(i,b)=>{if(seeds.has(i)&&seeds.get(i)!==b)throw Error("role-conflict");seeds.set(i,b);};
 function edge(a,b,p){if(!edges.has(a))edges.set(a,[]);if(!edges.has(b))edges.set(b,[]);edges.get(a).push([b,p]);edges.get(b).push([a,p]);}
 for(const [id,c] of active){tick();if(c.length!==2)set(id,1);}
 for(let v=1;v<=s.n;v++){tick();const p=[...(occ.get(v)||[])],n=[...(occ.get(-v)||[])];if(!p.length&&!n.length)continue;if(p.length>1&&n.length>1)return out("UNKNOWN",null,null,"repeated-both-signs");
  for(const a of [p,n])if(a.length>1){for(const i of a){tick();set(i,0);}for(let j=1;j<a.length;j++){tick();edge(a[0],a[j],0);}}
  if(p.length&&n.length){tick();edge(p[0],n[0],1);}
  else{const a=p.length?p:n;if(a.length===1)set(a[0],1);else return out("UNKNOWN",null,null,"one-sided-repeated");}
 }
 const spread=(root,b)=>{const Q=[[root,b]];for(let i=0;i<Q.length;i++){tick();const [u,c]=Q[i];if(labels.has(u)){if(labels.get(u)!==c)throw Error("role-conflict");continue;}if(seeds.has(u)&&seeds.get(u)!==c)throw Error("role-conflict");labels.set(u,c);roles++;for(const [v,p] of edges.get(u)||[]){tick();if(!labels.has(v))Q.push([v,c^p]);else if(labels.get(v)!==(c^p))throw Error("role-conflict");}}};
 for(const [i,b] of seeds)spread(i,b);
 for(const [i] of active)if(!labels.has(i))spread(i,1);
 const D=[],used=new Set(),mutex=new Map(),adj=new Map();const key=(a,b)=>a<b?`${a},${b}`:`${b},${a}`;
 for(const [i,c] of active){tick(c.length+1);if(labels.get(i)){for(const l of c){if(used.has(l)||used.has(-l))return out("UNKNOWN",null,null,"demand-overlap");used.add(l);adj.set(l,new Set());}D.push(i);}}
 for(const [i,c] of active)if(!labels.get(i)){tick();if(c.length!==2||!Number.isInteger(nodes[i].source)||!c.every(l=>used.has(-l)))return out("UNKNOWN",null,null,"resource-shape");const [a,b]=c.map(l=>-l);mutex.set(key(a,b),nodes[i].source);adj.get(a).add(b);adj.get(b).add(a);}
 const classes=[],classOf=new Map();
 for(const l of used){tick();if(classOf.has(l))continue;const Q=[l],k=classes.length;classOf.set(l,k);for(let q=0;q<Q.length;q++)for(const v of adj.get(Q[q])){tick();if(!classOf.has(v)){classOf.set(v,k);Q.push(v);}}for(const v of Q){tick();if(adj.get(v).size!==Q.length-1)return out("UNKNOWN",null,null,"nonclique");}classes.push(Q);}
 const N=D.map(i=>[...new Set(nodes[i].clause.map(l=>classOf.get(l)))]),owner=Array(classes.length).fill(-1),match=Array(D.length).fill(-1);
 for(let d=0;d<D.length;d++){const Q=[d],seen=new Set([d]),prev=new Map();let end=-1;for(let q=0;q<Q.length&&end<0;q++)for(const r of N[Q[q]]){tick();if(prev.has(r))continue;prev.set(r,Q[q]);if(owner[r]<0){end=r;break;}if(!seen.has(owner[r])){seen.add(owner[r]);Q.push(owner[r]);}}if(end<0)continue;while(end>=0){tick();let u=prev.get(end),old=match[u];owner[end]=u;match[u]=end;end=old;}augment++;}
 const Q=[],S=new Set(),R=new Set();for(let d=0;d<D.length;d++){tick();if(match[d]<0){Q.push(d);S.add(d);}}
 if(Q.length){for(let q=0;q<Q.length;q++)for(const r of N[Q[q]]){tick();if(R.has(r))continue;R.add(r);if(owner[r]<0)throw Error("matching");if(!S.has(owner[r])){S.add(owner[r]);Q.push(owner[r]);}}
 const demands=[...S].map(d=>D[d]),ls=new Set(demands.flatMap(i=>nodes[i].clause)),cliques=[...R].map(r=>classes[r].filter(l=>ls.has(l))),pairProofs=[];
 for(const c of cliques)for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++){tick();pairProofs.push({a:c[i],b:c[j],proof:{kind:"binary",source:mutex.get(key(c[i],c[j]))}});}
 return out("UNSAT",{nodes,demands,classes:cliques,pairProofs});}
 const w=Array(s.n).fill(0);for(let d=0;d<D.length;d++){const choice=nodes[D[d]].clause.find(l=>classOf.get(l)===match[d]);for(const l of nodes[D[d]].clause){tick();w[Math.abs(l)-1]=Number((l===choice)===(l>0));}}
 for(let i=nodes.length-1;i>=0;i--){const e=nodes[i];if(!e.parents)continue;const [a,b]=e.parents.map(j=>nodes[j].clause);tick(a.length+b.length+1);w[e.pivot-1]=0;if(![a,b].every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0))))w[e.pivot-1]=1;}
 if(s.clauses.every(c=>{tick(c.length+1);return c.some(l=>w[Math.abs(l)-1]===Number(l>0));}))return out("SAT",null,w);
 return out("UNKNOWN",null,null,"witness");
 }catch(e){if(e.message!=="work"&&e.message!=="role-conflict")throw e;return out("UNKNOWN",null,null,e.message);}
}
function verifyRole(s,r){
 if(r.status==="UNSAT"&&r.certificate?.kind==="empty")return Number.isInteger(r.certificate.source)&&r.certificate.source>=0&&r.certificate.source<s.clauses.length&&s.clauses[r.certificate.source].length===0;
 return verify(s,r);
}
module.exports={role,verifyRole};
