"use strict";
function capacity(s,{cap=3000000,local=true}={}){
 if(!Number.isSafeInteger(s.n)||s.n<0||!Array.isArray(s.clauses)||s.clauses.some(c=>!Array.isArray(c)||c.length>3||c.some(l=>!Number.isSafeInteger(l)||!l||Math.abs(l)>s.n)))throw Error("source");
 if(!Number.isSafeInteger(cap)||cap<0||typeof local!=="boolean")throw Error("options");
 let work=0,joins=0,localEdges=0,tests=0,augment=0;const nodes=[],active=new Map(),occ=new Map(),edges=new Map(),adj=new Map(),groups=new Map();
 const tick=(k=1)=>{if(work+k>cap)throw Error("work");work+=k;};
 const key=(a,b)=>a<b?`${a},${b}`:`${b},${a}`;
 const clean=c=>[...new Set(c)].sort((a,b)=>a-b);
 function addEdge(a,b,proof){if(a===b)return;const k=key(a,b);if(edges.has(k))return;edges.set(k,proof);for(const [u,v] of [[a,b],[b,a]]){if(!adj.has(u))adj.set(u,new Set());adj.get(u).add(v);}}
 function attach(c,proof){const id=nodes.length;nodes.push({clause:c,...proof});active.set(id,c);for(const l of c){if(!occ.has(l))occ.set(l,new Set());occ.get(l).add(id);}return id;}
 function detach(id){for(const l of active.get(id))occ.get(l).delete(id);active.delete(id);}
 const out=(status,certificate=null,witness=null)=>({status,certificate,witness,metrics:{work,joins,localEdges,tests,augment,edges:edges.size,derived:nodes.length}});
 try{
 for(let i=0;i<s.clauses.length;i++){const c=clean(s.clauses[i]);tick(c.length+1);if(c.some(l=>c.includes(-l)))continue;attach(c,{source:i});if(c.length===2)addEdge(-c[0],-c[1],{kind:"binary",source:i});const S=[...new Set(c.map(Math.abs))].sort((a,b)=>a-b),k=S.join(",");if(!groups.has(k))groups.set(k,{S,ids:[]});groups.get(k).ids.push(i);}
 if(local)for(const {S,ids} of groups.values()){
  if(S.length<2)continue;const allowed=[];for(let b=0;b<2**S.length;b++){tick();if(ids.every(i=>{tick(s.clauses[i].length+1);return s.clauses[i].some(l=>((b>>S.indexOf(Math.abs(l)))&1)===Number(l>0));}))allowed.push(b);}
  for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++)for(const a of [-1,1])for(const b of [-1,1]){tick(allowed.length+1);if(!allowed.some(k=>((k>>i)&1)===Number(a>0)&&((k>>j)&1)===Number(b>0))){let before=edges.size;addEdge(a*S[i],b*S[j],{kind:"local",ids:ids.slice()});localEdges+=edges.size-before;}}
 }
 // Opposite private chain coordinates, contracted by checked resolution. Keep all derived clauses as proof nodes.
 const queue=Array.from({length:s.n},(_,i)=>i+1);
 for(let q=0;q<queue.length;q++){tick();const v=queue[q],p=occ.get(v),n=occ.get(-v);if(p?.size!==1||n?.size!==1)continue;const a=[...p][0],b=[...n][0];if(a===b)continue;const A=active.get(a),B=active.get(b);if(A.length<2||B.length<2)continue;
  // Do not contract resource coordinates appearing in any source-qualified mutex relation.
  if(adj.has(v)||adj.has(-v))continue;
  tick(A.length+B.length+1);const c=clean([...A.filter(l=>l!==v),...B.filter(l=>l!==-v)]);if(c.some(l=>c.includes(-l)))continue;
  detach(a);detach(b);attach(c,{parents:[a,b],pivot:v});joins++;for(const l of c)queue.push(Math.abs(l));
 }
 // Demand sets with nonoverlapping literal identities. Prefer active clauses supported by mutex graph.
 const candidates=[...active].filter(([id,c])=>c.length&&c.some(l=>adj.has(l))).sort((a,b)=>a[1].length-b[1].length||a[0]-b[0]);
 const demands=[],used=new Set();
 for(const [id,c] of candidates){tick(c.length+1);if(c.some(l=>used.has(l)))continue;demands.push(id);for(const l of c)used.add(l);}
 // Admit isolated demand clauses only if they use fresh absolute coordinates and no mutex endpoints.
 for(const [id,c] of active){tick(c.length+1);if(!c.length||c.some(l=>adj.has(l)||adj.has(-l)||used.has(l)||used.has(-l)))continue;demands.push(id);for(const l of c)used.add(l);}
 if(!demands.length)return out("UNKNOWN");
 // Greedy partition into certified pairwise-exclusive classes. Each class has at most one true literal.
 const order=[...used].sort((a,b)=>(adj.get(b)?.size||0)-(adj.get(a)?.size||0)||a-b),classes=[],classOf=new Map();
 for(const l of order){tick();let best=-1;const opts=new Set();for(const v of adj.get(l)||[]){tick();if(classOf.has(v))opts.add(classOf.get(v));}
 for(const k of opts){const c=classes[k];tick(c.length);if(c.every(v=>edges.has(key(l,v)))&&(best<0||c.length>classes[best].length))best=k;}
 if(best<0){best=classes.length;classes.push([]);}classes[best].push(l);classOf.set(l,best);}
 const neighbors=demands.map(id=>[...new Set(nodes[id].clause.map(l=>classOf.get(l)))]),owner=Array(classes.length).fill(-1),match=Array(demands.length).fill(-1);
 // Iterative alternating BFS for each augmentation.
 for(let root=0;root<demands.length;root++){
  const seenD=new Set([root]),seenR=new Set(),parent=new Map(),todo=[root];let end=-1;
  for(let q=0;q<todo.length&&end<0;q++){const d=todo[q];for(const k of neighbors[d]){tick();if(seenR.has(k))continue;seenR.add(k);parent.set(k,d);if(owner[k]<0){end=k;break;}const x=owner[k];if(!seenD.has(x)){seenD.add(x);todo.push(x);}}}
  if(end<0)continue;
  while(end>=0){tick();const d=parent.get(end),old=match[d];owner[end]=d;match[d]=end;end=old;}augment++;
 }
 // Maximum matching obtained on all demands. Recover the full Hall deficiency by alternating reachability.
 const todo=[],seenD=new Set(),seenR=new Set();
 for(let d=0;d<match.length;d++){tick();if(match[d]<0){todo.push(d);seenD.add(d);}}
 if(todo.length){
  for(let q=0;q<todo.length;q++)for(const k of neighbors[todo[q]]){tick();if(seenR.has(k))continue;seenR.add(k);const x=owner[k];if(x<0)throw Error("maximum matching invariant");if(!seenD.has(x)){seenD.add(x);todo.push(x);}}
  const D=[...seenD].map(d=>demands[d]),R=[...seenR].sort((a,b)=>a-b),dl=new Set(D.flatMap(id=>nodes[id].clause)),cliques=R.map(k=>classes[k].filter(l=>dl.has(l)));
  const pairProofs=[];for(const c of cliques)for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++){tick();pairProofs.push({a:c[i],b:c[j],proof:edges.get(key(c[i],c[j]))});}
  return out("UNSAT",{nodes,demands:D,classes:cliques,pairProofs});
 }
 const w=Array(s.n).fill(0),fixed=new Map(),selected=new Set();
 for(let d=0;d<demands.length;d++){tick();selected.add(nodes[demands[d]].clause.find(l=>classOf.get(l)===match[d]));}
 for(const l of used){tick();const v=Math.abs(l)-1,b=selected.has(l)?Number(l>0):Number(l<0);if(fixed.has(v)&&fixed.get(v)!==b)return out("UNKNOWN");fixed.set(v,b);w[v]=b;}
 // Restore eliminated private coordinates in reverse order; their parent clauses need only one extension.
 for(let id=nodes.length-1;id>=0;id--){const e=nodes[id];if(!e.parents)continue;tick();const [a,b]=e.parents.map(j=>nodes[j].clause);const v=e.pivot-1;const holds=c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0));w[v]=0;tick(a.length+b.length);if(!holds(a)||!holds(b))w[v]=1;}
 if(s.clauses.every(c=>{tick(c.length+1);return c.some(l=>w[Math.abs(l)-1]===Number(l>0));}))return out("SAT",null,w);
 return out("UNKNOWN");
 }catch(e){if(e.message!=="work")throw e;return out("UNKNOWN");}
}
function verify(s,r){
 if(r.status==="SAT")return Array.isArray(r.witness)&&r.witness.length===s.n&&r.witness.every(b=>b===0||b===1)&&s.clauses.every(c=>c.some(l=>r.witness[Math.abs(l)-1]===Number(l>0)));
 if(r.status!=="UNSAT"||!r.certificate)return false;
 const {nodes,demands,classes,pairProofs}=r.certificate;
 const clean=c=>[...new Set(c)].sort((a,b)=>a-b),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),key=(a,b)=>a<b?`${a},${b}`:`${b},${a}`;
 try{
 if(![nodes,demands,classes,pairProofs].every(Array.isArray)||demands.length<=classes.length||new Set(demands).size!==demands.length)return false;
 for(let i=0;i<nodes.length;i++){const e=nodes[i];if(!Array.isArray(e.clause)||e.clause.some(l=>!Number.isInteger(l)||!l||Math.abs(l)>s.n)||!same(e.clause,clean(e.clause)))return false;
 if(Number.isInteger(e.source)){if(e.source<0||e.source>=s.clauses.length||!same(e.clause,clean(s.clauses[e.source])))return false;}
 else{if(!Array.isArray(e.parents)||e.parents.length!==2||e.parents.some(j=>!Number.isInteger(j)||j<0||j>=i)||!Number.isInteger(e.pivot)||e.pivot<=0||e.pivot>s.n)return false;const [a,b]=e.parents.map(j=>nodes[j].clause);if(!a.includes(e.pivot)||!b.includes(-e.pivot)||!same(e.clause,clean([...a.filter(l=>l!==e.pivot),...b.filter(l=>l!==-e.pivot)])))return false;}}
 const D=new Set();for(const id of demands){if(!Number.isInteger(id)||id<0||id>=nodes.length||!nodes[id].clause.length)return false;for(const l of nodes[id].clause){if(D.has(l))return false;D.add(l);}}
 const P=new Map();for(const e of pairProofs){if(!Number.isInteger(e.a)||!Number.isInteger(e.b)||e.a===e.b||!D.has(e.a)||!D.has(e.b)||P.has(key(e.a,e.b)))return false;const p=e.proof;if(p.kind==="binary"){if(!Number.isInteger(p.source)||p.source<0||p.source>=s.clauses.length||!same(clean(s.clauses[p.source]),clean([-e.a,-e.b])))return false;}
 else if(p.kind==="local"){if(!Array.isArray(p.ids)||!p.ids.length||p.ids.some(i=>!Number.isInteger(i)||i<0||i>=s.clauses.length))return false;const S=[...new Set(p.ids.flatMap(i=>s.clauses[i].map(Math.abs)))];if(S.length>3||![e.a,e.b].every(l=>S.includes(Math.abs(l))))return false;for(let b=0;b<2**S.length;b++){const a=new Map(S.map((v,i)=>[v,(b>>i)&1]));const t=l=>a.get(Math.abs(l))===Number(l>0);if(t(e.a)&&t(e.b)&&p.ids.every(i=>s.clauses[i].some(t)))return false;}}
 else return false;P.set(key(e.a,e.b),true);}
 const seen=new Set();for(const c of classes){if(!Array.isArray(c)||!c.length)return false;for(const l of c){if(!D.has(l)||seen.has(l))return false;seen.add(l);}for(let i=0;i<c.length;i++)for(let j=i+1;j<c.length;j++)if(!P.has(key(c[i],c[j])))return false;}
 return seen.size===D.size;
 }catch{return false;}
}
module.exports={capacity,verify};
