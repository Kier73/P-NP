// SG-019: source-qualified reusable implication ledger and heterogeneous proof composition.
function makeComposer(C,P){
"use strict";
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=4096&&Array.isArray(s.clauses)&&s.clauses.length<=50000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=12&&c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n));
const bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),canon=c=>[...new Set(c)].sort((a,b)=>a-b),key=c=>canon(c).join(","),bit=x=>1n<<BigInt(x),scope=c=>[...new Set(c.map(Math.abs))].sort((a,b)=>a-b);
const ok=(b,m)=>{if(!b)throw Error(m)},par=x=>{let t=0;while(x){x&=x-1n;t^=1}return t};
function meter(limit){ok(Number.isSafeInteger(limit)&&limit>=0&&limit<=20000000,"budget");return{work:0,tick(n=1){if(this.work+n>limit)throw Error("work");this.work+=n}}}
function verify(s,r,limit=10000000){try{
 if(!valid(s)||r?.source!==bind(s)||r.status!=="proved-unsat"||!Array.isArray(r.nodes)||r.nodes.length>200000)return false;
 let M=meter(limit),N=[];
 for(let i=0;i<r.nodes.length;i++){let q=r.nodes[i],prev=j=>Number.isInteger(j)&&j>=0&&j<i;M.tick();
 if(q.op==="source"){if(!Number.isInteger(q.index)||q.index<0||q.index>=s.clauses.length)return false;N.push({clause:canon(s.clauses[q.index])})}
 else if(q.op==="local"){let V=q.scope;if(!Array.isArray(V)||V.length>8||!V.every((v,j)=>Number.isInteger(v)&&v>0&&v<=s.n&&(!j||v>V[j-1]))||!Array.isArray(q.parents)||!q.parents.every(j=>prev(j)&&N[j].clause&&N[j].clause.every(l=>V.includes(Math.abs(l))))||typeof q.row!=="string"||!/^(0|[1-9][0-9]*)$/.test(q.row))return false;
 let row=BigInt(q.row);if(row&~V.reduce((a,v)=>a|bit(v),1n))return false;
 for(let u=0;u<2**V.length;u++){let a=1n;for(let j=0;j<V.length;j++)if(u&(1<<j))a|=bit(V[j]);let sat=true;for(let j of q.parents){M.tick(N[j].clause.length+1);if(!N[j].clause.some(l=>Boolean(a&bit(Math.abs(l)))===(l>0))){sat=false;break}}if(sat&&par(a&row))return false}N.push({row})}
 else if(q.op==="xor"){if(!prev(q.a)||!prev(q.b)||N[q.a].row===undefined||N[q.b].row===undefined)return false;N.push({row:N[q.a].row^N[q.b].row})}
 else if(q.op==="unit"){if(!prev(q.a)||N[q.a].row===undefined)return false;let z=N[q.a].row,v=z>>1n;if(!v||v&(v-1n))return false;let j=v.toString(2).length;N.push({clause:[z&1n?j:-j]})}
 else if(q.op==="resolve"){if(!prev(q.a)||!prev(q.b)||!Number.isInteger(q.v)||q.v<1||q.v>s.n)return false;let a=N[q.a].clause,b=N[q.b].clause;if(!a?.includes(q.v)||!b?.includes(-q.v))return false;N.push({clause:canon([...a.filter(l=>l!==q.v),...b.filter(l=>l!==-q.v)])})}
 else return false;
 }
 let t=r.terminal;if(!t)return false;
 if(t.kind==="affine")return Number.isInteger(t.id)&&N[t.id]?.row===1n;
 if(t.kind==="empty")return Number.isInteger(t.id)&&N[t.id]?.clause?.length===0;
 if(t.kind==="color"||t.kind==="residual"){let a=t.variables,ids=t.clauses;if(!Array.isArray(a)||!a.length||a.length>4096||!a.every(v=>Number.isInteger(v)&&v>0&&v<=s.n)||new Set(a).size!==a.length||!Array.isArray(ids)||ids.length>50000)return false;let map=new Map(a.map((v,i)=>[v,i+1])),clauses=[];for(let j of ids){if(!Number.isInteger(j)||!N[j]?.clause||N[j].clause.some(l=>!map.has(Math.abs(l))))return false;M.tick(N[j].clause.length+1);clauses.push(N[j].clause.map(l=>Math.sign(l)*map.get(Math.abs(l))))}return t.kind==="color"?C.verify({n:a.length,clauses},t.receipt,limit-M.work):t.receipt?.decision==="UNSAT"&&P.verify({kind:"cnf",n:a.length,clauses},"decision",t.receipt,limit-M.work)}
 return false;
}catch{return false}}
function solve(s,{work=5000000,verification=10000000,width=5,colors=null,nodeCap=100000,scopeCap=50000,residualWork=300000,residualWidth=12}={}){
 ok(valid(s)&&Number.isInteger(width)&&width>=1&&width<=8&&Number.isInteger(nodeCap)&&nodeCap>=1&&nodeCap<=200000&&Number.isInteger(scopeCap)&&scopeCap>=1&&scopeCap<=100000&&Number.isSafeInteger(residualWork)&&residualWork>=0&&residualWork<=20000000&&Number.isInteger(residualWidth)&&residualWidth>=0&&residualWidth<=16&&(colors===null||Number.isInteger(colors)&&colors>=2&&colors<=12),"source");
 let M=meter(work),nodes=[],facts=[],clauses=new Map(),occ=new Map(),byScope=new Map(),units=[],basis=new Map(),scopes=new Map(),queue=[],metrics={localTests:0,affineRows:0,units:0,resolutions:0,charts:0,graphWork:0,residualWork:0,residualAttempts:0},terminal=null;
 function push(q,v){if(nodes.length>=nodeCap)throw Error("node-cap");let id=nodes.length;nodes.push(q);facts.push(v);return id}
 function addClause(q,c){c=canon(c);let k=key(c);if(clauses.has(k))return clauses.get(k);if(c.some(l=>c.includes(-l)))return null;let id=push(q,{clause:c});clauses.set(k,id);let sk=scope(c).join(','),sl=byScope.get(sk)||[];sl.push(id);byScope.set(sk,sl);for(let l of c){let a=occ.get(l)||[];a.push(id);occ.set(l,a)}if(c.length===1)units.push(id);if(!c.length)terminal={kind:"empty",id};return id}
 function addScope(V){let k=V.join(",");if(V.length>width||scopes.has(k))return;if(scopes.size>=scopeCap)throw Error("scope-cap");scopes.set(k,V);queue.push(V)}
 function xor(a,b){M.tick();return push({op:"xor",a,b},{row:facts[a].row^facts[b].row})}
 function insert(id){let row=facts[id].row;while(row){let p=row.toString(2).length-1;if(!basis.has(p)){if(!p){terminal={kind:"affine",id};return}basis.set(p,id);return}id=xor(id,basis.get(p));row=facts[id].row}}
 function finish(){let used=new Set(),todo=["color","residual"].includes(terminal.kind)?terminal.clauses.slice():[terminal.id];while(todo.length){let i=todo.pop();if(used.has(i))continue;used.add(i);let q=nodes[i];if(q.op==="local")todo.push(...q.parents);if(q.op==="xor"||q.op==="resolve")todo.push(q.a,q.b);if(q.op==="unit")todo.push(q.a)}let ids=[...used].sort((a,b)=>a-b),map=new Map(ids.map((x,i)=>[x,i])),proof=ids.map(i=>{let q={...nodes[i]};if(q.op==="local")q.parents=q.parents.map(j=>map.get(j));if(q.op==="xor"||q.op==="resolve"){q.a=map.get(q.a);q.b=map.get(q.b)}if(q.op==="unit")q.a=map.get(q.a);return q});let t={...terminal};if(["color","residual"].includes(t.kind))t.clauses=t.clauses.map(j=>map.get(j));else t.id=map.get(t.id);
 let r={source:bind(s),status:"proved-unsat",nodes:proof,terminal:t,metrics:{...metrics,work:M.work,ledgerNodes:nodes.length,proofNodes:proof.length}};return verify(s,r,verification)?r:{source:bind(s),status:"UNKNOWN",reason:"verification-refused",metrics:r.metrics}}
 function graph(k){
 let groups=[],owner=new Map();for(let id of clauses.values()){let c=facts[id].clause;M.tick();if(c.length!==k||!c.every(l=>l>0)||c.some(v=>owner.has(v)))continue;let yes=true;for(let i=0;i<k;i++)for(let j=i+1;j<k;j++){M.tick();if(!clauses.has(key([-c[i],-c[j]])))yes=false}if(yes){let g=groups.length;groups.push(c);c.forEach(v=>owner.set(v,g))}}
 let edges=new Map();for(let id of clauses.values()){let c=facts[id].clause;M.tick();if(c.length!==2||c.some(l=>l>=0))continue;let a=-c[0],b=-c[1],u=owner.get(a),v=owner.get(b);if(u===undefined||v===undefined||u===v)continue;if(u>v){[u,v]=[v,u];[a,b]=[b,a]}let e=u+","+v,z=edges.get(e)||{u,v,pairs:[]};z.pairs.push([a,b]);edges.set(e,z)}
 let adj=groups.map(()=>[]);for(let e of edges.values()){M.tick();if(e.pairs.length!==k||new Set(e.pairs.map(x=>x[0])).size!==k||new Set(e.pairs.map(x=>x[1])).size!==k)continue;let f=new Map(e.pairs),b=new Map(e.pairs.map(([x,y])=>[y,x]));adj[e.u].push({v:e.v,f});adj[e.v].push({v:e.u,f:b})}
 let aligned=new Map();for(let root=0;root<groups.length;root++){if(aligned.has(root))continue;let Q=[root];aligned.set(root,groups[root]);for(let i=0;i<Q.length;i++){let u=Q[i];for(let {v,f} of adj[u]){M.tick(k);if(!aligned.has(v)){aligned.set(v,aligned.get(u).map(x=>f.get(x)));Q.push(v)}}}if(Q.length<3)continue;
 let vars=Q.flatMap(u=>aligned.get(u)),ids=[];for(let u of Q){let g=aligned.get(u);ids.push(clauses.get(key(g)));for(let i=0;i<k;i++)for(let j=i+1;j<k;j++)ids.push(clauses.get(key([-g[i],-g[j]])));for(let {v,f} of adj[u])if(u<v&&g.every((x,i)=>f.get(x)===aligned.get(v)[i]))for(let i=0;i<k;i++)ids.push(clauses.get(key([-g[i],-aligned.get(v)[i]])))}
 let map=new Map(vars.map((v,i)=>[v,i+1])),src={n:vars.length,clauses:ids.map(j=>facts[j].clause.map(l=>Math.sign(l)*map.get(Math.abs(l))))};metrics.charts++;let r=C.solve(src,k,{work:work-M.work,verification});let w=r.metrics?.work??r.work??0;M.tick(w);metrics.graphWork+=w;if(r.status==="proved-unsat"){terminal={kind:"color",variables:vars,clauses:ids,receipt:r};return}
 }}
 try{for(let i=0;i<s.clauses.length;i++){M.tick(s.clauses[i].length+1);let id=addClause({op:"source",index:i},s.clauses[i]);if(id!==null)addScope(scope(s.clauses[i]));if(terminal)return finish()}
 // Discover local affine implications from the original clause ledger.
 function observe(V){let parents=[];for(let m=0;m<2**V.length;m++){M.tick();let W=V.filter((_,i)=>m&(1<<i));parents.push(...(byScope.get(W.join(","))||[]))}let A=[];for(let u=0;u<2**V.length;u++){let a=1n;for(let i=0;i<V.length;i++)if(u&(1<<i))a|=bit(V[i]);let sat=true;for(let id of parents){let c=facts[id].clause;M.tick(c.length+1);if(!c.some(l=>Boolean(a&bit(Math.abs(l)))===(l>0))){sat=false;break}}if(sat)A.push(a)}metrics.localTests++;
 if(!A.length){let id=push({op:"local",scope:V,parents,row:"1"},{row:1n});terminal={kind:"affine",id};return}
 for(let m=1;m<2**V.length;m++){let row=0n;for(let i=0;i<V.length;i++)if(m&(1<<i))row|=bit(V[i]);let rhs=par(row&A[0]),yes=true;for(let a of A){M.tick();if(par(row&a)!==rhs){yes=false;break}}if(yes){row|=BigInt(rhs);metrics.affineRows++;insert(push({op:"local",scope:V,parents,row:String(row)},{row}));if(terminal)return}}
 }
 // Reduce pivots against previously reduced lower pivots. Singleton rows
 // become clauses in the shared ledger, not assumptions.
 function residual(){if(!residualWork)return;let assigned=new Set(units.map(i=>Math.abs(facts[i].clause[0]))),active=[],inc=new Map();for(let id of clauses.values()){let c=facts[id].clause;M.tick(c.length+1);if(c.some(l=>assigned.has(Math.abs(l))))continue;active.push(id);for(let l of c){let v=Math.abs(l),a=inc.get(v)||[];a.push(id);inc.set(v,a)}}let seen=new Set();for(let id of active){if(seen.has(id))continue;let Q=[id],V=new Set();seen.add(id);for(let i=0;i<Q.length;i++)for(let l of facts[Q[i]].clause){M.tick();let v=Math.abs(l);if(V.has(v))continue;V.add(v);for(let j of inc.get(v)||[]){M.tick();if(!seen.has(j)){seen.add(j);Q.push(j)}}}let vars=[...V].sort((a,b)=>a-b);if(!vars.length)continue;let map=new Map(vars.map((v,i)=>[v,i+1])),src={kind:"cnf",n:vars.length,clauses:Q.map(j=>facts[j].clause.map(l=>Math.sign(l)*map.get(Math.abs(l))))};let cap=Math.min(work-M.work,residualWork);if(!cap)return;let r=P.run(src,"decision",{work:cap,width:residualWidth,verification});let used=(r.attempts||[]).reduce((a,x)=>a+(x.work??0),0);M.tick(used);metrics.residualWork+=used;metrics.residualAttempts++;if(r.status==="exact"&&r.decision==="UNSAT"){terminal={kind:"residual",variables:vars,clauses:Q,receipt:r};return}}}
 let unitAt=0;function compose(){let reduced=new Map();for(let [p,id0] of [...basis].sort((a,b)=>a[0]-b[0])){let id=id0;let remaining=facts[id].row&((1n<<BigInt(p))-2n);while(remaining){M.tick();let q=remaining.toString(2).length-1;remaining^=bit(q);if(reduced.has(q)){id=xor(id,reduced.get(q));remaining=facts[id].row&((1n<<BigInt(q))-2n)}}reduced.set(p,id);if((facts[id].row>>1n)===1n<<BigInt(p-1)){let l=facts[id].row&1n?p:-p;let before=clauses.size;addClause({op:"unit",a:id},[l]);metrics.units+=Number(clauses.size>before)}}
 // Unit resolution retains the original clauses and every derived consequence.
 for(;unitAt<units.length;unitAt++){let a=units[unitAt],l=facts[a].clause[0];for(let b of (occ.get(-l)||[]).slice()){M.tick();let c=facts[b].clause.filter(x=>x!==-l),before=clauses.size;addClause({op:"resolve",a:l>0?a:b,b:l>0?b:a,v:Math.abs(l)},c);metrics.resolutions+=Number(clauses.size>before);if(terminal)return}}
 let K=colors===null?[...new Set([...clauses.values()].map(i=>facts[i].clause).filter(c=>c.length>=2&&c.every(l=>l>0)).map(c=>c.length))].sort((a,b)=>a-b):[colors];
 for(let k of K){graph(k);if(terminal)return}residual()}
 let first=queue.length;for(let j=0;j<first;j++){observe(queue[j]);if(terminal)return finish()}compose();if(terminal)return finish();
 // Expand shared scopes only after consuming the initial admitted implications.
 for(let j=0;j<queue.length;j++){let V=queue[j],set=new Set(V),ids=new Set();if(j>=first){observe(V);if(terminal)return finish()}for(let v of V)for(let l of [v,-v])for(let id of occ.get(l)||[]){M.tick();ids.add(id)}for(let id of ids){M.tick();let W=scope(facts[id].clause);if(W.filter(x=>set.has(x)).length>=2)addScope([...new Set([...V,...W])].sort((a,b)=>a-b))}}
 compose();if(terminal)return finish();
 return {source:bind(s),status:"UNKNOWN",reason:"composed-language-compatible",metrics:{...metrics,work:M.work,ledgerNodes:nodes.length},residual:{rank:basis.size,scopes:scopes.size,clauses:clauses.size}}
 }catch(e){if(["work","node-cap","scope-cap"].includes(e.message))return {source:bind(s),status:"UNKNOWN",reason:e.message,metrics:{...metrics,work:M.work,ledgerNodes:nodes.length}};throw e}
}
return {solve,verify}
}
module.exports=makeComposer(require('./color_logic.js'),require('./portfolio.js'));
