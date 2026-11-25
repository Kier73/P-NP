// DGN-023: retain a symbolic predicate instead of expanding preimage rows.
function makeSymbolic(N,R){
"use strict";
const copy=x=>JSON.parse(JSON.stringify(x)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ids=n=>Array.from({length:n},(_,i)=>i+1);
function meter(limit){if(!Number.isSafeInteger(limit)||limit<0||limit>20000000)throw Error("budget");return {work:0,left(){return limit-this.work},tick(n=1){if(!Number.isSafeInteger(n)||n<0||n>this.left())throw Error("budget");this.work+=n}}}
function intention(g,from,E){return Number.isInteger(from)&&!!g.sources[from]&&Array.isArray(E)&&E.length<=g.sources[from].n&&E.every(e=>e&&Number.isInteger(e.v)&&e.v>=1&&e.v<=g.sources[from].n&&[1,2].includes(e.mask))&&new Set(E.map(e=>e.v)).size===E.length}
function route(g,adj,from,T){
 const Q=[from],prev=new Map([[from,null]]);for(let i=0;i<Q.length;i++){const v=Q[i];T.tick();if(v===g.root)break;for(const j of adj[v]){T.tick();const w=g.edges[j].to;if(!prev.has(w)){prev.set(w,j);Q.push(w)}}}
 if(!prev.has(g.root))return null;const p=[];for(let v=g.root;v!==from;){T.tick();let j=prev.get(v);p.push(j);v=g.edges[j].from}return p.reverse()
}
function form(g,from,E,path,T,independent=false){
 let at=from,labels=ids(g.sources[from].n),next=labels.length+1,scale=1n,kept=0,dropped=0;
 const clauses=E.map(e=>[e.mask===2?e.v:-e.v]),needed=new Set(E.map(e=>e.v)),live=new Set(),seen=new Set([at]);
 T.tick(labels.length+E.length);
 function append(c){T.tick(c.length+1);clauses.push(c);for(const l of c)needed.add(Math.abs(l))}
 function mapClause(c){T.tick(c.length+1);return c.map(l=>Math.sign(l)*labels[Math.abs(l)-1])}
 for(const j of path){T.tick();const e=g.edges[j];if(!e||e.from!==at||seen.has(e.to))throw Error("path");seen.add(e.to);
  if(e.kind==="signed"){
   const a=Array(labels.length);for(let i=0;i<labels.length;i++){T.tick();const l=e.map[i];a[Math.abs(l)-1]=Math.sign(l)*labels[i]}labels=a;
  }else{
   const p=e.proof,s=g.sources[at];
   for(const q of p.steps){
    T.tick();const v=Math.abs(labels[q.v-1]);let use;
    if(independent){use=false;for(const c of clauses){T.tick(c.length+1);if(c.some(l=>Math.abs(l)===v))use=true}}
    else use=needed.has(v);
    if(use){live.add(v);kept++;if(q.multiplicity===1)for(const i of q.ids)append(mapClause(s.clauses[i]))}
    else{dropped++;scale*=BigInt(q.multiplicity)}
   }
   labels=p.residual.variables.map(v=>{T.tick();return labels[v-1]});
   if(!labels.length){T.tick();labels=[next++]}
  }
  at=e.to;
 }
 if(at!==g.root)throw Error("path");
 for(const l of labels){T.tick();live.add(Math.abs(l))}
 for(const c of g.sources[at].clauses)append(mapClause(c));
 const variables=[...live].sort((a,b)=>a-b),m=new Map(variables.map((v,i)=>[v,i+1]));
 if(variables.length>512||clauses.length>4096)throw Error("factor-cap");
 const cnf={kind:"cnf",n:variables.length,clauses:clauses.map(c=>{T.tick(c.length+1);return c.map(l=>{const v=m.get(Math.abs(l));if(!v)throw Error("closure");return Math.sign(l)*v})})};
 return {cnf,scale:String(scale),kept,dropped};
}
function relation(cnf,T,independent){
 const affine=[],factors=[];
 for(const c of cnf.clauses){
  T.tick(c.length+1);if(c.length===1){affine.push({vars:[Math.abs(c[0])-1],rhs:Number(c[0]>0)});continue}
  const scope=[...new Set(c.map(l=>Math.abs(l)-1))].sort((a,b)=>a-b);if(scope.length>12)throw Error("factor-cap");
  const cells=Array(2**scope.length),index=new Map(scope.map((v,i)=>[v,i]));
  if(independent){const a=new Map();function rec(j,k){if(j===scope.length){T.tick(c.length+1);let yes=false;for(const l of c)if(a.get(Math.abs(l)-1)===Number(l>0))yes=true;cells[k]=yes?"1":null;return}for(const b of [0,1]){a.set(scope[j],b);rec(j+1,k+b*2**j)}}rec(0,0)}
  else for(let k=0;k<cells.length;k++){T.tick(c.length+1);cells[k]=c.some(l=>((k>>index.get(Math.abs(l)-1))&1)===Number(l>0))?"1":null}
  factors.push({scope,cells});
 }
 if(affine.length>2048||factors.length>4096)throw Error("factor-cap");
 return {kind:"relations",domains:Array(cnf.n).fill(2),affine,factors};
}
function open(g,{verification=4000000,cells=65536}={}){
 g=copy(g);const q=N.qualifyGraph(g,{verification});if(q.status!=="exact")return {status:"UNKNOWN",reason:q.reason,verificationWork:q.work};
 const paths=new Map();
 function query(from,E,{work=600000,verification=1200000}={}){
  if(!intention(g,from,E))throw Error("intention");
  const T=meter(work),V=meter(verification);let plan=null,phase="route";
  try{let path=paths.get(from);if(!path){path=route(g,q.adjacency,from,T);if(path===null)return {status:"UNKNOWN",reason:"no-path",metrics:{producer:T.work,verification:0}};paths.set(from,path)}
   phase="formation";plan=form(g,from,E,path,T);let s=relation(plan.cnf,T,false),formation=T.work;
   phase="contraction";const r=R.run(s,"count",{work:T.left(),verification:V.left(),cells});T.tick(r.attempts[0].work);V.tick(r.attempts[0].verificationWork);
   if(r.status!=="exact")return {status:"UNKNOWN",reason:r.attempts[0].status,phase,metrics:{producer:T.work,verification:V.work,formation}};
   return {status:"exact",version:"DGN-023-query-v1",from,assumptions:copy(E),path:path.slice(),plan,receipt:r,count:String(BigInt(plan.scale)*BigInt(r.value)),metrics:{producer:T.work,verification:V.work,formation,peak:r.metrics.peak}};
  }catch(e){if(["budget","factor-cap","closure"].includes(e.message))return {status:"UNKNOWN",reason:e.message,phase,metrics:{producer:T.work,verification:V.work}};throw e}
 }
 return {status:"admitted",verificationWork:q.work,query};
}
function verify(g,Q,{verification=12000000,cells=65536,telemetry=null}={}){
 let T;try{T=meter(verification);if(!Array.isArray(Q)||Q.length>4096)return false;const a=N.qualifyGraph(g,{verification:T.left()});T.tick(a.work);if(a.status!=="exact")return false;
 for(const q of Q){T.tick();if(q?.status!=="exact"||q.version!=="DGN-023-query-v1"||!intention(g,q.from,q.assumptions)||!Array.isArray(q.path)||q.path.length>=g.sources.length)return false;
  const p=form(g,q.from,q.assumptions,q.path,T,true);if(!same(p,q.plan))return false;
  const s=relation(p.cnf,T,true),v={work:0},ok=R.verify(s,"count",q.receipt,T.left(),v,cells);T.tick(v.work);if(!ok||q.count!==String(BigInt(p.scale)*BigInt(q.receipt.value)))return false
 }return true;
 }catch{return false}finally{if(telemetry&&T)telemetry.work=T.work}
}
return {open,verify};
}
module.exports=makeSymbolic(require('./heterogeneous_network.js'),require('../../adaptive-interpreter/src/relations.js'));
