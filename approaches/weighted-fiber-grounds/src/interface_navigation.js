// DGN-003: paid interface selection and exact semiring contraction.
function makeNavigator(G,R){
"use strict";
const bind=s=>JSON.stringify({kind:s.kind,n:s.n,clauses:s.clauses});
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=512&&Array.isArray(s.clauses)&&s.clauses.length<=4096&&s.clauses.every(c=>Array.isArray(c)&&c.length<=12&&c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n));
const sorted=a=>[...new Set(a)].sort((a,b)=>a-b);
function meter(limit){if(!Number.isSafeInteger(limit)||limit<0||limit>20000000)throw Error("budget");return {work:0,tick(n=1){if(this.work+n>limit)throw Error("budget");this.work+=n}}}
function relation(s,g,M){
 const ids=new Map(g.interface.map((v,i)=>[v,i])),factors=[];
 for(const q of g.groups){M.tick(1+q.interface.length+q.rows.length);factors.push({scope:q.interface.map(v=>ids.get(v)),cells:q.rows.map(row=>row.count==="0"?null:row.count)})}
 for(const id of g.rest){const c=s.clauses[id],scope=sorted(c.map(l=>ids.get(Math.abs(l)))),p=new Map(scope.map((v,i)=>[v,i])),cells=[];
  for(let x=0;x<2**scope.length;x++){M.tick(c.length+1);cells.push(c.some(l=>((x>>p.get(ids.get(Math.abs(l))))&1)===Number(l>0))?"1":null)}
  factors.push({scope,cells});
 }
 if(!g.interface.length){M.tick(3);factors.push({scope:[0],cells:["1",null]})}
 if(factors.length>4096)throw Error("shape");
 return {kind:"relations",domains:Array(Math.max(1,g.interface.length)).fill(2),affine:[],factors};
}
function estimate(s,K,M){
 const keep=new Set(K),parent=Array.from({length:s.n+1},(_,i)=>i),rest=[],groups=new Map();
 function root(v){while(parent[v]!==v){M.tick();parent[v]=parent[parent[v]];v=parent[v]}return v}
 const scopes=s.clauses.map(c=>{M.tick(c.length+1);return sorted(c.map(Math.abs))});
 for(const q of scopes){let h=q.filter(v=>!keep.has(v));for(const v of h.slice(1)){M.tick();parent[root(v)]=root(h[0])}}
 for(let v=1;v<=s.n;v++){M.tick();if(keep.has(v))continue;let k=root(v);if(!groups.has(k))groups.set(k,{h:0,k:new Set(),literal:0});groups.get(k).h++}
 for(let i=0;i<scopes.length;i++){let q=scopes[i],h=q.filter(v=>!keep.has(v));M.tick(q.length+1);if(!h.length)rest.push(q);else{let g=groups.get(root(h[0]));for(const v of q)if(keep.has(v))g.k.add(v);g.literal+=s.clauses[i].length+1}}
 let local=0,peak=0;const residual=rest.slice();for(const g of groups.values()){let width=g.h+g.k.size;peak=Math.max(peak,width);local+=2**Math.min(width,40)*(g.literal+width+2);residual.push([...g.k])}
 const graph=new Map(K.map(v=>[v,new Set()]));let cost=0,frontier=0;
 for(const q of residual){cost+=2**q.length*(q.length+1);for(const v of q)for(const w of q){M.tick();if(v!==w)graph.get(v).add(w)}}
 while(graph.size){let v=null,d=Infinity;for(const [x,ns] of graph){M.tick();if(ns.size<d){v=x;d=ns.size}}
  const ns=[...graph.get(v)];frontier=Math.max(frontier,d+1);cost+=2**Math.min(d+1,40)*(d+2);
  for(const x of ns){graph.get(x).delete(v);for(const y of ns){M.tick();if(x!==y)graph.get(x).add(y)}}graph.delete(v);
 }
 return {K,localWidth:peak,residualWidth:frontier,estimatedLocal:local,estimatedResidual:cost,score:local+cost};
}
function plan(s,{selection=1000000,width=16,residualWidth=16,candidates=12}={}){
 if(!valid(s)||!Number.isInteger(width)||width<1||width>18||!Number.isInteger(residualWidth)||residualWidth<1||residualWidth>16||!Number.isInteger(candidates)||candidates<2||candidates>64)throw Error("plan");
 const M=meter(selection),all=Array.from({length:s.n},(_,i)=>i+1),degree=new Map(all.map(v=>[v,new Set()])),seen=new Set(),out=[];let truncated=false;
 function offer(K){let k=K.join(",");if(seen.has(k)||out.length>=candidates)return;seen.add(k);out.push(estimate(s,K,M))}
 try{
  for(const c of s.clauses){let q=sorted(c.map(Math.abs));for(const v of q)for(const w of q){M.tick();if(v!==w)degree.get(v).add(w)}}
  offer([]);offer(all);
  let order=all.slice().sort((a,b)=>degree.get(b).size-degree.get(a).size||a-b);let K=[];
  for(let step=1;step<s.n&&out.length<candidates;step*=2){while(K.length<step){M.tick();K.push(order[K.length])}offer(sorted(K))}
 }catch(e){if(e.message!=="budget")throw e;truncated=true}
 const eligible=out.filter(x=>x.localWidth<=width&&x.residualWidth<=residualWidth).sort((a,b)=>a.score-b.score||a.K.length-b.K.length||a.K.join(",").localeCompare(b.K.join(",")));
 return {selectionWork:M.work,truncated,candidates:out,eligible};
}
function run(s,{selection=1000000,work=5000000,verification=10000000,width=16,residualWidth=16,candidates=12,fixed=null}={}){
 if(!valid(s)||!Number.isInteger(width)||width<1||width>18||!Number.isInteger(residualWidth)||residualWidth<1||residualWidth>16)throw Error("source or width");
 const M=meter(work),V=meter(verification);let p;
 if(fixed===null){p=plan(s,{selection:Math.min(selection,work),width,residualWidth,candidates});M.tick(p.selectionWork)}
 else{if(!Array.isArray(fixed)||!fixed.every((v,i)=>Number.isInteger(v)&&v>=1&&v<=s.n&&(!i||v>fixed[i-1])))throw Error("interface");p={selectionWork:0,eligible:[{K:fixed}],candidates:[]}}
 const attempts=[];
 for(const candidate of p.eligible){
  const start=M.work,vstart=V.work;let g,r;
  try{
   g=G.prepare(s,candidate.K,{work:work-M.work,verification:verification-V.work,width});M.tick(g.metrics?.producerWork??0);
   if(g.status!=="exact"){if(g.reason==="verification")V.tick(verification-V.work);attempts.push({K:candidate.K,status:g.reason,work:M.work-start,verificationWork:V.work-vstart});if(g.reason==="verification")break;continue}
   V.tick(g.metrics.verificationWork);
   const source=relation(s,g,M);
   r=R.run(source,"partition",{work:work-M.work,verification:verification-V.work,cells:2**residualWidth});
   M.tick(r.attempts[0].work);V.tick(r.attempts[0].verificationWork);
   attempts.push({K:candidate.K,status:r.status,work:M.work-start,verificationWork:V.work-vstart});
   if(r.status==="exact")return {version:"DGN-003-v1",status:"exact",source:bind(s),count:r.value,ground:g,residual:r,metrics:{work:M.work,verificationWork:V.work,selectionWork:p.selectionWork,attempts,plan:p.candidates}};
   if(r.attempts[0].status==="verification-refused")break;
  }catch(e){if(!["budget","shape"].includes(e.message))throw e;attempts.push({K:candidate.K,status:e.message,work:M.work-start,verificationWork:V.work-vstart});if(e.message==="budget")break}
 }
 return {status:"UNKNOWN",reason:"no-admitted-route",metrics:{work:M.work,verificationWork:V.work,selectionWork:p.selectionWork,attempts,plan:p.candidates}};
}
function verify(s,r,{verification=10000000,translation=1000000,cells=65536}={}){
 try{
 if(!valid(s)||r?.version!=="DGN-003-v1"||r.status!=="exact"||r.source!==bind(s)||typeof r.count!=="string"||!/^(0|[1-9][0-9]*)$/.test(r.count)||r.residual?.value!==r.count)return false;
 const first=Math.floor(verification/2);
 if(!G.verify(s,r.ground,first))return false;
 const source=relation(s,r.ground,meter(translation));
 return R.verify(source,"partition",r.residual,verification-first,null,cells);
 }catch{return false}
}
return {plan,run,verify};
}
module.exports=makeNavigator(require('./weighted_fiber.js'),require('../../adaptive-interpreter/src/relations.js'));
