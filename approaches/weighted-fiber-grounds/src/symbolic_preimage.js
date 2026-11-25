// DGN-023: retain a symbolic predicate instead of expanding preimage rows.
function makeSymbolic(N,R,P,D){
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

 // Keep the observation support fixed and use editable unary indicators.
 // Their polarity is data, not part of the contraction-plan shape.
 function template(g,from,E,path,T,independent=false){
  const base=E.map(e=>({v:e.v,mask:1})),p=form(g,from,base,path,T,independent);
  const s=relation({...p.cnf,clauses:p.cnf.clauses.slice(E.length)},T,independent);
  const observed=p.cnf.clauses.slice(0,E.length).map(c=>{T.tick();if(c.length!==1)throw Error("closure");return Math.abs(c[0])-1});
  s.factors.unshift(...observed.map(v=>({scope:[v],cells:["1","1"]})));if(s.factors.length>4096)throw Error("factor-cap");
  return {p,s,observed};
 }
 function instantiate(t,E,T){
  T.tick(E.length);
  const s={...t.s,factors:[...E.map((e,i)=>({scope:[t.observed[i]],cells:e.mask===1?["1",null]:[null,"1"]})),...t.s.factors.slice(E.length)]};
  const cnf={...t.p.cnf,clauses:[...E.map((e,i)=>[(e.mask===2?1:-1)*(t.observed[i]+1)]),...t.p.cnf.clauses.slice(E.length)]};
  return {s,cnf};
 }
 function openPrepared(g,{verification=4000000,cells=65536,maxTemplates=16}={}){
  if(!Number.isInteger(maxTemplates)||maxTemplates<0||maxTemplates>64||!Number.isInteger(cells)||cells<1||cells>65536)throw Error("config");
  g=copy(g);const q=N.qualifyGraph(g,{verification});if(q.status!=="exact")return {status:"UNKNOWN",reason:q.reason,verificationWork:q.work};
  const paths=new Map(),cache=new Map();
  function query(from,E,{work=600000,verification=1200000}={}){
   if(!intention(g,from,E))throw Error("intention");E=copy(E).sort((a,b)=>a.v-b.v);
   const T=meter(work),V=meter(verification),attempts=[];let t,formation=0,prepared=0,admission=0,hit=false,path;
   function metrics(){return {producer:T.work,verification:V.work,formation,prepared,admission,hit,attempts:copy(attempts)}}
   try{
    path=paths.get(from);if(!path){path=route(g,q.adjacency,from,T);if(path===null)return {status:"UNKNOWN",reason:"no-path",metrics:metrics()};paths.set(from,path)}
    T.tick(E.length+1);const key=JSON.stringify([from,E.map(e=>e.v),cells]);t=cache.get(key);hit=!!t;
    if(!t){
     const a=template(g,from,E,path,T);formation=T.work;t={...a,mode:"dense"};
     // Bound planning before trying the alternate native route. Scope-only
     // width refusal is persistent for this deterministic planning policy.
     const p=P.prepare(t.s,[],{work:Math.floor(T.left()/8),cells});T.tick(p.work);prepared=p.work;
     attempts.push({mode:"prepare",status:p.status,reason:p.reason??null,producer:p.work,verification:0});
     if(p.status==="prepared"){
      const allowance=Math.floor(V.left()/4);
      try{const handle=P.open(t.s,p.plan,{verification:allowance});V.tick(handle.admissionWork);admission=handle.admissionWork;t.mode="prepared";t.plan=p.plan;t.handle=handle}
      catch(e){if(e.message!=="invalid-plan")throw e;V.tick(allowance);admission=allowance;attempts.push({mode:"admission",status:"UNKNOWN",verification:allowance})}
     }
     // Cache successful plans or a structural width refusal, not a
     // transient budget/admission failure.
     if(cache.size<maxTemplates&&(t.mode==="prepared"||p.reason==="width"))cache.set(key,t)
    }
    const a=instantiate(t,E,T);
    if(t.mode==="prepared"){
     const z=t.handle.query(a.s,"count",{work:Math.floor(T.left()*0.75)});T.tick(z.work);
     attempts.push({mode:"prepared",status:z.status,producer:z.work,verification:0});
     if(z.status==="exact")return {status:"exact",version:"DGN-024-query-v1",from,assumptions:E,path:path.slice(),scale:t.p.scale,mode:"prepared",plan:copy(t.plan),receipt:z,count:String(BigInt(t.p.scale)*BigInt(z.values[0])),metrics:{...metrics(),computed:z.computed,reused:z.reused,peak:z.peak}};
    }
    const d=D.solve(a.cnf,{work:T.left(),verification:V.left()});T.tick(d.metrics?.work??0);V.tick(d.verificationWork??0);attempts.push({mode:"dense",status:d.status,producer:d.metrics?.work??0,verification:d.verificationWork??0});
    if(d.status==="exact")return {status:"exact",version:"DGN-024-query-v1",from,assumptions:E,path:path.slice(),scale:t.p.scale,mode:"dense",receipt:d,count:String(BigInt(t.p.scale)*BigInt(d.count)),metrics:metrics()};
    return {status:"UNKNOWN",reason:d.reason??"dense-refused",metrics:metrics()};
   }catch(e){if(["budget","factor-cap","closure"].includes(e.message))return {status:"UNKNOWN",reason:e.message,metrics:metrics()};throw e}
  }
  return {status:"admitted",verificationWork:q.work,query,size:()=>cache.size};
 }
 function verifyPrepared(g,Q,{verification=12000000,cells=65536,telemetry=null}={}){
  let T;try{T=meter(verification);if(!Array.isArray(Q)||Q.length>4096)return false;const a=N.qualifyGraph(g,{verification:T.left()});T.tick(a.work);if(a.status!=="exact")return false;
   for(const q of Q){T.tick();if(q?.status!=="exact"||q.version!=="DGN-024-query-v1"||!intention(g,q.from,q.assumptions)||!Array.isArray(q.path)||q.path.length>=g.sources.length||!same(q.assumptions,q.assumptions.slice().sort((a,b)=>a.v-b.v)))return false;
    const t=template(g,q.from,q.assumptions,q.path,T,true),b=instantiate(t,q.assumptions,T);if(t.p.scale!==q.scale)return false;
    const v={work:0};let ok,value;
    if(q.mode==="prepared"){if(q.plan?.cells!==cells||q.plan?.boundary?.length!==0||q.receipt?.goal!=="count")return false;ok=P.verifyObservation(b.s,q.plan,q.receipt,T.left(),v);value=q.receipt?.values?.[0]}
    else if(q.mode==="dense"){ok=D.verify(b.cnf,q.receipt,T.left(),v);value=q.receipt?.count}else return false;
    T.tick(v.work);if(!ok||q.count!==String(BigInt(t.p.scale)*BigInt(value)))return false;
   }return true;
  }catch{return false}finally{if(telemetry&&T)telemetry.work=T.work}
 }

return {open,verify,openPrepared,verifyPrepared};
}
module.exports=makeSymbolic(require('./heterogeneous_network.js'),require('../../adaptive-interpreter/src/relations.js'),require('../../adaptive-interpreter/src/prepared.js'),require('../../adaptive-interpreter/src/dense_count.js'));
