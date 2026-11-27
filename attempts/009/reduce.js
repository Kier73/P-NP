"use strict";
function reduce(s,{cap=3000000,width=5,mode="mixed"}={}){
 if(!Number.isSafeInteger(s.n)||s.n<0||!Array.isArray(s.clauses)||s.clauses.some(c=>!Array.isArray(c)||c.some(l=>!Number.isSafeInteger(l)||!l||Math.abs(l)>s.n)))throw Error("source");
 if(!Number.isSafeInteger(cap)||cap<0||!Number.isInteger(width)||width<2||width>12||!["mixed","all","pure","budget"].includes(mode))throw Error("options");
 let work=0,units=0,pures=0,joins=0;const tick=(k=1)=>{if(work+k>cap)throw Error("work");work+=k;};
 const clean=c=>[...new Set(c)].sort((a,b)=>a-b),taut=c=>c.some(l=>c.includes(-l)),F=new Map(),O=new Map(),trace=[],queue=[],retired=new Set();
 let next=0,empty=false;
 function add(c){let id=next++;F.set(id,c);if(!c.length)empty=true;for(const l of c){tick();if(!O.has(l))O.set(l,new Set());O.get(l).add(id);queue.push(Math.abs(l));}}
 function remove(id){for(const l of F.get(id)){tick();O.get(l).delete(id);queue.push(Math.abs(l));}F.delete(id);}
 const result=(status,extra={})=>({status,work,mode,width,trace,metrics:{units,pures,joins},...extra});
 try{
 for(const c of s.clauses){tick(c.length+1);const a=clean(c);if(!taut(a))add(a);}
 for(let v=1;v<=s.n;v++){tick();queue.push(v);}
 for(let i=0;i<queue.length&&!empty;i++){
  tick();const v=queue[i];if(retired.has(v))continue;const P=[...(O.get(v)||[])],N=[...(O.get(-v)||[])];tick(P.length+N.length);if(!P.length&&!N.length)continue;
  const pu=P.some(id=>F.get(id).length===1),nu=N.some(id=>F.get(id).length===1);
  if(pu||nu||!P.length||!N.length){
   const unit=pu||nu,b=pu?1:nu?0:Number(P.length>0);trace.push({kind:unit?"unit":"pure",v,b});if(unit)units++;else pures++;retired.add(v);
   for(const id of b?P:N)remove(id);for(const id of b?N:P){const c=F.get(id);remove(id);add(c.filter(x=>x!==(b?-v:v)));}continue;
  }
  if(mode==="pure"||mode!=="budget"&&(P.length!==1||N.length!==1)||mode==="mixed"&&P.concat(N).every(id=>F.get(id).length===2)||mode==="budget"&&(P.length*N.length>P.length+N.length||P.length*N.length>6))continue;
  const R=[];let valid=true;
  for(const a of P)for(const b of N){const A=F.get(a),B=F.get(b);tick(A.length+B.length+1);const c=clean(A.filter(l=>l!==v).concat(B.filter(l=>l!==-v)));if(taut(c))continue;if(c.length>width){valid=false;break;}R.push(c);}
  if(!valid)continue;trace.push({kind:"project",v});joins++;retired.add(v);for(const id of P.concat(N))remove(id);for(const c of R)add(c);
 }
 return empty?result("UNSAT"):result("REDUCED",{source:{n:s.n,clauses:[...F.values()]}});
 }catch(e){if(e.message!=="work")throw e;return result("UNKNOWN");}
}
function replay(s,r,withParents=false){
 try{
 if(!["REDUCED","UNSAT"].includes(r.status)||!Array.isArray(r.trace)||!Number.isInteger(r.width)||r.width<2||r.width>12)return false;
 const clean=c=>[...new Set(c)].sort((a,b)=>a-b),taut=c=>c.some(l=>c.includes(-l));let F=s.clauses.map(clean).filter(c=>!taut(c)),seen=new Set(),parents=[];
 for(const step of r.trace){const {kind,v,b}=step;if(!Number.isInteger(v)||v<1||v>s.n||seen.has(v))return false;seen.add(v);const P=F.filter(c=>c.includes(v)),N=F.filter(c=>c.includes(-v)),R=F.filter(c=>!c.includes(v)&&!c.includes(-v));if(!P.length&&!N.length)return false;parents.push({step,P,N});
 if(kind==="project"){if(!P.length||!N.length||P.length*N.length>6)return false;for(const a of P)for(const b of N){const c=clean(a.filter(l=>l!==v).concat(b.filter(l=>l!==-v)));if(!taut(c)){if(c.length>r.width)return false;R.push(c);}}}
 else if(kind==="unit"||kind==="pure"){if(b!==0&&b!==1)return false;const yes=b?P:N,no=b?N:P;if(kind==="unit"&&!yes.some(c=>c.length===1)||kind==="pure"&&no.length)return false;for(const c of no)R.push(c.filter(x=>x!==(b?-v:v)));}
 else return false;F=R;}
 if(r.status==="UNSAT")return F.some(c=>!c.length);
 const canon=cs=>cs.map(c=>JSON.stringify(c)).sort();if(r.source.n!==s.n||JSON.stringify(canon(F))!==JSON.stringify(canon(r.source.clauses)))return false;
 return withParents?parents:true;
 }catch{return false;}
}
function restore(s,r,w){
 const parents=replay(s,r,true);if(r.status!=="REDUCED"||!parents||!Array.isArray(w)||w.length!==s.n||!w.every(b=>b===0||b===1)||!r.source.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0))))return null;
 const a=w.slice();for(let i=parents.length-1;i>=0;i--){const {step:{v,kind,b},P,N}=parents[i];if(kind!=="project")a[v-1]=b;else{a[v-1]=0;if(!P.concat(N).every(c=>c.some(l=>a[Math.abs(l)-1]===Number(l>0))))a[v-1]=1;}}
 return s.clauses.every(c=>c.some(l=>a[Math.abs(l)-1]===Number(l>0)))?a:null;
}
module.exports={reduce,replay,restore};
