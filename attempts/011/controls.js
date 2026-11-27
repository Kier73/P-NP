"use strict";
const {anticipate}=require("./anticipate.js");
const {closure,verifyClosure}=require("../010/closure.js");
const {corpus}=require("../006/algebra.js");
const old=require("../010/guided.js"),next=require("./guided.js");
function comparisons(){
 const rows=[];for(const x of corpus(5112826,30)){const a=old.guided(x.source),b=next.guided(x.source);if(a.status!==b.status||!next.verifyGuided(x.source,b)||(b.status==="SAT")!==!!x.count)throw Error("comparison");rows.push({t:x.t,count:x.count,old:a.work,new:b.work,oldProbe:a.c.work,newProbe:b.c.work,oldDerived:a.c.derived.length,newDerived:b.c.derived.length,metrics:b.c.metrics,terminal:b.terminal,nodes:b.r?.nodes??0});}
 const sums=rows.reduce((a,x)=>({old:a.old+x.old,new:a.new+x.new,oldProbe:a.oldProbe+x.oldProbe,newProbe:a.newProbe+x.newProbe,bypass:a.bypass+x.metrics.bypass,quiet:a.quiet+x.metrics.quiet,active:a.active+x.metrics.active,changed:a.changed+Number(x.newDerived!==x.oldDerived)}),{old:0,new:0,oldProbe:0,newProbe:0,bypass:0,quiet:0,active:0,changed:0});
 let seed=11112726;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;},stats={sources:0,same:0,oldWork:0,newWork:0,bypass:0,quiet:0,active:0,derived:0,negative:0,positive:0,unknown:0,tamper:0},fixtures=[];
 for(let t=0;t<180;t++){const n=5+rnd(7),clauses=[],m=12+rnd(25);for(let j=0;j<m;j++){const k=1+rnd(3),V=new Set();while(V.size<k)V.add(1+rnd(n));clauses.push([...V].map(v=>rnd(2)?v:-v));}const s={n,clauses},a=closure(s,{pairs:false,rounds:2}),b=anticipate(s);if(!verifyClosure(s,b)||a.status!==b.status||JSON.stringify(a.derived.map(d=>d.clause))!==JSON.stringify(b.derived.map(d=>d.clause)))throw Error("closure mismatch "+t);
 stats.sources++;stats.same++;stats.oldWork+=a.work;stats.newWork+=b.work;stats.bypass+=b.metrics.bypass;stats.quiet+=b.metrics.quiet;stats.active+=b.metrics.active;stats.derived+=b.derived.length;stats[b.status==="UNSAT"?"negative":b.status==="SAT"?"positive":"unknown"]++;
 if(b.status==="UNSAT"&&b.derived.length){const q=JSON.parse(JSON.stringify(b));q.derived[0].conflict=-1;if(verifyClosure(s,q))throw Error("tamper");stats.tamper++;}
 if(t<3)fixtures.push({s,a:{status:a.status,work:a.work},b:{status:b.status,work:b.work,metrics:b.metrics}});
 }
 const stress=[];for(const n of [32,64,128,384]){const w=Array.from({length:n},()=>rnd(2)),clauses=[];for(let j=0;j<Math.floor(4.3*n);j++){const V=new Set();while(V.size<3)V.add(1+rnd(n));const c=[...V].map(v=>rnd(2)?v:-v);if(!c.some(l=>w[Math.abs(l)-1]===Number(l>0)))c[0]=-c[0];clauses.push(c);}const s={n,clauses},a=old.guided(s),b=next.guided(s);if(b.status==="UNSAT"||b.status==="SAT"&&!next.verifyGuided(s,b))throw Error("planted");stress.push({n,m:clauses.length,old:a.status,new:b.status,oldWork:a.work,newWork:b.work,oldNodes:a.r?.nodes??0,newNodes:b.r?.nodes??0,bypass:b.c?.metrics.bypass??0});}
 return {sums,rows,stats,fixtures,stress};
}
module.exports={comparisons};
if(require.main===module)console.log(JSON.stringify(comparisons(),null,2));
