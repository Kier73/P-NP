"use strict";
function campaign(C,W,previous,evidence){
"use strict";
const ok=(p,m)=>{if(!p)throw Error(m)},copy=x=>JSON.parse(JSON.stringify(x)),weight=s=>s.n+s.clauses.reduce((a,c)=>a+c.length+1,0),key=s=>JSON.stringify(s);
const api=previous(C,W,true),templates=evidence.training.map(t=>t.template),training=evidence.totals.training;
const holds=(w,l)=>w[Math.abs(l)-1]===Number(l>0);
function verify(s,u,w){
 let work=1;if(!Array.isArray(w)||w.length!==s.n||!w.every(b=>b===0||b===1))return {ok:false,work};
 work+=s.n;for(const c of [...s.clauses,...u.map(l=>[l])]){work+=c.length+1;if(!c.some(l=>holds(w,l)))return {ok:false,work};}
 return {ok:true,work};
}
function partition(s,cut){
 let work=s.n;const par=Array.from({length:s.n+1},(_,i)=>i),skip=new Set(cut);
 function find(v){while(par[v]!==v){work++;par[v]=par[par[v]];v=par[v];}return v;}
 function union(a,b){work++;a=find(a);b=find(b);if(a!==b)par[b]=a;}
 for(const c of s.clauses){work+=c.length+1;const vs=c.map(Math.abs).filter(v=>!skip.has(v));for(let i=1;i<vs.length;i++)union(vs[0],vs[i]);}
 const by=new Map(),owner=new Map(),globals=[];
 for(let v=1;v<=s.n;v++){if(skip.has(v))continue;const r=find(v);if(!by.has(r))by.set(r,{vars:[],ids:[]});by.get(r).vars.push(v);}
 const factors=[...by.values()];for(let i=0;i<factors.length;i++)for(const v of factors[i].vars){owner.set(v,i);work++;}
 for(let i=0;i<s.clauses.length;i++){const c=s.clauses[i];work+=c.length+1;const v=c.find(l=>!skip.has(Math.abs(l)));if(v===undefined)globals.push(i);else factors[owner.get(Math.abs(v))].ids.push(i);}
 return {cut,factors,owner,globals,work};
}
function form(s){
 const initial=partition(s,[]),counts=new Map();let work=initial.work;
 for(const c of s.clauses)for(const v of new Set(c.map(Math.abs))){counts.set(v,(counts.get(v)||0)+1);work++;}
 const high=[...counts].sort((a,b)=>b[1]-a[1]||a[0]-b[0])[0],max=p=>Math.max(0,...p.factors.map(f=>f.vars.length));let p=initial;
 if(high&&max(initial)>12&&high[1]>=8){const t=partition(s,[high[0]]);work+=t.work;if(max(t)*2<max(initial))p=t;}
 return {...p,source:key(s),work,bound:max(p),before:max(initial)};
}
function project(s,p,mask){
 let work=0;const cv=new Map(p.cut.map((v,i)=>[v,(mask>>i)&1])),factors=[];
 const reduce=c=>{work+=c.length+1;if(c.some(l=>cv.get(Math.abs(l))===Number(l>0)))return null;return c.filter(l=>!cv.has(Math.abs(l)));};
 for(const i of p.globals){const c=reduce(s.clauses[i]);if(c!==null&&!c.length)return {factors:null,work};}
 for(const f of p.factors){const map=new Map(f.vars.map((v,i)=>[v,i+1])),clauses=[];work+=f.vars.length;
  for(const i of f.ids){const c=reduce(s.clauses[i]);if(c!==null){work+=c.length;clauses.push(c.map(l=>Math.sign(l)*map.get(Math.abs(l))));}}
  factors.push({vars:f.vars,map,source:{kind:"cnf",n:f.vars.length,clauses},cache:[]});
 }
 return {factors,work};
}
function local(f,u){
 const s={...f.source,clauses:[...f.source.clauses,...u.map(l=>[l])]},r=C.solve(s,{propagation:"watched"}),audit={};let work=weight(s)+(r.metrics?.work||0)+(r.verificationWork||0);
 if(r.status!=="exact")return {w:null,work};
 ok(r.decision==="SAT"?C.verify(s,r,10000000,audit):W.check(s,r.learned,20000000,audit),"local native audit");work+=audit.work||0;
 return {w:r.decision==="SAT"?r.witness:null,work};
}
function open(s,p,retain){
 const charts=[];let work=p.work;
 for(let mask=0;mask<2**p.cut.length;mask++){const z=project(s,p,mask);work+=z.work;charts.push(z.factors);}
 return {source:p.source,charts,retain,work,stats:{hits:0,solves:0,stored:0,evicted:0,attempts:0}};
}
function construct(s,p,h,u){
 let work=1;if(h.source!==key(s)||p.source!==h.source)return {w:null,work};work+=weight(s);
 if(u.some(l=>!Number.isInteger(l)||!l||Math.abs(l)>s.n))return {w:null,work};
 for(let mask=0;mask<h.charts.length;mask++){
  h.stats.attempts++;work++;const fs=h.charts[mask];if(!fs)continue;
  const A=new Map(p.cut.map((v,i)=>[v,(mask>>i)&1])),w=Array(s.n).fill(0),per=new Map();work+=s.n;
  for(const [v,b] of A)w[v-1]=b;
  let good=true;
  for(const l of u){work++;const v=Math.abs(l);if(A.has(v)){if(A.get(v)!==Number(l>0)){good=false;break;}}else{const i=p.owner.get(v);if(!per.has(i))per.set(i,[]);per.get(i).push(Math.sign(l)*fs[i].map.get(v));}}
  if(!good)continue;
  for(let i=0;i<fs.length;i++){
   const f=fs[i],units=per.get(i)||[];let found=null;
   if(h.retain)for(const c of f.cache){work+=1+units.length;if(units.every(l=>holds(c,l))){found=c;h.stats.hits++;break;}}
   if(!found){const r=local(f,units);work+=r.work;h.stats.solves++;if(!r.w){good=false;break;}found=r.w;
    if(h.retain){work+=found.length;f.cache.push(found);h.stats.stored++;if(f.cache.length>4){f.cache.shift();h.stats.evicted++;}}}
   for(let j=0;j<f.vars.length;j++){w[f.vars[j]-1]=found[j];work++;}
  }
  if(good){const v=verify(s,u,w);work+=v.work;ok(v.ok,"full witness admission");return {w,work};}
 }
 return {w:null,work};
}
function proof(s,idx,a,b){let work=0;for(const t of templates){const r=api.match(s,idx,a,b,t);work+=r.work;if(r.program){const v=api.verify(s,a,b,r.program);work+=v.work;ok(v.valid,"proof replay");return {yes:true,work};}}return {yes:false,work};}
function connected(f,seed){
 const s=copy(f.s),v=++s.n;
 for(let i=0;i<f.queries.length;i++){const {a,b}=f.queries[i],sign=((i>>2)+seed)%2?1:-1;s.clauses.push([-a,b,sign*v]);}
 return {s,queries:f.queries};
}
function run(seed,groups,kind,join){
 const f=api.fixture(seed,groups,kind,true),{s,queries}=join?connected(f,seed):f,idx=api.sourceIndex(s),p=form(s),h=open(s,p,true),fresh=open(s,p,false);
 let cold=0,old=idx.work,newer=idx.work+h.work,uncached=idx.work+fresh.work,positive=0,negative=0,unresolved=0,rejected=0,workWitness=0,workColdWitness=0;
 const traces=[];
 for(const {a,b,expected} of queries){
  const d=api.native(s,a,b);cold+=d.work;ok(d.r.decision===expected,"source oracle");
  const pr=proof(s,idx,a,b);old+=pr.work;newer+=pr.work;uncached+=pr.work;
  if(pr.yes){ok(expected==="UNSAT","negative transfer");negative++;continue;}
  old+=d.work;
  const r=construct(s,p,h,[a,-b]);newer+=r.work;workWitness+=r.work;
  const u=construct(s,p,fresh,[a,-b]);uncached+=u.work;workColdWitness+=u.work;
  ok(Boolean(r.w)===Boolean(u.w),"retention consistency");
  if(r.w){ok(expected==="SAT","positive source oracle");positive++;
   const bad=copy(r.w);bad[Math.abs(a)-1]=Number(a<0);ok(!verify(s,[a,-b],bad).ok,"forged witness");
   ok(!verify(s,[-a,-b],r.w).ok,"changed intention");
   const changed=copy(s);changed.clauses.push([-a]);ok(!verify(changed,[a,-b],r.w).ok,"changed source witness");rejected+=3;
  }else{const z=api.native(s,a,b);newer+=z.work;uncached+=z.work;ok(z.r.decision===expected,"native fallback");unresolved++;}
  traces.push({a,b,decision:expected,witness:r.w?1:0,retainedWork:r.work,uncachedWork:u.work});
 }
 const stats={...h.stats},uncachedStats={...fresh.stats};
 ok(!construct(s,p,h,[1,-1]).w,"contradictory assumptions");
 const changed=copy(s);changed.clauses.push([1]);ok(!construct(changed,p,h,[1]).w,"changed source binding");
 return {seed,kind,join,variables:s.n,clauses:s.clauses.length,groups,cut:p.cut,before:p.before,largestFactor:p.bound,factors:p.factors.length,formation:h.work,cold,old,newer,uncached,positive,negative,unresolved,rejected:rejected+2,workWitness,workColdWitness,retained:stats,uncachedStats,traces};
}
const rows=[run(3929,16,2,false),run(971,32,3,false),run(857,48,2,false),run(379,64,3,false),run(971,32,3,true),run(857,48,2,true)];
const totals={training};for(const k of ["groups","cold","old","newer","uncached","positive","negative","unresolved","rejected","formation","workWitness","workColdWitness"])totals[k]=rows.reduce((a,r)=>a+r[k],0);
totals.oldWithTraining=totals.old+training;totals.newWithTraining=totals.newer+training;totals.uncachedWithTraining=totals.uncached+training;
// Cross-chart incompatibility: each individual intention is feasible,
// but they require opposite values of a source-discovered shared selector.
const clash={kind:"cnf",n:17,clauses:[[-2,1],[-3,-1],...Array.from({length:14},(_,i)=>[i+4,i%2?1:-1])]};
const cp=form(clash),ch=open(clash,cp,true);
ok(cp.cut.length===1&&cp.cut[0]===1,"discover conflicting selector");
ok(construct(clash,cp,ch,[2]).w&&construct(clash,cp,ch,[3]).w,"individual charts feasible");
ok(!construct(clash,cp,ch,[2,3]).w,"incompatible charts must not coalesce");
const cf={...clash,clauses:[...clash.clauses,[2],[3]]},cr=C.solve(cf,{propagation:"watched"});
ok(cr.status==="exact"&&cr.decision==="UNSAT"&&W.check(cf,cr.learned),"independent clash refutation");
// Small unrestricted clauses, random signs, empty clauses and contradictory
// assumptions. Exhaustive original states are independent of decomposition.
let x=50517,exact=0,satControls=0,unsatControls=0,states=0;
const rng=()=>x=(Math.imul(x,1664525)+1013904223)>>>0;
for(let t=0;t<96;t++){
 const n=1+(rng()%8),clauses=[];
 for(let j=0;j<1+rng()%12;j++){
  const c=[];for(let k=0;k<rng()%5;k++){const v=1+rng()%n;c.push((rng()>>>12)&1?v:-v);}clauses.push(c);
 }
 const z={kind:"cnf",n,clauses},pp=form(z),hh=open(z,pp,true);
 for(let j=0;j<4;j++){
  const u=Array.from({length:j},()=>{const v=1+rng()%n;return (rng()>>>12)&1?v:-v;});let exists=false;
  for(let i=0;i<2**n;i++){const val=l=>Boolean(i&(1<<(Math.abs(l)-1)))===(l>0);states++;if(clauses.every(c=>c.some(val))&&u.every(val))exists=true;}
  const r=construct(z,pp,hh,u);ok(Boolean(r.w)===exists,"small exhaustive oracle");
  exact++;if(exists)satControls++;else unsatControls++;
 }
}
return {version:"SGL-005",rows,totals,controls:{incompatibleCharts:1,individualChartWitnesses:2,exhaustiveQueries:exact,sat:satControls,unsat:unsatControls,states}};
}
module.exports=campaign;
if(require.main===module)console.log(JSON.stringify(campaign(require("../adaptive-interpreter/src/conflict_ground.js"),require("../adaptive-interpreter/src/watched_refutation.js"),require("./sgl003.js"),require("./sgl003-evidence.json")),null,2));
