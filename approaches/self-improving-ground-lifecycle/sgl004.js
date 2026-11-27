"use strict";
function campaign(e){
"use strict";
const ok=(b,m)=>{if(!b)throw Error(m)},copy=x=>JSON.parse(JSON.stringify(x)),canon=c=>[...new Set(c)].sort((a,b)=>a-b),same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
const bit=l=>1n<<BigInt(Math.abs(l)-1),order=(a,b)=>a<b?-1:a>b?1:0;
function mul(a,b){const p=new Set();for(const x of a)for(const y of b){const m=x|y;if(p.has(m))p.delete(m);else p.add(m);}return [...p].sort(order);}
function poly(c){let p=[0n];for(const l of c){p=mul(p,l<0?[bit(l)]:[0n,bit(l)]);ok(p.length<=2048,"polynomial cap");}return p;}
function compile(s,program,a,b){
 const rows=[];let products=0;
 for(let i=0;i<program.length;i++){
  const n=program[i],relation=poly(n.c).map(String),terms=[];
  if(n.op==="source"){ok(s.clauses[n.i]&&same(s.clauses[n.i],n.c),"source row");rows.push({clause:n.c,relation,source:n.i});continue;}
  if(n.op==="resolve"){
   const L=program[n.left],R=program[n.right],p=n.pivot;
   ok(n.left<i&&n.right<i&&L.c.includes(-p)&&R.c.includes(p)&&same(n.c,[...L.c.filter(x=>x!==-p),...R.c.filter(x=>x!==p)]),"resolution");
   for(const m of poly(R.c.filter(x=>x!==p)))terms.push([n.left,String(m)]);
   for(const m of poly(L.c.filter(x=>x!==-p)))terms.push([n.right,String(m)]);
  }else if(n.op==="weaken"){
   const P=program[n.parent];ok(n.parent<i&&P.c.every(l=>n.c.includes(l)),"weakening");
   for(const m of poly(n.c.filter(x=>!P.c.includes(x))))terms.push([n.parent,String(m)]);
  }else throw Error("operation");
  ok(terms.length<=4096,"certificate cap");products+=terms.reduce((k,[j])=>k+rows[j].relation.length,0);rows.push({clause:n.c,relation,terms});
 }
 ok(same(rows.at(-1).clause,[-a,b]),"target");return {rows,products};
}
// Independent expansion and occurrence parity, not compiler multiplication.
function verify(s,a,b,cert){
 try{
  if(!cert||!Array.isArray(cert.rows)||!cert.rows.length||cert.rows.length>4096||s.n>128)return false;
  const p=c=>{
   if(!Array.isArray(c)||c.some(l=>!Number.isInteger(l)||!l||Math.abs(l)>s.n)||new Set(c).size!==c.length||c.some(l=>c.includes(-l)))throw Error("clause");
   const pos=c.filter(l=>l>0),neg=c.filter(l=>l<0);if(pos.length>11)throw Error("cap");
   let base=0n;for(const l of neg)base|=1n<<BigInt(-l-1);
   const values=[];for(let j=0;j<2**pos.length;j++){let m=base;for(let k=0;k<pos.length;k++)if(j&(1<<k))m|=1n<<BigInt(pos[k]-1);values.push(m);}
   return values.sort(order).map(String);
  };
  let visits=0;
  for(let i=0;i<cert.rows.length;i++){
   const r=cert.rows[i];if(JSON.stringify(r.relation)!==JSON.stringify(p(r.clause)))return false;
   if(Object.hasOwn(r,"source")){if(!Number.isInteger(r.source)||r.source<0||r.source>=s.clauses.length||!same(r.clause,s.clauses[r.source])||Object.hasOwn(r,"terms"))return false;continue;}
   if(!Array.isArray(r.terms)||!r.terms.length||r.terms.length>4096)return false;
   const parity=new Map();const add=m=>{const k=String(m);parity.set(k,(parity.get(k)||0)+1);};
   for(const m of r.relation)add(m);
   for(const [j,m] of r.terms){if(!Number.isInteger(j)||j<0||j>=i||typeof m!=="string"||!/^(0|[1-9][0-9]*)$/.test(m)||BigInt(m)>=1n<<BigInt(s.n))return false;for(const t of cert.rows[j].relation){if(++visits>16000000)return false;add(BigInt(t)|BigInt(m));}}
   if([...parity.values()].some(n=>n%2))return false;
  }
  return same(cert.rows.at(-1).clause,[-a,b]);
 }catch{return false;}
}
function shifted(t,seed){
 let x=seed>>>0;const next=()=>x=(Math.imul(x,1664525)+1013904223)>>>0,n=24,p=Array.from({length:n},(_,i)=>i+1);
 for(let i=n-1;i;i--){const j=next()%(i+1);[p[i],p[j]]=[p[j],p[i]];}
 const map=p.slice(0,t.source.n).map(v=>(next()>>>15)&1?v:-v),l=z=>Math.sign(z)*map[Math.abs(z)-1];
 const rows=t.source.clauses.map((c,i)=>({c:canon(c.map(l)),old:i}));for(const v of p.slice(t.source.n))rows.push({c:[v],old:-1});
 for(let i=rows.length-1;i;i--){const j=next()%(i+1);[rows[i],rows[j]]=[rows[j],rows[i]];}
 const s={kind:"cnf",n,clauses:rows.map(r=>r.c)},ids=new Map(rows.map((r,i)=>[r.old,i]));
 const program=t.program.map(q=>{const r={...q,c:canon(q.c.map(l))};if(q.op==="source")r.i=ids.get(q.i);if(q.op==="resolve")r.pivot=l(q.pivot);return r;});
 return {s,a:l(t.a),b:l(t.b),program};
}
const fixtures=[],totals={sources:0,nodes:0,derived:0,productVisits:0,controls:0,truthStates:0,zeroMultiplierDeletions:0};
for(const t of e.training)for(const seed of [0,181,507,983,2027]){
 const f=seed?shifted(t,seed):{s:t.source,a:t.a,b:t.b,program:t.program},cert=compile(f.s,f.program,f.a,f.b);
 ok(verify(f.s,f.a,f.b,cert),"independent algebra");
 // Identify a nonzero proof contribution by parity, not by presumed syntax.
 let rejected=false;
 for(let i=0;i<cert.rows.length&&!rejected;i++)if(cert.rows[i].terms)for(let j=0;j<cert.rows[i].terms.length&&!rejected;j++){
  const bad=copy(cert);bad.rows[i].terms.splice(j,1);
  if(!verify(f.s,f.a,f.b,bad))rejected=true;else totals.zeroMultiplierDeletions++;
 }
 ok(rejected,"missing meaningful term");
 const changed=copy(f.s),root=cert.rows.find(r=>Object.hasOwn(r,"source"));changed.clauses[root.source]=[f.a];ok(!verify(changed,f.a,f.b,cert),"changed original row");
 ok(!verify(f.s,f.b,f.a,cert),"changed intention");
 if(!seed)for(let z=0;z<2**f.s.n;z++){const val=l=>Boolean(z&(1<<(Math.abs(l)-1)))===(l>0);if(f.s.clauses.every(c=>c.some(val)))ok(!val(f.a)||val(f.b),"truth oracle");totals.truthStates++;}
 totals.sources++;totals.nodes+=cert.rows.length;totals.derived+=cert.rows.filter(r=>r.terms).length;totals.productVisits+=cert.products;totals.controls+=3;fixtures.push({kind:t.kind,seed,source:f.s,a:f.a,b:f.b,certificate:cert});
}
const S={kind:"cnf",n:3,clauses:[[-1,2],[-3]]},P=[{op:"source",i:0,c:[-1,2]},{op:"weaken",parent:0,c:[-1,2,3]},{op:"source",i:1,c:[-3]},{op:"resolve",left:1,right:2,pivot:-3,c:[-1,2]}];
const cert=compile(S,P,1,2);ok(verify(S,1,2,cert),"weakening control");fixtures.push({kind:"weakening",seed:0,source:S,a:1,b:2,certificate:cert});totals.sources++;totals.nodes+=cert.rows.length;totals.derived+=2;totals.productVisits+=cert.products;
return {version:"SGL-004",totals,fixtures};
}
module.exports=campaign;
if(require.main===module)console.log(JSON.stringify(campaign(require("./sgl003-evidence.json")),null,2));
