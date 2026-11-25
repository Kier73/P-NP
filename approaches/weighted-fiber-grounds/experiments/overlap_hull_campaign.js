"use strict";
function campaign(O,N,D,L){
const ok=(b,m)=>{if(!b)throw Error(m)};let seed=0x65e51d9b;function next(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function brute(s){let c=0;for(let x=0;x<2**s.n;x++)if(s.clauses.every(q=>q.some(l=>((x>>(Math.abs(l)-1))&1)===Number(l>0))))c++;return String(c)}
let small=0;for(let j=0;j<72;j++){let n=1+next(8),clauses=Array.from({length:next(17)},()=>Array.from({length:next(5)},()=>{let v=1+next(n);return next(2)?v:-v})),s={kind:"cnf",n,clauses},r=O.run(s);ok(r.status==="exact"&&r.count===brute(s)&&O.verify(s,r),"oracle "+j);small++}
function graph(n,odd){
 let edges=Array.from({length:n},(_,i)=>[i,(i+1)%n]),p;do{p=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=next(i+1);[p[i],p[j]]=[p[j],p[i]]}}while(p.some((u,i)=>i%2===0&&[1,n-1].includes(Math.abs(u-p[i+1]))));
 for(let i=0;i<n;i+=2)edges.push([p[i],p[i+1]]);
 let inc=Array.from({length:n},()=>[]);edges.forEach(([u,v],i)=>{inc[u].push(i+1);inc[v].push(i+1)});
 const plant=Array.from({length:edges.length},()=>next(2)),clauses=[],rhs=[],forbidden=[];
 for(let i=0;i<n;i++){
  const v=inc[i],at=v.reduce((a,e,j)=>a|(plant[e-1]<<j),0),t=edges.length+i+1,b=v.reduce((a,e)=>a^plant[e-1],0)^(odd&&i===0?1:0);rhs.push(b);
  const parity=x=>(x&1)^((x>>1)&1)^((x>>2)&1);
  let allowed=[],bad=[];for(let x=0;x<8;x++)if(parity(x)!==b)bad.push(x);else if(x!==at)allowed.push(x);
  let f=allowed[next(allowed.length)];forbidden.push(f);
  const clause=x=>v.map((e,j)=>(x>>j)&1?-e:e);
  // Neither exact-scope group entails parity. Their conjunction does.
  for(const x of bad.slice(0,2))clauses.push([...clause(x),t],[...clause(x),-t]);
  for(const x of [...bad.slice(2),f])clauses.push(clause(x));
  clauses.push([t,v[0]]);
 }
 return {s:{kind:"cnf",n:edges.length+n,clauses},edges,inc,rhs,forbidden,vertices:n};
}
function oracle(g){const n=g.vertices,m=g.edges.length,d=m-(n-1);let count=0n;for(let x=0;x<2**d;x++){let a=Array(m).fill(0),b=g.rhs.slice();for(let e=n-1;e<m;e++){let z=(x>>(e-(n-1)))&1;a[e]=z;const [u,v]=g.edges[e];b[u]^=z;b[v]^=z}
 for(let v=n-1;v>0;v--){a[v-1]=b[v];b[v-1]^=b[v]}if(b[0])continue;
 if(g.inc.every((es,i)=>es.reduce((z,e,j)=>z|(a[e-1]<<j),0)!==g.forbidden[i])){let exponent=g.inc.filter(es=>a[es[0]-1]===1).length;count+=1n<<BigInt(exponent)}
 }return String(count)}
const work=600000,verification=1200000;
function summarize(r){return {status:r.status,count:r.count??null,...r.metrics}}
let rows=[];for(const [n,odd] of [[8,false],[12,false],[16,false],[20,false],[32,true],[64,true],[128,true]]){
 let g=graph(n,odd),s=g.s,expected=odd?"0":oracle(g),a=O.run(s,{work,verification}),b=N.run(s,{work,verification}),d=D.solve(s,{work,verification}),l=L.solve(s,{work,width:4});
 for(const [r,check] of [[a,O.verify],[b,N.verify]])if(r.status==="exact")ok(r.count===expected&&check(s,r,{verification}),"ground");
 if(d.status==="exact")ok(d.count===expected&&D.verify(s,d,verification),"dense");
 if(l.status==="proved-unsat")ok(expected==="0"&&L.verify(s,l,verification),"proof");
 ok(odd?a.status==="exact"&&a.count==="0":true,"odd");
 rows.push({vertices:n,variables:s.n,clauses:s.clauses.length,odd,expected,overlap:summarize(a),sameScope:summarize(b),dense:{status:d.status,count:d.count??null,producer:d.metrics?.work??0,verification:d.verificationWork??0},affineProof:{status:l.status,producer:l.metrics.work,verification:null}});
}
let s=graph(8,true).s,r=O.run(s);ok(r.extra.length>0&&r.status==="exact","extra fixture");let tamper=0;for(const edit of [q=>q.extra[0].rows[0].rhs^=1,q=>q.extra[0].scope.pop(),q=>q.extra[0].ids.push(999999),q=>q.extra=[],q=>q.count="1"]){let q=JSON.parse(JSON.stringify(r));edit(q);ok(!O.verify(s,q),"tamper");tamper++}
ok(O.run(s,{work:0}).status==="UNKNOWN","budget");ok(!O.verify(s,r,{verification:0}),"verify");
return {study:"DGN-012",small,tamperRejected:tamper,budgetControls:2,workCap:work,verificationCap:verification,rows};
}
const N=require('../src/affine_hull_ground.js');
console.log(JSON.stringify(campaign(N.overlap,N,require('../../adaptive-interpreter/src/dense_count.js'),require('../../adaptive-interpreter/src/affine_logic.js')),null,2));
