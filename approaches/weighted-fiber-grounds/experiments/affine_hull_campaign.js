"use strict";
function campaign(N,M,D,L){
const ok=(b,m)=>{if(!b)throw Error(m)};let seed=0x3ab9c1d5;function next(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function brute(s){let count=0;for(let x=0;x<2**s.n;x++)if(s.clauses.every(c=>c.some(l=>((x>>(Math.abs(l)-1))&1)===Number(l>0))))count++;return String(count)}
let small=0;for(let j=0;j<100;j++){let n=1+next(9),clauses=Array.from({length:next(20)},()=>Array.from({length:next(5)},()=>{let v=1+next(n);return next(2)?v:-v})),s={kind:"cnf",n,clauses},r=N.run(s);ok(r.status==="exact"&&r.count===brute(s)&&N.verify(s,r),"oracle "+j);small++}
function graph(n,odd){
 // Cycle and randomized perfect matching with no parallel edges. No expansion claim.
 let edges=Array.from({length:n},(_,i)=>[i,(i+1)%n]),p;do{p=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=next(i+1);[p[i],p[j]]=[p[j],p[i]]}}while(p.some((u,i)=>i%2===0&&[1,n-1].includes(Math.abs(u-p[i+1]))));
 for(let i=0;i<n;i+=2)edges.push([p[i],p[i+1]]);
 let inc=Array.from({length:n},()=>[]);edges.forEach(([u,v],i)=>{inc[u].push(i+1);inc[v].push(i+1)});
 const plant=Array.from({length:edges.length},()=>next(2)),clauses=[],rhs=[],forbidden=[];
 for(let i=0;i<n;i++){const v=inc[i],at=v.reduce((a,e,j)=>a|(plant[e-1]<<j),0);let b=v.reduce((a,e)=>a^plant[e-1],0)^(odd&&i===0?1:0);rhs.push(b);
  let allowed=[];for(let x=0;x<8;x++){let parity=(x&1)^((x>>1)&1)^((x>>2)&1);if(parity===b&&x!==at)allowed.push(x)}let f=allowed[next(allowed.length)];forbidden.push(f);
  for(let x=0;x<8;x++)if(((x&1)^((x>>1)&1)^((x>>2)&1))!==b||x===f)clauses.push(v.map((e,j)=>(x>>j)&1?-e:e));
 }
 return {s:{kind:"cnf",n:edges.length,clauses},edges,inc,rhs,forbidden,vertices:n};
}
// Independent cycle-space oracle: choose all non-tree edge values, then
// determine the n-1 path tree edges by leaf elimination.
function oracle(g){const n=g.vertices,m=g.s.n,d=m-(n-1);let count=0;for(let x=0;x<2**d;x++){let a=Array(m).fill(0),b=g.rhs.slice();for(let e=n-1;e<m;e++){let z=(x>>(e-(n-1)))&1;a[e]=z;const [u,v]=g.edges[e];b[u]^=z;b[v]^=z}
 for(let v=n-1;v>0;v--){a[v-1]=b[v];b[v-1]^=b[v]}if(b[0])continue;
 if(g.inc.every((es,i)=>es.reduce((z,e,j)=>z|(a[e-1]<<j),0)!==g.forbidden[i]))count++;
 }return String(count)}
const work=600000,verification=1200000;
function base(s,expected,mode){let r,p,v,valid;if(mode==="mixed"){r=M.run(s,"count",{work,verification});p=r.attempts.reduce((a,b)=>a+b.work,0);v=r.attempts.reduce((a,b)=>a+(b.verificationWork??0),0);valid=()=>M.verify(s,"count",r,verification)}
 else if(mode==="dense"){r=D.solve(s,{work,verification});p=r.metrics?.work??0;v=r.verificationWork??0;valid=()=>D.verify(s,r,verification)}
 else{r=L.solve(s,{work,width:3});p=r.metrics.work;v=null;valid=()=>L.verify(s,r,verification)}
 let exact=mode==="affine-proof"?r.status==="proved-unsat":r.status==="exact",count=exact?(mode==="affine-proof"?"0":r.count??r.value):null;if(exact){ok(valid(),"baseline");if(expected!==null)ok(count===expected,"baseline count")}
 return {status:r.status,count,producer:p,verification:v};
}
let rows=[];for(const [n,odd] of [[12,false],[20,false],[28,false],[32,true],[64,true],[128,true],[256,true]]){
 const g=graph(n,odd),s=g.s,expected=odd?"0":oracle(g),r=N.run(s,{work,verification});if(r.status==="exact")ok(r.count===expected&&N.verify(s,r,{verification}),"graph");ok(odd?r.status==="exact":true,"contradiction");
 rows.push({vertices:n,variables:s.n,clauses:s.clauses.length,odd,expected,ground:{status:r.status,count:r.count??null,...r.metrics},mixed:base(s,expected,"mixed"),dense:base(s,expected,"dense"),affineProof:base(s,expected,"affine-proof")});
}
let random=[];for(const n of [28,36,44,52]){let clauses=[];for(let i=0;i<Math.floor(n*4.26);i++){let v=new Set();while(v.size<3)v.add(1+next(n));clauses.push([...v].map(x=>next(2)?x:-x))}const s={kind:"cnf",n,clauses},r=N.run(s,{work,verification}),ref=base(s,null,"dense");if(r.status==="exact"){ok(N.verify(s,r,{verification}),"random");if(ref.count!==null)ok(r.count===ref.count,"random agreement")}
 random.push({n,clauses:clauses.length,ground:{status:r.status,count:r.count??null,...r.metrics},dense:ref})}
const s=graph(12,true).s,r=N.run(s),clone=x=>JSON.parse(JSON.stringify(x));let tamper=0;
for(const edit of [q=>q.groups[0].ids.pop(),q=>q.groups[0].rows[0].rhs^=1,q=>q.groups[0].retain=false,q=>q.groups[0].empty=true,q=>q.groups.pop(),q=>q.count="1",q=>q.receipt.proof.chart.contradiction="0"]){let q=clone(r);edit(q);ok(!N.verify(s,q),"tamper");tamper++}
ok(N.run(s,{work:0}).status==="UNKNOWN","budget");ok(N.run(s,{verification:0}).status==="UNKNOWN","verify");ok(!N.verify(s,r,{verification:0}),"replay");
return {study:"DGN-011",small,tamperRejected:tamper,budgetControls:3,workCap:work,verificationCap:verification,rows,random};
}
console.log(JSON.stringify(campaign(require('../src/affine_hull_ground.js'),require('../../adaptive-interpreter/src/mixed.js'),require('../../adaptive-interpreter/src/dense_count.js'),require('../../adaptive-interpreter/src/affine_logic.js')),null,2));
