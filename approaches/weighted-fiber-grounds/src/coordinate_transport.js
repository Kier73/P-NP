// DGN-008: certified signed coordinate transport and model-preserving normalization.
function makeTransport(){
"use strict";
const cmp=(a,b)=>a<b?-1:a>b?1:0,sort=a=>[...new Set(a)].sort((a,b)=>a-b);
function normalize(cs,T){
 const uniq=new Map();for(const c of cs){T.tick(c.length+1);const q=sort(c),S=new Set(q);if(q.some(l=>S.has(-l)))continue;uniq.set(JSON.stringify(q),q)}
 const ordered=[...uniq.values()].sort((a,b)=>a.length-b.length||cmp(JSON.stringify(a),JSON.stringify(b))),kept=[];
 for(const q of ordered){const S=new Set(q);let covered=false;for(const p of kept){T.tick(p.length+1);if(p.every(l=>S.has(l))){covered=true;break}}if(!covered)kept.push(q)}
 return kept.sort((a,b)=>cmp(JSON.stringify(a),JSON.stringify(b)));
}
function transform(l,map,T){
 const n=l.source.n,k=l.k;if(!Array.isArray(map)||map.length!==n)throw Error("map");
 const used=new Set();for(let i=0;i<n;i++){T.tick();let v=map[i];if(!Number.isInteger(v)||!v||Math.abs(v)>n||used.has(Math.abs(v))||(i<k)!==(Math.abs(v)<=k))throw Error("map");used.add(Math.abs(v))}
 const cs=l.source.clauses.map(c=>{T.tick(c.length+1);return c.map(x=>Math.sign(x)*map[Math.abs(x)-1])});
 return {...l,source:{kind:"cnf",n,clauses:normalize(cs,T)},map:map.slice()};
}
function choose(l,T,{cap=32}={}){
 const n=l.source.n,k=l.k,cs=normalize(l.source.clauses,T);
 const p=Array.from({length:n},()=>Array(13).fill(0)),m=Array.from({length:n},()=>Array(13).fill(0));
 for(const c of cs)for(const x of c){T.tick();(x>0?p:m)[Math.abs(x)-1][c.length]++}
 const groups=new Map();
 for(let i=0;i<n;i++){T.tick();let a=JSON.stringify(p[i]),b=JSON.stringify(m[i]),order=cmp(a,b),sig=JSON.stringify([i<k?0:1,order<=0?a:b,order<=0?b:a]);if(!groups.has(sig))groups.set(sig,[]);groups.get(sig).push({i,sign:order<=0?1:-1,balanced:order===0})}
 const blocks=[...groups].sort((a,b)=>cmp(a[0],b[0])).map(x=>x[1]),map=Array(n);let at=1,best=null,bestKey=null,visits=0;
 const slots=blocks.map(g=>{let first=at;at+=g.length;return {g,first}}),normalized={...l,source:{...l.source,clauses:cs}};
 function finish(){let z=transform(normalized,map,T),key=JSON.stringify(z.source);visits++;if(bestKey===null||cmp(key,bestKey)<0){best=z;bestKey=key}}
 function block(b){if(visits>=cap)return;if(b===slots.length){finish();return}const {g,first}=slots[b],used=new Set();
  function place(j){if(visits>=cap)return;if(j===g.length){block(b+1);return}for(let i=0;i<g.length&&visits<cap;i++)if(!used.has(i)){T.tick();used.add(i);let x=g[i];for(const sign of x.balanced?[1,-1]:[x.sign]){map[x.i]=sign*(first+j);place(j+1);if(visits>=cap)break}used.delete(i)}}
  place(0);
 }
 block(0);if(!best)throw Error("budget");return best;
}
function check(l,map,T){return transform(l,map,T)}
function pull(weights,map,k,T){
 const out=[];for(let x=0;x<2**k;x++){let y=0;for(let j=0;j<k;j++){T.tick();let v=map[j],b=((x>>j)&1)^(v<0?1:0);y|=b<<(Math.abs(v)-1)}T.tick();out.push(weights[y])}return out;
}
function validMap(a){return Array.isArray(a)&&new Set(a.map(Math.abs)).size===a.length&&a.every(x=>Number.isInteger(x)&&x!==0&&Math.abs(x)<=a.length)}
function compose(a,b){if(!validMap(a)||!validMap(b)||a.length!==b.length)throw Error("map");return a.map(v=>Math.sign(v)*b[Math.abs(v)-1])}
function inverse(a){if(!validMap(a))throw Error("map");const z=Array(a.length);a.forEach((v,i)=>z[Math.abs(v)-1]=Math.sign(v)*(i+1));return z}
return {choose,check,pull,compose,inverse};
}
const transport=makeTransport();
module.exports=require('./persistent_regions.js').withTransport(transport);
module.exports.transport=transport;
