// SG-017: normalized common-growth relations and primitive Boolean contraction.
function makeMulti(D){
"use strict";
const ok=(x,m)=>{if(!x)throw Error(m)},abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a},mod=(x,m)=>(x%m+m)%m,same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const integer=x=>typeof x==="string"&&/^(0|-?[1-9][0-9]{0,39})$/.test(x),valid=s=>s&&Array.isArray(s.coeff)&&s.coeff.length>=4&&s.coeff.length<=12&&s.coeff.length%2===0&&Array.isArray(s.initial)&&s.initial.length===s.coeff.length&&[...s.coeff,...s.initial].every(integer),bind=s=>JSON.stringify({coeff:s.coeff,initial:s.initial});
function meter(limit){ok(Number.isSafeInteger(limit)&&limit>=0&&limit<=20000000,"budget");return {work:0,tick(n=1){if(this.work+n>limit)throw Error("work");this.work+=n}}}
function prime(p){if(!Number.isInteger(p)||p<2||p>31)return false;for(let j=2;j*j<=p;j++)if(p%j===0)return false;return true}
function data(s,P){
 if(!D.verify(s,P)||P.factors.length!==s.coeff.length/2||P.factors.some(f=>f.length!==3))return null;
 let A=BigInt(P.factors[0][0]),traces=P.factors.map(f=>-BigInt(f[1]));if(A<2n||P.factors.some(f=>BigInt(f[0])!==A)||new Set(traces).size!==traces.length||traces.some(a=>a*a>=4n*A))return null;
 let rows=traces.map((a,i)=>{let [x,y]=P.components[i].initial.map(BigInt),d=4n*A-a*a,N=(2n*y-a*x)**2n+d*x*x;return {d,N}}).filter(v=>v.N!==0n);
 if(!rows.length)return null;
 let G=rows.reduce((g,r)=>gcd(g,r.N),0n);return {A,G,rows:rows.map(r=>({d:r.d,n:r.N/G}))}
}
function factor(s,maxDet,maxTrace,M){let C=[...s.coeff.map(x=>-BigInt(x)),1n],d=C.length-1;let A=2n;while(A<=BigInt(maxDet)&&A**BigInt(d/2)!==C[0]){M.tick();A++}if(A>BigInt(maxDet))return null;
 let F=[],R=C.slice();for(let a=-maxTrace;a<=maxTrace;a++){if(BigInt(a*a)>=4n*A||R.length<3)continue;let q=R.slice(),h=Array(R.length-2).fill(0n);for(let j=q.length-1;j>=2;j--){M.tick();let c=q[j];h[j-2]=c;q[j-1]+=BigInt(a)*c;q[j-2]-=A*c}if(q[0]===0n&&q[1]===0n){F.push([String(A),String(-a),"1"]);R=h}}
 return R.length===1&&R[0]===1n?F:null
}
// State: (common norm scalar t, partial sum of coordinates, primitive flag).
// For each t contract component-local relations using an exact Boolean semiring.
function contract(rows,p,k,M,cap=4096){
 let m=p**k;if(m>cap)throw Error("width");let sq=Array(m).fill(0);for(let y=0;y<m;y++){M.tick();sq[y*y%m]|=y%p?2:1}
 let peak=1,compatible=[],layers=Array(rows.length).fill(0);
 for(let t=0;t<m;t++){let F=new Map([[0,1]]);for(let i=0;i<rows.length;i++){let {d,n}=rows[i],L=[];for(let x=0;x<m;x++){M.tick();let flags=sq[Number(mod(n*BigInt(t)-d*BigInt(x*x),BigInt(m)))];if(flags)L.push([x,x%p?2:flags])}
 let B=new Map();for(let [x,a] of F)for(let [y,b] of L){M.tick();let z=(x+y)%m,flags=(a&1&&b&1?1:0)|(a&2||b&2?2:0);B.set(z,(B.get(z)||0)|flags)}F=B;peak=Math.max(peak,F.size);layers[i]+=F.size;if(!F.size)break}
 if((F.get(0)||0)&2)compatible.push(t)}
 return {compatible,peak,layers}
}
// Independent checker eliminates in reverse order, using explicit Boolean
// states for the primitive bit and direct (x,y) local enumeration.
function replay(rows,p,k,expected,M){
 let m=p**k,mm=BigInt(m),compatible=[];
 let local=rows.map(({d,n})=>{let table=Array.from({length:m},()=>new Set()); // indexed by norm residue, encode x and primitive flag
 for(let x=0;x<m;x++)for(let y=0;y<m;y++){M.tick();let h=Number(mod(BigInt(y*y)+d*BigInt(x*x),mm)),flag=(x%p||y%p)?1:0;table[h].add(2*x+flag)}return {n,table}});
 for(let t=0;t<m;t++){let F=new Set([0]);for(let i=local.length-1;i>=0;i--){let {n,table}=local[i],B=new Set();for(let a of F)for(let b of table[Number(mod(n*BigInt(t),mm))]){M.tick();B.add(2*((Math.floor(a/2)+Math.floor(b/2))%m)+((a|b)&1))}F=B;if(!F.size)break}if(F.has(1))compatible.push(t)}
 return same(compatible,expected)
}
function verify(s,r,limit=10000000){try{let M=meter(limit);if(!valid(s)||r?.source!==bind(s)||r.status!=="proved-no-zero"||!r.proof)return false;let q=r.proof,V=data(s,q.decomposition);if(!V||!prime(q.prime)||!Number.isInteger(q.depth)||q.depth<1||q.depth>8||q.prime**q.depth>256||q.A!==String(V.A)||q.G!==String(V.G)||!same(q.rows,V.rows.map(x=>({d:String(x.d),n:String(x.n)})))||!Array.isArray(q.compatible)||q.compatible.length)return false;return replay(V.rows,q.prime,q.depth,[],M)
 }catch{return false}}
function solve(s,{work=3000000,verification=10000000,maxDet=64,maxTrace=16,moduli=[[2,1],[2,2],[2,3],[2,4],[2,5],[3,1],[3,2],[5,1],[5,2],[7,1],[11,1],[13,1],[17,1],[19,1],[23,1],[31,1]]}={}){
 ok(valid(s)&&Number.isInteger(maxDet)&&maxDet>=2&&maxDet<=256&&Number.isInteger(maxTrace)&&maxTrace>=1&&maxTrace<=64&&Array.isArray(moduli)&&moduli.length<=64&&moduli.every(x=>Array.isArray(x)&&prime(x[0])&&Number.isInteger(x[1])&&x[1]>=1&&x[1]<=8&&x[0]**x[1]<=256),"source");
 let M=meter(work),source=bind(s),attempts=[];try{let F=factor(s,maxDet,maxTrace,M);if(!F)return {source,status:"UNKNOWN",reason:"factor-search",work:M.work};let P=D.split(s,F,{work:work-M.work,verification});M.tick(P.work);if(P.status!=="exact")return {source,status:"UNKNOWN",reason:P.reason,work:M.work};let V=data(s,P);if(!V)return {source,status:"UNKNOWN",reason:"zero-source-or-factor",work:M.work};let base={decomposition:P,A:String(V.A),G:String(V.G),rows:V.rows.map(x=>({d:String(x.d),n:String(x.n)}))};
 for(let [p,k] of moduli){let z=contract(V.rows,p,k,M);attempts.push({prime:p,depth:k,...z});if(!z.compatible.length){let r={source,status:"proved-no-zero",proof:{...base,prime:p,depth:k,...z},attempts,metrics:{work:M.work}};return verify(s,r,verification)?r:{source,status:"UNKNOWN",reason:"verification-refused",work:M.work,attempts}}}
 return {source,status:"UNKNOWN",reason:"primitive-system-compatible",proof:base,attempts,work:M.work}
 }catch(e){if(["work","width"].includes(e.message))return {source,status:"UNKNOWN",reason:e.message,attempts,work:M.work};throw e}}
function decompose(s,{work=3000000,verification=10000000,maxDet=64,maxTrace=16}={}){ok(valid(s)&&Number.isInteger(maxDet)&&maxDet>=2&&maxDet<=256&&Number.isInteger(maxTrace)&&maxTrace>=1&&maxTrace<=64,"source");let M=meter(work);try{let F=factor(s,maxDet,maxTrace,M);if(!F)return {status:"UNKNOWN",reason:"factor-search",work:M.work};let p=D.split(s,F,{work:work-M.work,verification});return {status:p.status,reason:p.reason,decomposition:p.status==="exact"?p:null,work:M.work+p.work}}catch(e){if(e.message==="work")return {status:"UNKNOWN",reason:"work",work:M.work};throw e}}
return {decompose,solve,verify,contract:(rows,p,k,limit=3000000)=>contract(rows,p,k,meter(limit)),replay:(rows,p,k,expected,limit=10000000)=>replay(rows,p,k,expected,meter(limit))}
}
module.exports=makeMulti(require('./spectral_projectors.js'));
