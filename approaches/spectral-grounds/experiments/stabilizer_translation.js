// SG-007: symplectic contraction, direct complex-integer oracle, symbolic routing.
const experiment = function experiment(){
const assert=(v,m)=>{if(!v)throw Error(m)},bit=i=>1n<<BigInt(i),par=x=>{let v=0;while(x){v^=1;x&=x-1n}return v};
function rref(rows,n){let a=rows.filter(x=>x!==0n).slice(),p=[],r=0;for(let j=0;j<n&&r<a.length;j++){let k=r;while(k<a.length&&!(a[k]&bit(j)))k++;if(k===a.length)continue;[a[k],a[r]]=[a[r],a[k]];for(let i=0;i<a.length;i++)if(i!==r&&(a[i]&bit(j)))a[i]^=a[r];p.push(j);r++}return {rows:a.slice(0,r),p}}
function kernel(rows,n){let R=rref(rows,n),P=new Set(R.p),B=[];for(let j=0;j<n;j++)if(!P.has(j)){let x=bit(j);for(let i=0;i<R.p.length;i++)if(R.rows[i]&bit(j))x|=bit(R.p[i]);B.push(x)}return B}
function apply(rows,x){return rows.reduce((y,r,i)=>y|(par(r&x)?bit(i):0n),0n)}
const rank=(rows,n)=>rref(rows,n).p.length;
function symp(a,b,n){let v=0;for(let i=0;i<n;i++){v^=Number(((a>>BigInt(2*i))&(b>>BigInt(2*i+1)))&1n);v^=Number(((a>>BigInt(2*i+1))&(b>>BigInt(2*i)))&1n)}return v}
function localRows(m,a,v){let r=[];for(let j=0;j<m;j++)for(let t=0;t<a;t++){let e=(v<m?v*m+j:j*m+v-m)*a+t;r.push(bit(2*e),bit(2*e+1))}return r}
function transform(rows,gates){let r=rows.slice();for(let [g,i,j] of gates){if(g==="H")[r[2*i],r[2*i+1]]=[r[2*i+1],r[2*i]];else if(g==="S")r[2*i+1]^=r[2*i];else{r[2*j]^=r[2*i];r[2*i+1]^=r[2*j+1]}}return r}
function symbolic(m,a,b,gates){let N=m*m*a,k=(m-1)*b,C=[],O=[],localDomains=[];for(let v=0;v<2*m;v++){let r=transform(localRows(m,a,v),gates[v]);for(let i=k;i<m*a;i++)C.push(r[2*i]);O.push(...r.slice(0,2*k));localDomains.push(2*m*a-(m*a-k))}
let K=kernel(C,2*N),Y=K.map(x=>apply(O,x)),out=rref(Y,4*m*k).rows;assert(out.length===2*m*k,"Lagrangian output dimension");for(let i=0;i<out.length;i++)for(let j=0;j<i;j++)assert(!symp(out[i],out[j],2*m*k),"not isotropic");
let plus=O.slice(0,2*m*k),plusRank=rank(K.map(x=>apply(plus,x)),2*m*k),kernelDim=K.length-plusRank;assert(K.length>=out.length,"projection rank");
return {N,k,K,out,plusRank,kernelDim,localDomains}}
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],nz=a=>a[0]!==0||a[1]!==0,eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
function matrix(n,k,gates){let M=[];for(let x=0;x<1<<n;x++){let v=Array.from({length:1<<n},(_,j)=>[+(j===x),0]);for(let [g,i,j] of gates){if(g==="H"){for(let z=0;z<v.length;z++)if(!(z>>i&1)){let w=z|1<<i,a=v[z],b=v[w];v[z]=add(a,b);v[w]=sub(a,b)}}else if(g==="S"){for(let z=0;z<v.length;z++)if(z>>i&1)v[z]=[-v[z][1],v[z][0]]}else{for(let z=0;z<v.length;z++)if((z>>i&1)&&!(z>>j&1)){let w=z|1<<j;[v[z],v[w]]=[v[w],v[z]]}}}M.push(v.slice(0,1<<k))}return M}
function direct(m,a,b,maps){let N=m*m*a,k=(m-1)*b,out=Array.from({length:1<<(2*m*k)},()=>[0,0]);for(let x=0;x<1<<N;x++){let cols=[];for(let v=0;v<2*m;v++){let loc=0;for(let j=0;j<m;j++)for(let t=0;t<a;t++){let e=(v<m?v*m+j:j*m+v-m)*a+t;loc|=(x>>e&1)<<(j*a+t)}cols.push(maps[v][loc].map((c,i)=>[i,c]).filter(([,c])=>nz(c)))}function rec(v,y,c){if(v===2*m){out[y]=add(out[y],c);return}for(let [z,w] of cols[v])rec(v+1,y|(z<<(v*k)),mul(c,w))}rec(0,0,[1,0])}return out}
function eigen(v,label){let x=0,z=0;for(let i=0;i<Math.log2(v.length);i++){if(label&bit(2*i))x|=1<<i;if(label&bit(2*i+1))z|=1<<i}return [[1,0],[-1,0],[0,1],[0,-1]].some(ph=>v.every((a,j)=>eq(mul(a,[par(BigInt(z&j))?-1:1,0]),mul(ph,v[j^x]))))}
let seed=47851;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
const random=[];let eigenChecks=0;
for(let [m,a,b,trials] of [[2,1,1,80],[2,2,1,30],[3,1,1,8]]){let nonzero=0,zero=0,maxH=0;for(let t=0;t<trials;t++){let n=m*a,g=Array.from({length:2*m},()=>Array.from({length:5},()=>{let i=rnd(n),j=rnd(n-1);if(j>=i)j++;return [["H","S","C"][rnd(3)],i,j]}));let S=symbolic(m,a,b,g),v=direct(m,a,b,g.map(x=>matrix(n,S.k,x)));if(!v.some(nz)){zero++;continue}nonzero++;maxH=Math.max(maxH,S.K.length);for(let y of S.out){assert(eigen(v,y),"predicted stabilizer not present");eigenChecks++}}
random.push({m,a,b,trials,nonzero,zero,maxCompatibleDimension:maxH})}
function route(m){let a=2*(m-1),b=m,N=m*m*a,k=(m-1)*b,uses=Array(m*m).fill(0),end=Array.from({length:2*m},()=>[]),mid=Array.from({length:2*m},()=>[]),paths=[],C=[],O=Array.from({length:2*m},()=>[]);
function alloc(u,v){let i=u<m?u:v,j=u<m?v-m:u-m,e=i*m+j,t=uses[e]++;assert(t<a,"capacity");return e*a+t}
for(let s=0;s<2;s++)for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)for(let l=0;l<m;l++){let u=s*m+i,v=s*m+j,w=(1-s)*m+l,p=alloc(u,w),q=alloc(v,w);end[u].push(p);end[v].push(q);mid[w].push([p,q]);paths.push({u,v,ui:end[u].length-1,vi:end[v].length-1,p,q});for(let h=0;h<2;h++)C.push(bit(2*p+h)^bit(2*q+h));}
assert(uses.every(x=>x===a)&&end.every(x=>x.length===k),"route coverage");
for(let v=0;v<2*m;v++)for(let p of end[v])O[v].push(bit(2*p),bit(2*p+1));let K=kernel(C,2*N),Y=K.map(x=>apply(O.flat(),x)),outRank=rank(Y,4*m*k);
assert(K.length===N&&outRank===2*m*k&&N===2*m*k,"rate equality");
for(let y of Y)for(let {u,v,ui,vi} of paths)for(let h=0;h<2;h++)assert(Boolean(y&bit(2*(u*k+ui)+h))===Boolean(y&bit(2*(v*k+vi)+h)),"target edge not preserved");
let denseControl=null;
if(m===2){const maps=Array.from({length:2*m},(_,v)=>{let local=[];for(let j=0;j<m;j++)for(let t=0;t<a;t++)local.push((v<m?v*m+j:j*m+v-m)*a+t);let idx=new Map(local.map((e,i)=>[e,i]));return Array.from({length:1<<(m*a)},(_,x)=>{let y=0;for(let i=0;i<k;i++)y|=(x>>idx.get(end[v][i])&1)<<i;let ok=mid[v].every(([s,t])=>(x>>idx.get(s)&1)===(x>>idx.get(t)&1));return Array.from({length:1<<k},(_,z)=>[+(ok&&z===y),0])})});
let dense=maps.map(A=>A.map((_,x)=>Array.from({length:1<<k},(_,y)=>[A.reduce((s,row,j)=>s+row[y][0]*(par(BigInt(x&j))?-1:1),0),0])));
let base=direct(m,a,b,maps),changed=direct(m,a,b,dense),target=0;
for(let y=0;y<base.length;y++){let valid=paths.every(({u,v,ui,vi})=>(y>>(u*k+ui)&1)===(y>>(v*k+vi)&1));assert(eq(base[y],[+valid,0]),"route coefficients");assert(eq(changed[y],[valid?2**N:0,0]),"Hadamard-gauge changed target");if(valid)target++}
denseControl={targetSupport:target,scale:2**N,denseColumnMaximum:Math.max(...dense.flatMap(A=>A.map(c=>c.filter(nz).length)))};
}
return {m,a,b,N,outputQubits:2*m*k,compatibleDimension:K.length,outputStabilizerRank:outRank,denseControl}}
return {random,eigenChecks,routes:Array.from({length:5},(_,i)=>route(i+2))};
};
console.log(JSON.stringify(experiment(), null, 2));
