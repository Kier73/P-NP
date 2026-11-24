// SG-008: exact moving-frame Pauli navigation and Choi-nullity checks.
const study = function study(){
const assert=(v,m)=>{if(!v)throw Error(m)},bit=i=>1n<<BigInt(i),par=x=>{let r=0;while(x){r^=1;x&=x-1n}return r},phase=(v,p)=>{p=((p%4)+4)%4;return p===0?v:p===1?[-v[1],v[0]]:p===2?[-v[0],-v[1]]:[v[1],-v[0]]},add=(a,b)=>[a[0]+b[0],a[1]+b[1]],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],nz=a=>a[0]!==0n||a[1]!==0n,eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],one=[1n,0n],zero=[0n,0n];
function rank(rows){let p=new Map();for(let w of rows){while(w){let i=w.toString(2).length-1;if(p.has(i))w^=p.get(i);else{p.set(i,w);break}}}return p.size}
function basis(rows){let p=new Map();for(let w of rows){while(w){let i=w.toString(2).length-1;if(p.has(i))w^=p.get(i);else{p.set(i,w);break}}}return [...p.values()]}
function nullity(v,n){assert(v.some(nz),"zero state");let labels=[];for(let x=0;x<2**n;x++)for(let z=0;z<2**n;z++){let p=Array.from({length:4},(_,i)=>i).find(p=>v.every((a,j)=>eq(phase(a,2*par(BigInt(j&z))),phase(v[j^x],p))));if(p!==undefined)labels.push(BigInt(x)|(BigInt(z)<<BigInt(n)))}let r=rank(labels);assert(labels.length===2**r&&r<=n,"invalid stabilizers");return {nu:n-r,labels,r}}
function pull(P,C){let {x,z,p}=P;for(let i=C.length-1;i>=0;i--){let [g,a,b]=C[i],u=bit(a);if(g==="H"){if(Boolean(x&u)!==Boolean(z&u)){x^=u;z^=u}else if(x&u)p+=2}else if(g==="S"){if(x&u){p-=1;z^=u}}else if(g==="C"){let v=bit(b);if(x&u)x^=v;if(z&v)z^=u}else throw Error("bad Clifford")}return {x,z,p}}
function step(v,g,n){let [op,a,b]=g;if(op==="H"){let w=v.slice();for(let i=0;i<v.length;i++)if(!(i>>a&1)){let j=i|1<<a;w[i]=add(v[i],v[j]);w[j]=add(v[i],phase(v[j],2))}return w}if(op==="S")return v.map((c,i)=>phase(c,i>>a&1));if(op==="C"){return v.map((_,i)=>v[i>>a&1?i^(1<<b):i])}let {x,z,p,c}=a;let w=v.slice();for(let i=0;i<v.length;i++){let t=i^Number(x);w[t]=add(w[t],mul(c,phase(v[i],p+2*par(BigInt(i)&z))))}return w}
function sparse(n,gates){let C=[],A=new Map([[0n,one]]),flips=[],peak=1,visits=0,stats=[];for(let [g,a,b] of gates){if(g!=="P"){C.push([g,a,b]);continue}let P=pull(a,C);flips.push(P.x);let B=new Map(A);for(let [x,c] of A){let y=x^P.x,v=mul(a.c,phase(c,P.p+2*par(x&P.z)));B.set(y,add(B.get(y)||zero,v));visits++}A=new Map([...B].filter(([,v])=>nz(v)));peak=Math.max(peak,A.size);let r=rank(flips);assert(BigInt(A.size)<=bit(r),"orbit bound");stats.push({rank:r,support:A.size})}return {C,A,peak,visits,r:rank(flips),stats}}
function direct(n,gates,initial=null){let v=initial||Array.from({length:2**n},(_,i)=>i===0?one:zero);for(let g of gates)v=step(v,g,n);return v}
const P=(x,z,c=[1n,0n],p=0)=>["P",{x:BigInt(x),z:BigInt(z),c,p}];
let seed=9381;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
let cases=0,coeff=0,zeroOutputs=0,rotationChecks=0,projectionChecks=0,cliffordChecks=0;
for(let n=1;n<=5;n++)for(let t=0;t<35;t++){
let g=[],v=direct(n,[]);for(let j=0;j<12;j++){let a=rnd(n),b=rnd(n),kind=rnd(5),gate;if(kind===0)gate=["H",a];else if(kind===1)gate=["S",a];else if(kind===2&&a!==b)gate=["C",a,b];else{let x=rnd(2**n),z=rnd(2**n);if(!(x||z))z=1;let projection=kind===3;gate=P(x,z,projection?[rnd(2)?1n:-1n,0n]:[2n,1n],par(BigInt(x&z)));}
g.push(gate);let nv=step(v,gate,n);if(v.some(nz)&&nv.some(nz)){let old=nullity(v,n).nu,now=nullity(nv,n).nu;if(gate[0]!=="P"){assert(old===now,"Clifford changed nullity");cliffordChecks++}else if(gate[1].c[1]===0n){assert(now<=old,"projector increased nullity");projectionChecks++}else{assert(now<=old+1,"one Pauli sum lost >1");rotationChecks++}}v=nv}
let s=sparse(n,g),initial=Array.from({length:2**n},(_,i)=>s.A.get(BigInt(i))||zero),w=direct(n,s.C,initial);assert(w.every((a,i)=>eq(a,v[i])),"moving frame mismatch");cases++;coeff+=v.length;if(!v.some(nz))zeroOutputs++;
}
const orderA=[["H",0],P(0,1,[2n,0n])],orderB=[P(0,1,[2n,0n]),["H",0]];
let va=direct(1,orderA),vb=direct(1,orderB);assert(nullity(va,1).nu===1&&nullity(vb,1).nu===0,"order");
const a=[["H",0],P(1,0,[2n,0n]),P(0,1)],b=[["H",0],P(0,1),P(1,0,[2n,0n])];
let v1=direct(1,a),v2=direct(1,b);assert(nullity(v1,1).nu===0&&nullity(v2,1).nu===1,"projection order");
// Full-row-rank maps (2 input qubits, 1 output) with exact real/complex coefficients.
// Derive actual Choi stabilizers; intersect them with source labels by direct enumeration.
function localMap(g){let rows=[];for(let x=0;x<4;x++){let v=direct(2,g,Array.from({length:4},(_,i)=>i===x?one:zero));rows.push(v.slice(0,2))}return rows}
function full(A){for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++)if(!eq(mul(A[i][0],A[j][1]),mul(A[i][1],A[j][0])))return true;return false}
function contract(A){let v=Array.from({length:16},()=>zero);for(let x=0;x<16;x++){let inps=[x&3,(x>>2)&3,(x&1)|((x>>1)&2),((x>>1)&1)|((x>>2)&2)];for(let y=0;y<16;y++){let a=one;for(let j=0;j<4;j++)a=mul(a,A[j][inps[j]][y>>j&1]);v[y]=add(v[y],a)}}return v}
let mapCases=0,nonzero=0,compatChecks=0,splitCases=0,deficitChecks=0;for(let t=0;t<160;t++){
let A=Array.from({length:4},()=>localMap(Array.from({length:4},()=>{let k=rnd(4),i=rnd(2);return k===0?["H",i]:k===1?["S",i]:k===2?["C",i,1-i]:P(1<<i,0,[2n,1n])})));
if(!A.every(full))continue;mapCases++;let locals=A.map(a=>nullity(a.flat(),3)),v=contract(A);if(!v.some(nz))continue;nonzero++;let out=nullity(v,4),outset=new Set(out.labels),D=locals.map(s=>{let M=new Map();for(let label of s.labels){let x=Number(label&7n),z=Number(label>>3n),inp=(x>>1)|((z>>1)<<2),q=(x&1)|((z&1)<<1);assert(!M.has(inp),"output only stabilizer");M.set(inp,q)}return M});let H=[],Y=[];
for(let x=0;x<16;x++)for(let z=0;z<16;z++){let inputs=w=>[w&3,(w>>2)&3,(w&1)|((w>>1)&2),((w>>1)&1)|((w>>2)&2)];let xs=inputs(x),zs=inputs(z),qs=D.map((d,i)=>d.get(xs[i]|(zs[i]<<2)));if(qs.some(q=>q===undefined))continue;let y=qs.reduce((s,q,i)=>s|BigInt(q&1)<<BigInt(i)|BigInt(q>>1)<<BigInt(i+4),0n);assert(outset.has(y),"invalid transported stabilizer");H.push(BigInt(x|(z<<4)));Y.push(y);compatChecks++}
let deficit=locals.reduce((s,l)=>s+l.nu,0);assert(rank(Y)>=4-deficit,"relation dimension bound");deficitChecks++;
let split=true;for(let i=0;i<4;i++)for(let j=0;j<4;j++)for(let k=0;k<4;k++)for(let l=0;l<4;l++)if(!eq(mul(v[i+4*k],v[j+4*l]),mul(v[i+4*l],v[j+4*k])))split=false;
if(split){assert(rank(H)<=4&&deficit>=0,"split bound");splitCases++}
}
// Symbolic compressed frame for n=256, 240 insertions, only three flip directions.
let large=[];for(let j=0;j<240;j++){let k=j%3;large.push(["H",k],P(0n,bit(k),j%7===0?[-1n,0n]:[2n,0n]),["H",k]);if(j%5===0)large.push(["C",10,11],["C",10,11])}let L=sparse(256,large);assert(L.r===3&&L.peak<=8,"large bound");
return {cases,coefficientComparisons:coeff,zeroOutputs,rotationChecks,projectionChecks,cliffordChecks,ordering:{HThenFilter:{nu:1,amplitudes:va.map(c=>c.map(String))},filterThenH:{nu:0,amplitudes:vb.map(c=>c.map(String))},injectionThenProjection:0,projectionThenInjection:1},mapCases,nonzero,compatChecks,deficitChecks,splitCases,large:{qubits:256,insertions:240,flipRank:L.r,peak:L.peak,branchVisits:L.visits,finalSupport:L.A.size}};
};
console.log(JSON.stringify(study(), null, 2));
