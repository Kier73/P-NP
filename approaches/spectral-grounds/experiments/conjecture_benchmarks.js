// SG-010 checkpoint: exact group-algebra frontiers on source CNF and permanent.
const benchmark = function benchmark(){
const ok=(v,m)=>{if(!v)throw Error(m)},bit=i=>1n<<BigInt(i),pop=x=>{let k=0;while(x){x&=x-1n;k++}return k};
let seed=89315;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
function solve(n,factors,target,limit=12,workLimit=6000000){
const t=factors.length,F=Array(t+1).fill(0n),P=Array(t+1).fill(0n),supports=factors.map(f=>f.reduce((s,[x])=>s|x,0n));
for(let j=t-1;j>=0;j--)F[j]=F[j+1]|supports[j];for(let j=0;j<t;j++)P[j+1]=P[j]|supports[j];
const widths=P.map((p,j)=>pop(p&F[j])),width=Math.max(...widths),orbit=pop(F[0]),terms=factors.reduce((s,f)=>s+f.length,0);
const base={n,factors:t,terms,width,orbit,rankBound:"coordinate-span"};
if(target&~F[0])return {...base,status:"exact",value:0n,peak:0,visits:0,transitions:0};
if(width>limit)return {...base,status:"unknown-width",limit,peak:0,visits:0,transitions:0};
let A=new Map([[0n,1n]]),peak=1,visits=0,transitions=0;
for(let j=0;j<t;j++){
let next=new Map(),close=F[j]&~F[j+1];visits+=A.size;
for(let [x,c] of A)for(let [u,d] of factors[j]){if(++transitions>workLimit)return {...base,status:"unknown-work",workLimit,peak,visits,transitions};let y=x^u;if((y^target)&close)continue;y&=F[j+1];next.set(y,(next.get(y)||0n)+c*d)}
A=new Map([...next].filter(([,v])=>v));ok(BigInt(A.size)<=bit(widths[j+1]),"frontier violation");peak=Math.max(peak,A.size);
}
return {...base,status:"exact",value:A.get(0n)||0n,peak,visits,transitions}
}
function cnf(n,clauses,limit=12){
let exponent=0,fs=[];for(let c of clauses){
let signs=new Map(),taut=false;for(let l of c){let i=Math.abs(l)-1;ok(i>=0&&i<n,"invalid CNF");if(signs.has(i)&&signs.get(i)!==Math.sign(l))taut=true;signs.set(i,Math.sign(l))}if(taut)continue;let s=[...signs];ok(s.length<=3,"width");let d=bit(s.length);exponent+=s.length;let f=[[0n,d-1n]];for(let mask=1;mask<Number(d);mask++){let u=0n,v=-1n;for(let k=0;k<s.length;k++)if(mask>>k&1){u|=bit(s[k][0]);v*=BigInt(s[k][1])}f.push([u,v])}fs.push(f.filter(([,v])=>v))}
let q=solve(n,fs,0n,limit);if(q.status!=="exact")return q;let numerator=q.value*bit(n),den=bit(exponent);ok(numerator>=0n&&numerator%den===0n,"count normalization");return {...q,value:numerator/den,normalizationBits:exponent}
}
function brute(n,C){let count=0n;for(let x=0;x<2**n;x++)if(C.every(c=>c.some(l=>Boolean(x>>>(Math.abs(l)-1)&1)===(l>0))))count++;return count}
function chain(n,unsat){let C=[];for(let i=1;i<=n;i++){if(i>=2)C.push([-(i-1),-i]);if(i>=3)C.push([i-2,i-1,i])}if(unsat)C.push([n],[-n]);return C}
function chainOracle(n,unsat){if(unsat)return 0n;let A=new Map([[0,1n]]);for(let i=0;i<n;i++){let B=new Map();for(let [x,c] of A)for(let b=0;b<=1;b++){if(i&&b&&(x&1))continue;if(i>=2&&x===0&&!b)continue;let y=((x<<1)|b)&3;B.set(y,(B.get(y)||0n)+c)}A=B}return [...A.values()].reduce((s,x)=>s+x,0n)}
function grid(w,h){let C=[];for(let i=0;i<w*h;i++){if(i%w)C.push([-i,-(i+1)]);if(i>=w)C.push([-(i-w+1),-(i+1)])}return C}
function gridOracle(w,h){let N=2**w,valid=Array.from({length:N},(_,i)=>!(i&(i<<1))),A=Array(N).fill(0n);A[0]=1n;for(let j=0;j<h;j++){let z=A.slice();for(let k=0;k<w;k++)for(let x=0;x<N;x++)if(x>>k&1)z[x]+=z[x^(1<<k)];A=z.map((_,x)=>valid[x]?z[(N-1)^x]:0n)}return A.reduce((a,b)=>a+b,0n)}
function randomCNF(n,m,planted){let truth=Array.from({length:n},()=>rnd(2)),C=[];for(let j=0;j<m;j++){let vars=[];while(vars.length<3){let i=1+rnd(n);if(!vars.includes(i))vars.push(i)}let c=vars.map(i=>rnd(2)?i:-i);if(planted&&!c.some(l=>Boolean(truth[Math.abs(l)-1])===(l>0)))c[0]=-c[0];C.push(c)}return {C,truth}}
function php(h){let n=h*(h+1),C=[];for(let p=0;p<=h;p++)C.push(Array.from({length:h},(_,j)=>p*h+j+1));for(let j=0;j<h;j++)for(let p=0;p<=h;p++)for(let q=p+1;q<=h;q++)C.push([-(p*h+j+1),-(q*h+j+1)]); // convert long positive OR into 3-CNF using Tseitin chain (equisatisfiable, not parsimonious)
let D=[];for(let c of C){if(c.length<=3){D.push(c);continue}let x=c[0],y=c[1];for(let i=2;i<c.length-1;i++){let z=++n;D.push([x,y,z]);x=-z;y=c[i]}D.push([x,y,c.at(-1)])}return {n,C:D}}
const sat=[];function save(name,n,C,expected,limit=12,oracle="independent"){
let q=cnf(n,C,limit);if(expected!==null&&q.status==="exact")ok(q.value===expected,name+" mismatch");sat.push({name,clauses:C.length,...q,value:q.value?.toString()??null,oracle,expected:expected?.toString()??null,decision:q.status==="exact"?(q.value?"SAT":"UNSAT"):"UNKNOWN"});}
for(let n of [16,64,256]){save("connected-triple-chain-"+n,n,chain(n,false),chainOracle(n,false));save("contradictory-chain-"+n,n,chain(n,true),0n)}
for(let w of [4,8,10,12])save("grid-independent-sets-"+w,w*w,grid(w,w),gridOracle(w,w),12,"row-transfer subset zeta");
for(let n of [8,12,16])for(let k=0;k<4;k++){let {C}=randomCNF(n,Math.floor(4.25*n),k%2===0);save("random-3SAT-"+n+"-"+k,n,C,brute(n,C),12,"exhaustive original clauses")}
for(let n of [32,64,128]){let {C,truth}=randomCNF(n,Math.floor(4.25*n),true);ok(C.every(c=>c.some(l=>Boolean(truth[Math.abs(l)-1])===(l>0))),"planted witness invalid");save("planted-3SAT-"+n,n,C,null,12,"source-checked planted SAT witness; count unknown")}
for(let h of [5,7]){let {n,C}=php(h);save("pigeonhole-"+(h+1)+"-into-"+h,n,C,0n,12,"pigeonhole contradiction; equisatisfiable 3-CNF")}
function permanent(A,limit=12){let n=A.length,fs=A.map(row=>row.flatMap((v,j)=>v?[[bit(j),v]]:[]));return solve(n,fs,bit(n)-1n,limit)}
function ryser(A){let n=A.length,s=0n;for(let x=1;x<2**n;x++){let a=1n;for(let i=0;i<n;i++){let z=0n;for(let j=0;j<n;j++)if(x>>j&1)z+=A[i][j];a*=z}if((n-pop(BigInt(x)))%2)s-=a;else s+=a}return s}
function tri(n){let A=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>Math.abs(i-j)<=1?BigInt(1+rnd(4)):0n));let f=1n,g=A[0][0];for(let i=1;i<n;i++){let h=A[i][i]*g+A[i-1][i]*A[i][i-1]*f;f=g;g=h}return {A,value:g}}
const perm=[];function psave(name,A,expected,oracle){let q=permanent(A);if(q.status==="exact"&&expected!==null)ok(q.value===expected,name+" mismatch");perm.push({name,...q,value:q.value?.toString()??null,expected:expected?.toString()??null,oracle})}
for(let n of [8,32,128,256]){let {A,value}=tri(n);psave("tridiagonal-"+n,A,value,"independent continuant recurrence")}
for(let n of [8,10,12]){let A=Array.from({length:n},()=>Array.from({length:n},()=>BigInt(rnd(7)-3)));psave("dense-signed-"+n,A,ryser(A),"independent Ryser")}
for(let n of [24,48]){let A=Array.from({length:n},()=>Array.from({length:n},()=>BigInt(1+rnd(3))));psave("dense-positive-"+n,A,null,"not independently solved")}
let n=32;psave("all-ones-"+n,Array.from({length:n},()=>Array(n).fill(1n)),Array.from({length:n},(_,i)=>BigInt(i+1)).reduce((a,b)=>a*b,1n),"factorial");
return {budgets:{width:12,candidateTransitions:6000000},sat,permanent:perm}
};
console.log(JSON.stringify(benchmark(), null, 2));
