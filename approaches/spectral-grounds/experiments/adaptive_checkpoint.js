// SG-010: source-checked parity recognition and rank-two permanent language.
const adaptive = function adaptive(){
const ok=(v,m)=>{if(!v)throw Error(m)},bit=i=>1n<<BigInt(i);
let seed=83117;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
function parity(x){let r=0;while(x){r^=1;x&=x-1n}return r}
function xorSource(C,n){
let groups=new Map();for(let clause of C){let vars=clause.map(l=>Math.abs(l)-1).sort((a,b)=>a-b);if(vars.length<1||vars.length>3||new Set(vars).size!==vars.length||vars.some(v=>v<0||v>=n))return null;let key=vars.join(","),f=groups.get(key)||{vars,clauses:[]};f.clauses.push(clause);groups.set(key,f)}
let eqs=[];for(let {vars,clauses} of groups.values()){let sat=[];for(let x=0;x<2**vars.length;x++)if(clauses.every(c=>c.some(l=>Boolean(x>>vars.indexOf(Math.abs(l)-1)&1)===(l>0))))sat.push(x);if(sat.length!==2**(vars.length-1))return null;let rhs=parity(BigInt(sat[0]));if(sat.some(x=>parity(BigInt(x))!==rhs))return null;eqs.push({row:vars.reduce((x,i)=>x|bit(i),0n),rhs,vars})}return eqs}
function eliminate(eqs,n){let P=new Map(),ops=0;for(let i=0;i<eqs.length;i++){let {row,rhs}=eqs[i],w=bit(i);while(row){let k=row.toString(2).length-1;if(!P.has(k)){P.set(k,{row,rhs,w});break}let p=P.get(k);row^=p.row;rhs^=p.rhs;w^=p.w;ops++}if(!row&&rhs){let v=0n,b=0;for(let j=0;j<eqs.length;j++)if(w&bit(j)){v^=eqs[j].row;b^=eqs[j].rhs}ok(v===0n&&b===1,"invalid refutation");return {decision:"UNSAT",count:0n,rank:P.size,ops,certificateRows:parity(w)===0?pop(w):pop(w),witness:null,dependency:w.toString()}}}
let x=0n;for(let [k,{row,rhs}] of [...P.entries()].sort((a,b)=>a[0]-b[0]))if(parity(row&x)!==rhs)x|=bit(k);ok(eqs.every(e=>parity(e.row&x)===e.rhs),"bad affine witness");return {decision:"SAT",count:bit(n-P.size),rank:P.size,ops,witness:x,certificateRows:0}}
function pop(x){let p=0;while(x){p++;x&=x-1n}return p}
function makeTseitin(v,unsat){let E=Array.from({length:v},(_,i)=>[i,(i+1)%v]); // opposite-side perfect matching, shuffled, avoid cycle edges
let A=Array.from({length:v/2},(_,i)=>i+v/2);for(let j=A.length-1;j>0;j--){let k=rnd(j+1);[A[j],A[k]]=[A[k],A[j]]}if(A[0]===v-1||A.at(-1)===v/2){A=Array.from({length:v/2},(_,i)=>i+v/2)}for(let i=0;i<v/2;i++)E.push([i,A[i]]);let rhs=Array(v).fill(0);if(unsat)rhs[v-1]=1;let order=Array.from({length:v},(_,i)=>i);for(let j=v-1;j>0;j--){let k=rnd(j+1);[order[j],order[k]]=[order[k],order[j]]}
let C=[],width=0,past=0n,scopes=order.map(i=>E.flatMap((e,j)=>e.includes(i)?[j]:[]));ok(scopes.every(s=>s.length===3),"not cubic");let future=Array(v+1).fill(0n);for(let i=v-1;i>=0;i--)future[i]=future[i+1]|scopes[i].reduce((a,j)=>a|bit(j),0n);
for(let k=0;k<v;k++){let s=scopes[k];past|=s.reduce((a,j)=>a|bit(j),0n);width=Math.max(width,pop(past&future[k+1]));for(let x=0;x<8;x++)if(parity(BigInt(x))!==rhs[order[k]])C.push(s.map((j,i)=>(x>>i&1)?-(j+1):j+1))}
return {C,n:E.length,width}}
let sat=[];for(let v of [32,128,256])for(let unsat of [false,true]){let {C,n,width}=makeTseitin(v,unsat),eq=xorSource(C,n);ok(eq&&eq.length===v,"source parity recognition");let q=eliminate(eq,n);ok(q.decision===(unsat?"UNSAT":"SAT")&&q.count===(unsat?0n:bit(n-v+1)),"connected graph parity oracle");if(q.witness!==null)ok(C.every(c=>c.some(l=>Boolean(q.witness&bit(Math.abs(l)-1))===(l>0))),"original CNF witness");sat.push({vertices:v,variables:n,clauses:C.length,widthLowerBound:width,decision:q.decision,count:String(q.count),rank:q.rank,eliminationXors:q.ops,certificateRows:q.certificateRows,dependency:q.dependency??null})}
let broken=makeTseitin(32,true);broken.C.pop();ok(xorSource(broken.C,broken.n)===null,"incomplete parity accepted");
function factor(A){let n=A.length,i=-1,j=-1,checks=0;for(let a=0;a<n&&i<0;a++)for(let b=0;b<n;b++){checks++;if(A[a][b]){i=a;j=b;break}}if(i<0)return {r:0,checks};let D=A[i][j],k=-1,l=-1;outer:for(let a=0;a<n;a++)for(let b=0;b<n;b++){checks++;if(A[a][b]*D!==A[a][j]*A[i][b]){k=a;l=b;break outer}}
if(k<0)return {r:1,D,U:A.map(r=>[r[j]]),V:A[i].map(x=>[x]),checks};
let d=A[i][j]*A[k][l]-A[i][l]*A[k][j];ok(d!==0n,"zero pivot");let U=A.map(r=>[r[j],r[l]]),V=A[i].map((x,b)=>[A[k][l]*x-A[i][l]*A[k][b],-A[k][j]*x+A[i][j]*A[k][b]]);
for(let a=0;a<n;a++)for(let b=0;b<n;b++){checks++;if(d*A[a][b]!==U[a][0]*V[b][0]+U[a][1]*V[b][1])return {r:"above-two",checks}}return {r:2,D:d,U,V,checks}}
function poly(rows){let p=[1n],updates=0;for(let [a,b] of rows){let q=Array(p.length+1).fill(0n);for(let k=0;k<p.length;k++){q[k]+=a*p[k];q[k+1]+=b*p[k];updates+=2}p=q}return {p,updates}}
function per(A){let n=A.length,F=factor(A);if(F.r==="above-two")return {status:"unknown-rank",rank:F.r,checks:F.checks};if(F.r===0)return {status:"exact",rank:0,checks:F.checks,value:0n,updates:0};let fact=[1n];for(let k=1;k<=n;k++)fact.push(fact.at(-1)*BigInt(k));let num=0n,updates=0;if(F.r===1){num=fact[n]*F.U.reduce((a,r)=>a*r[0],1n)*F.V.reduce((a,r)=>a*r[0],1n);updates=2*n}else{let U=poly(F.U),V=poly(F.V);updates=U.updates+V.updates;for(let k=0;k<=n;k++)num+=fact[k]*fact[n-k]*U.p[k]*V.p[k]}let den=F.D**BigInt(n);ok(num%den===0n,"not integral");return {status:"exact",rank:F.r,checks:F.checks,value:num/den,updates}}
function ryser(A){let n=A.length,s=0n;for(let x=1;x<2**n;x++){let a=1n;for(let i=0;i<n;i++){let v=0n;for(let j=0;j<n;j++)if(x>>j&1)v+=A[i][j];a*=v}if((n-pop(BigInt(x)))%2)s-=a;else s+=a}return s}
function bin(n,k){let b=1n;for(let i=1;i<=k;i++)b=b*BigInt(n-i+1)/BigInt(i);return b}
function fact(n){let f=1n;for(let i=1;i<=n;i++)f*=BigInt(i);return f}
let permanent=[];function save(name,A,expected){let q=per(A);if(expected!==null)ok(q.status==="exact"&&q.value===expected,"permanent oracle");permanent.push({name,n:A.length,status:q.status,rank:q.rank,sourceChecks:q.checks,coefficientUpdates:q.updates??0,value:q.value?.toString()??null,expected:expected?.toString()??null})}
for(let n of [32,128,256])save("all-ones-"+n,Array.from({length:n},()=>Array(n).fill(1n)),fact(n));
for(let n of [8,10,32,128,256]){ // two row types; dense rank two, independent combinatorial oracle selecting the columns assigned to each row group
let h=Math.floor(n/2),a=Array.from({length:n},(_,j)=>BigInt(1+j%5)),b=Array.from({length:n},(_,j)=>BigInt(2+(j*3)%7)),A=Array.from({length:n},(_,i)=>(i<h?a:b).slice());
// independent count via grouped column types, explicit multinomial choices (not producer's pivot factors)
let groups=new Map();for(let j=0;j<n;j++){let key=a[j]+","+b[j];let g=groups.get(key)||{a:a[j],b:b[j],m:0};g.m++;groups.set(key,g)}let z=Array(h+1).fill(0n);z[0]=1n;for(let g of groups.values()){let w=Array(h+1).fill(0n);for(let k=0;k<=h;k++)if(z[k])for(let t=0;t<=Math.min(g.m,h-k);t++)w[k+t]+=z[k]*bin(g.m,t)*g.a**BigInt(t)*g.b**BigInt(g.m-t);z=w}let expected=z[h]*fact(h)*fact(n-h);if(n<=10)ok(ryser(A)===expected,"Ryser oracle");save("dense-two-row-types-"+n,A,expected)}
for(let n of [8,24,48]){let A=Array.from({length:n},()=>Array.from({length:n},()=>BigInt(1+rnd(5))));save("unstructured-dense-"+n,A,null)}
let A=[[1n,2n,3n],[2n,4n,6n],[3n,6n,10n]];save("rank-two-negative-control",A,ryser(A));A[1][0]+=1n;ok(per(A).status==="unknown-rank","corrupt factorization accepted");
return {sat,permanent,corruptedParityRejected:true,corruptedFactorRejected:true}
};
console.log(JSON.stringify(adaptive(), null, 2));
