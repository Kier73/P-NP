// SG-004: exact symbolic rank-class navigation and eight-party network target.
const experiment = function experiment(){
const assert=(v,m)=>{if(!v)throw Error(m)};
const pow=n=>1n<<BigInt(n);
const choose=Array.from({length:33},(_,n)=>Array(n+1).fill(0n));
choose[0][0]=1n;
for(let n=1;n<=32;n++){choose[n][0]=choose[n][n]=1n;for(let j=1;j<n;j++)choose[n][j]=choose[n-1][j-1]+pow(j)*choose[n-1][j]}
const G=(n,k)=>k<0||k>n?0n:choose[n][k];
function profile(n,k){const a=[1n];for(let j=1;j<=n;j++){let v=G(n-k,j)*pow(n*j);for(let r=0;r<j;r++)v-=G(n-r,j-r)*a[r];a.push(v)}return a}
function rank(a,n){let rows=Array.from({length:n},(_,i)=>(a>>>(n*i))&((1<<n)-1)),r=0;for(let j=0;j<n;j++){let k=r;while(k<n&&!(rows[k]>>j&1))k++;if(k===n)continue;[rows[k],rows[r]]=[rows[r],rows[k]];for(let i=r+1;i<n;i++)if(rows[i]>>j&1)rows[i]^=rows[r];r++}return r}
const parity=a=>{let p=0;while(a){p^=1;a&=a-1}return p};
function fwht(a){for(let h=1;h<a.length;h*=2)for(let i=0;i<a.length;i+=2*h)for(let j=0;j<h;j++){let u=a[i+j],v=a[i+j+h];a[i+j]=u+v;a[i+j+h]=u-v}return a}
const records=[];let comparisons=0,oracle=0;
for(let n=1;n<=32;n++){
const h=Array.from({length:n+1},(_,k)=>profile(n,k)),count=h[0];
assert(count.reduce((a,b)=>a+b,0n)===pow(n*n),"total count");
for(let k=1;k<=n;k++){
assert(h[k].reduce((a,b)=>a+b,0n)===0n,"character sum");
for(let r=1;r<=n;r++){
assert((count[r]-h[k][r])%2n===0n&&count[r]>= (h[k][r]<0n?-h[k][r]:h[k][r]),"invalid signed count");
comparisons++;
}
if(n>=4){
assert(h[k][2]<=h[1][2],"rank-one not minimal p2");
assert(h[k][n]>=h[1][n],"rank-one not maximal pn");
assert((count[n]-h[k][n])*(count[2]-h[1][2])<=(count[n]-h[1][n])*(count[2]-h[k][2]),"ratio failed");
comparisons+=3;
}
}
if(n<=4){
const N=2**(n*n),rs=Array.from({length:N},(_,a)=>rank(a,n));
for(let r=0;r<=n;r++){const a=fwht(Int32Array.from(rs,x=>+(x===r)));for(let b=0;b<N;b++){assert(BigInt(a[b])===h[rs[b]][r],"Walsh oracle disagrees");oracle++}}
}
if(n>=4){
for(let r=1;r<=n;r++){// c_r^2/r bounded by r=n and r=2; c_r=(2^r-1)/2^(r-1)
const x=pow(r)-1n,den=pow(2*r-2)*BigInt(r),xn=pow(n)-1n,dn=pow(2*n-2)*BigInt(n);
assert(x*x*dn>=xn*xn*den&&8n*x*x<=9n*den,"rank-one primal bound");comparisons+=2;
}
const a=9n*BigInt(n)*pow(2*n-2),b=8n*(pow(n)-1n)**2n;
records.push({n,distortionSquared:[a.toString(),b.toString()],decimal:Math.sqrt(Number(a)/Number(b)),rankClasses:n+1,matrices:pow(n*n).toString()});
}
}
const basis=[466,260,474],S=Array.from({length:8},(_,i)=>basis.reduce((a,b,j)=>a^(i>>j&1?b:0),0)),sign=S.map((_,i)=>parity(i&3)?-1:1);
assert(new Set(S).size===8,"invalid basis");
const same=[0,0,0,0],cross=[0,0,0,0],src=[],dst=[];
for(let i=0;i<8;i++)for(let j=i+1;j<8;j++){const r=rank(S[i]^S[j],3);if(sign[i]===sign[j]){same[r]++;dst.push([i,j])}else{cross[r]++;src.push([i,j])}}
let cuts=0;for(let mask=0;mask<256;mask++){const cut=es=>es.filter(([a,b])=>((mask>>a)^(mask>>b))&1).length;let a=sign.filter((s,i)=>s===1&&(mask>>i&1)).length,b=sign.filter((s,i)=>s===-1&&(mask>>i&1)).length;assert(cut(src)-cut(dst)===(a-b)**2,"cut dominance failed");cuts++}

const delta=same.map((v,i)=>v-cross[i]);const M=1000000n,l=[0n,M,1414213n,1732050n],u=[0n,M,1414214n,1732051n];for(let i=1;i<=3;i++)assert(l[i]**2n<=BigInt(i)*M*M&&u[i]**2n>=BigInt(i)*M*M,"radical enclosure");
const lower=delta.reduce((a,v,i)=>a+BigInt(v)*(v<0?u[i]:l[i]),0n);
assert(lower>0n,"no graph price separation");
return {dimensions:32,exactComparisons:comparisons,walshOracleChecks:oracle,distortions:records,network:{basis,matrices:S,signs:sign,sourceEdges:src,targetEdges:dst,sourceRankCounts:cross,targetRankCounts:same,differenceCoefficients:delta,exactLowerBound:`${lower}/${M}`,cutChecks:cuts}};
};
console.log(JSON.stringify(experiment(), null, 2));
