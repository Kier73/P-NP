// SG-006: exact support counting and independently checked symbolic routing.
const experiment = function experiment(){
 const assert=(v,m)=>{if(!v)throw Error(m)},pow=(n)=>1n<<BigInt(n);
 let seed=0x51a7e;const rnd=(n)=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 const edgeList=m=>{const e=[];for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)e.push([i,j]);return e};
 function labels(m){const es=edgeList(m),res=[];for(let x=0;x<1<<es.length;x++){let arr=Array(m).fill(0),k=Array(m).fill(0);for(let l=0;l<es.length;l++){let [i,j]=es[l],b=(x>>l)&1;arr[i]|=b<<k[i]++;arr[j]|=b<<k[j]++}res.push(arr)}return res}
 function generate(m,p,maxS,mode){const N=1<<m,M=1<<(m-1);return Array.from({length:2*m},()=>Array.from({length:N},(_,x)=>{let k=mode==="dense"?M:mode==="fixed"?maxS:rnd(maxS+1),ys=[];while(ys.length<k){let y=rnd(M);if(!ys.includes(y))ys.push(y)}return Array.from({length:M},(_,y)=>ys.includes(y)?1+rnd(p-1):0)}))}
 function contract(m,p,maps){
   const Y=labels(m),K=Y.length,coeff=new Uint16Array(K*K),coverage=new Uint8Array(K*K);
   const cols=maps.map(A=>A.map(c=>c.reduce((s,x)=>s+ +(x!==0),0)));
   let nnz=cols.map(a=>a.reduce((s,v)=>s+v,0)),s=cols.map(a=>Math.max(...a));
   let used=0;
   for(let x=0;x<1<<(m*m);x++){
     const row=Array.from({length:m},(_,i)=>(x>>>(i*m))&((1<<m)-1));
     const col=Array.from({length:m},(_,j)=>row.reduce((a,v,i)=>a|(((v>>j)&1)<<i),0));
     if(row.some((v,i)=>!cols[i][v])||col.some((v,i)=>!cols[m+i][v]))continue;
     const plus=[],minus=[];
     for(let y=0;y<K;y++){
       let a=1,b=1;
       for(let i=0;i<m;i++){a=a*maps[i][row[i]][Y[y][i]]%p;b=b*maps[m+i][col[i]][Y[y][i]]%p}
       if(a)plus.push([y,a]);if(b)minus.push([y,b]);
     }
     if(plus.length&&minus.length)used++;
     for(const [a,v] of plus)for(const [b,w] of minus){let z=a*K+b;coverage[z]=1;coeff[z]=(coeff[z]+v*w)%p}
   }
   let cover=coverage.reduce((a,b)=>a+b,0),nonzero=coeff.reduce((a,b)=>a+ +(b!==0),0);
   const product=a=>a.reduce((x,y)=>x*BigInt(y),1n),E=BigInt(K);
   const tight1=E*product(nnz.slice(0,m))*product(s.slice(m)),tight2=E*product(nnz.slice(m))*product(s.slice(0,m)),tight=tight1<tight2?tight1:tight2;
   const coarse=E*pow(m*m)*product(s);
   assert(BigInt(cover)**2n<=tight&&tight<=coarse,"coverage bound");
   assert(nonzero<=cover,"actual coefficients exceed support");
   return {coverage,coeff,cover,nonzero,used,nnz,s,tight:String(tight),coarse:String(coarse)};
 }
 const records=[];let cases=0,cancelled=0,sourceVisits=0;
 for(const [m,p,branch,trials] of [[2,2,1,12],[2,3,2,12],[3,2,1,20],[3,3,2,20],[3,5,4,8],[4,2,1,4],[4,3,1,4]]){
   let maxCoverage=0,maxNonzero=0,unionChecks=0,sumCancellations=0,prev=null;
   for(let t=0;t<trials;t++){
     const a=contract(m,p,generate(m,p,branch,t%3===0?"fixed":"random"));cases++;sourceVisits+=2**(m*m);cancelled+=a.cover-a.nonzero;maxCoverage=Math.max(maxCoverage,a.cover);maxNonzero=Math.max(maxNonzero,a.nonzero);
     if(prev){const u=a.coverage.reduce((s,v,i)=>s+ +(v||prev.coverage[i]),0),v=a.coeff.reduce((s,x,i)=>s+ +((x+prev.coeff[i])%p!==0),0);assert(u<=a.cover+prev.cover&&v<=u,"sum coverage");const L=2n,E=pow(m*(m-1)/2);assert(BigInt(u)**2n<=L*L*E*pow(m*m)*BigInt(branch)**BigInt(2*m),"sum coarse bound");unionChecks++;sumCancellations+=u-v}prev=a;
   }
   records.push({m,p,branch,trials,maxCoverage,maxNonzero,unionChecks,sumCancellations});
 }
 // A direct, independent support calculation for the generalized Cauchy-Schwarz
 // inequality on complete graphs: each edge label occurs in exactly two functions.
 let cauchyChecks=0;
 for(let m=2;m<=5;m++)for(let t=0;t<20;t++){
   const Y=labels(m),F=Array.from({length:m},()=>Array.from({length:1<<(m-1)},()=>BigInt(rnd(6))));
   const left=Y.reduce((s,y)=>s+y.reduce((v,z,i)=>v*F[i][z],1n),0n);
   const right=F.reduce((v,f)=>v*f.reduce((s,x)=>s+x*x,0n),1n);assert(left*left<=right,"graph Cauchy-Schwarz");cauchyChecks++;
 }
 // Symbolic constructive upper bound: every target bit is routed along two
 // unique cross edges. Verify slot coverage, endpoint incidence, rank and nullity
 // without enumerating the exponentially large input support.
 function rankGF2(rows){const p=new Map();for(let x of rows){while(x){let j=x.toString(2).length-1;if(p.has(j))x^=p.get(j);else{p.set(j,x);break}}}return p.size}
 function route(m){
   const b=m,a=2*(m-1),E=edgeList(m),uses=Array.from({length:m*m},()=>0),paths=[],constraints=[],outputs=[];
   function alloc(u,v){let r=u<m?u:v,c=u<m?v-m:u-m;assert(r>=0&&r<m&&c>=0&&c<m,"not cross edge");let e=r*m+c,j=uses[e]++;assert(j<a,"capacity exceeded");return e*a+j}
   for(let side=0;side<2;side++)for(const [i,j] of E)for(let k=0;k<m;k++){
     let u=side*m+i,v=side*m+j,w=(1-side)*m+k,s=alloc(u,w),t=alloc(v,w);
     paths.push({u,v,w,s,t});constraints.push(pow(s)^pow(t));outputs.push(pow(s));
   }
   const n=m*m*a,expected=m*(m-1)*b;
   assert(uses.every(x=>x===a)&&paths.length===expected,"incomplete route");
   const slots=paths.flatMap(z=>[z.s,z.t]);assert(new Set(slots).size===n,"slot reused");
   const incident=(slot,v)=>{let e=Math.floor(slot/a);return v===Math.floor(e/m)||v===m+e%m};
   for(const z of paths)assert(incident(z.s,z.u)&&incident(z.s,z.w)&&incident(z.t,z.v)&&incident(z.t,z.w),"route incidence");
   const r=rankGF2(constraints),aug=rankGF2([...constraints,...outputs]);assert(r===expected&&aug===n&&n-r===expected,"route is not bijective");
   return {m,a,b,sourceBits:n,targetBits:expected,acceptedDimension:n-r,constraintRank:r,augmentedRank:aug,paths:paths.length};
 }
 const routes=Array.from({length:5},(_,i)=>route(i+2));
 return {cases,sourceVisits,cancelled,cauchyChecks,records,routes};
};
console.log(JSON.stringify(experiment(), null, 2));
