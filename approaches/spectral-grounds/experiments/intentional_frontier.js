// SG-009: goal-conditioned Pauli frontiers and verified commuting schedules.
const experiment = function experiment(){
const ok=(b,m)=>{if(!b)throw Error(m)},bit=i=>1n<<BigInt(i),par=x=>{let p=0;while(x){p^=1;x&=x-1n}return p},zero=[0n,0n],one=[1n,0n],add=(a,b)=>[a[0]+b[0],a[1]+b[1]],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],nz=a=>a[0]!==0n||a[1]!==0n,eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],phase=(a,p)=>{p=(p%4+4)%4;return p===0?a:p===1?[-a[1],a[0]]:p===2?[-a[0],-a[1]]:[a[1],-a[0]]};
function reduce(x,b){for(const [i,v] of b)if(x&bit(i))x^=v;return x}
function extend(b,x){let v=reduce(x,b);if(!v)return b;let j=v.toString(2).length-1;return [...b,[j,v]].sort((a,b)=>b[0]-a[0])}
const basis=rows=>rows.reduce(extend,[]),rank=rows=>basis(rows).length;
function compile(ops){let t=ops.length,F=Array(t+1),P=[[]];F[t]=[];for(let j=t-1;j>=0;j--)F[j]=extend(F[j+1],ops[j].x);for(let o of ops)P.push(extend(P.at(-1),o.x));let r=P[t].length,w=P.map((p,j)=>p.length+F[j].length-r);return {P,F,r,w,width:Math.max(...w)}}
function amplitude(ops,target){let {F,w,r,width}=compile(ops),A=new Map(),peak=0,visits=0,transitions=0;if(!reduce(target,F[0]))A.set(0n,one);peak=A.size;for(let j=0;j<ops.length;j++){let o=ops[j],B=new Map();function put(y,c){transitions++;if(!reduce(target^y,F[j+1]))B.set(y,add(B.get(y)||zero,c))}for(let [x,c] of A){visits++;put(x,c);put(x^o.x,mul(o.c,phase(c,o.p+2*par(x&o.z))))}A=new Map([...B].filter(([,c])=>nz(c)));ok(BigInt(A.size)<=bit(w[j+1]),"frontier rank exceeded");peak=Math.max(peak,A.size)}return {value:A.get(target)||zero,peak,visits,transitions,r,width}}
function direct(n,ops){let A=Array.from({length:2**n},(_,i)=>i===0?one:zero);for(let o of ops){let B=A.slice();for(let i=0;i<A.length;i++){let j=i^Number(o.x);B[j]=add(B[j],mul(o.c,phase(A[i],o.p+2*par(BigInt(i)&o.z))))}A=B}return A}
const commute=(a,b)=>par((a.x&b.z)^(a.z&b.x))===0;
function verifyOrder(ops,order){if(order.length!==ops.length||new Set(order).size!==ops.length||order.some(x=>!Number.isInteger(x)||x<0||x>=ops.length))return false;let pos=[];order.forEach((v,i)=>pos[v]=i);for(let i=0;i<ops.length;i++)for(let j=i+1;j<ops.length;j++)if(pos[i]>pos[j]&&!commute(ops[i],ops[j]))return false;return true}
function schedule(ops){let n=ops.length,remaining=Array.from({length:n},(_,i)=>i),order=[],P=[],before=ops.map((_,j)=>Array.from({length:j},(_,i)=>i).filter(i=>!commute(ops[i],ops[j]))),done=new Set(),r=rank(ops.map(o=>o.x)),scored=0;while(remaining.length){let candidates=[];for(let i of remaining){if(before[i].some(j=>!done.has(j)))continue;let p=extend(P,ops[i].x),f=rank(remaining.filter(j=>j!==i).map(j=>ops[j].x));candidates.push([p.length+f-r,i,p]);scored++}candidates.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);let [,i,p]=candidates[0];P=p;order.push(i);done.add(i);remaining=remaining.filter(j=>j!==i)}ok(verifyOrder(ops,order),"illegal schedule");return {order,scored}}
function span(rows){let a=new Set([0n]);for(let x of rows)for(let y of [...a])a.add(y^x);return a}
let seed=97371;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
let campaigns=0,comparisons=0,reordered=0,frontierChecks=0,zeroQueries=0,improved=0,worsened=0;
for(let n=1;n<=6;n++)for(let c=0;c<20;c++){
let ops=Array.from({length:10},()=>({x:BigInt(rnd(2**n)),z:BigInt(rnd(2**n)),p:rnd(4),c:[BigInt(rnd(5)-2),BigInt(rnd(3)-1)]})),A=direct(n,ops),s=schedule(ops),R=s.order.map(i=>ops[i]),B=direct(n,R);ok(A.every((a,i)=>eq(a,B[i])),"schedule changed amplitudes");reordered+=A.length;let p=compile(ops),q=compile(R);if(q.width<p.width)improved++;if(q.width>p.width)worsened++;
for(let j=0;j<=ops.length;j++){let P=span(ops.slice(0,j).map(o=>o.x)),F=span(ops.slice(j).map(o=>o.x));ok([...P].filter(v=>F.has(v)).length===2**p.w[j],"wrong intersection dimension");frontierChecks++}
for(let i=0;i<A.length;i++){let a=amplitude(ops,BigInt(i)),b=amplitude(R,BigInt(i));ok(eq(a.value,A[i])&&eq(b.value,A[i]),"wrong query");comparisons+=2;if(!nz(A[i]))zeroQueries++}campaigns++;
}
const bad=[{x:1n,z:0n,p:0,c:one},{x:0n,z:1n,p:0,c:one}];ok(!verifyOrder(bad,[1,0]),"noncommuting swap accepted");
let scales=[];
for(let n of [8,16,32,64,128,256]){
let ops=Array.from({length:2*n},(_,i)=>({x:bit(i%n),z:0n,p:0,c:[2n,0n]})),order=Array.from({length:n},(_,i)=>[i,i+n]).flat();ok(verifyOrder(ops,order),"pair order invalid");let R=order.map(i=>ops[i]),a=amplitude(R,0n),p=compile(ops);ok(p.width===n&&a.width===1&&a.peak===2&&eq(a.value,[5n**BigInt(n),0n]),"scale");let greedy=n<=16?schedule(ops):null;if(greedy)ok(compile(greedy.order.map(i=>ops[i])).width===1,"greedy failed");scales.push({n,insertions:2*n,orbitRank:p.r,originalFrontier:p.width,scheduledFrontier:a.width,peak:a.peak,visits:a.visits,greedyCandidates:greedy?.scored??null,result:a.value[0].toString()})
}
return {campaigns,comparisons,reordered,frontierChecks,zeroQueries,improved,worsened,noncommutingSwapRejected:true,scales}
};
console.log(JSON.stringify(experiment(), null, 2));
