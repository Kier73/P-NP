const prepared=require('../src/prepared.js');
const temporal=require('../src/temporal.js');
const bridge=require('../src/transition.js');
function campaign(P,T,B){
const ok=(x,m)=>{if(!x)throw Error(m)},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),goals=["decision","count","partition","min-cost"];
let seed=31761,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
function brute(s,B,g){let d=s.domains,a=Array(d.length).fill(0),n=B.reduce((z,i)=>z*d[i],1),R=Array(n).fill(g==="min-cost"?null:0n);
 function rec(i){if(i<d.length){for(let j=0;j<d[i];j++){a[i]=j;rec(i+1)}return}if(s.affine.some(e=>e.vars.reduce((v,j)=>v^a[j],0)!==e.rhs))return;let p=1n,c=0n;for(let f of s.factors){let k=0,m=1;for(let v of f.scope){k+=m*a[v];m*=d[v]}let x=f.cells[k];if(x===null)return;p*=BigInt(x);c+=BigInt(x)}let k=0,m=1;for(let v of B){k+=m*a[v];m*=d[v]}if(g==="min-cost")R[k]=R[k]===null||c<R[k]?c:R[k];else if(g==="decision")R[k]=1n;else R[k]+=g==="count"?1n:p}rec(0);return R.map(x=>x===null?null:String(x))}
let differential=0,changed=0,tamper=0,refusals=0;
for(let n=2;n<=7;n++)for(let t=0;t<12;t++){
 let domains=Array.from({length:n},()=>rnd(3)?2:3),affine=[],b=domains.flatMap((x,i)=>x===2?[i]:[]);
 for(let j=0;j<rnd(4);j++)affine.push({vars:b.filter(()=>rnd(2)),rhs:rnd(2)});
 let factors=Array.from({length:1+rnd(6)},()=>{let scope=Array.from({length:n},(_,i)=>i).filter(()=>rnd(3)===0).slice(0,3);return {scope,cells:Array.from({length:scope.reduce((a,i)=>a*domains[i],1)},()=>rnd(5)===0?null:String(rnd(7)-3))}});
 let s={kind:"relations",domains,affine,factors},B=t%2?[0]:[],c=P.prepare(s,B);
 if(c.status==="UNKNOWN"){ok(c.reason==="dependent-boundary","unexpected refusal");refusals++;continue}
 ok(P.verifyPlan(s,c.plan),"plan");let h=P.open(s,c.plan),s2=JSON.parse(JSON.stringify(s));s2.factors[0].cells[0]=s2.factors[0].cells[0]==="7"?"8":"7";
 for(let g of goals){let r=h.query(s,g);ok(r.status==="exact"&&same(r.values,brute(s,B,g))&&P.verifyObservation(s,c.plan,r),"boundary differential");let q=h.query(s2,g);ok(q.status==="exact"&&same(q.values,brute(s2,B,g))&&P.verifyObservation(s2,c.plan,q),"update differential");let repeat=h.query(s2,g);ok(repeat.computed===0&&same(repeat.values,q.values),"cache");differential++;changed++;
 let bad={...q,values:q.values.map((v,i)=>i===0?(v==="0"?"1":"0"):v)};ok(!P.verifyObservation(s2,c.plan,bad),"forged result");tamper++}
 let p=JSON.parse(JSON.stringify(c.plan));if(p.nodes.length){p.nodes.at(-1).inputs=[];if(c.plan.nodes.at(-1).inputs.length){ok(!P.verifyPlan(s,p),"forged dag");tamper++}}else{p.chart.contradiction="0";ok(!P.verifyPlan(s,p),"forged contradiction");tamper++}
}
let n=128,s={kind:"relations",domains:Array(n).fill(2),affine:[],factors:Array.from({length:n},(_,i)=>({scope:[i],cells:["1","2"]}))},c=P.prepare(s,[]),h=P.open(s,c.plan),a=h.query(s,"partition"),s2=JSON.parse(JSON.stringify(s));s2.factors[17].cells[1]="5";let q=h.query(s2,"partition"),repeat=h.query(s2,"partition");ok(a.values[0]===String(3n**128n)&&q.values[0]===String(6n*3n**127n)&&P.verifyObservation(s2,c.plan,q),"incremental large");ok(q.computed===3&&repeat.computed===0,"reuse count");let other=h.query(s2,"count");ok(other.values[0]===String(1n<<128n),"cross intention");
let step={kind:"relations",domains:[3,3,2,2],affine:[{vars:[2,3],rhs:0}],factors:[{scope:[0,1,3],cells:Array.from({length:18},(_,i)=>{let x=i%3,y=Math.floor(i/3)%3,b=Math.floor(i/9);return y===(x+b)%3||y===(x+2)%3?String((x+2*y+b)%7-3):null})}]};
let pc=P.prepare(step,[0,1]),H=P.open(step,pc.plan),records=[],time=(1n<<128n)+12345n;
function multiply(X,Y,g,mod=null){let n=X.length,Z=Array.from({length:n},()=>Array(n).fill(g==="min-cost"?null:0n));for(let i=0;i<n;i++)for(let j=0;j<n;j++)for(let k=0;k<n;k++){let a=X[i][k],b=Y[k][j];if(g==="min-cost"){if(a!==null&&b!==null){let z=a+b;if(Z[i][j]===null||z<Z[i][j])Z[i][j]=z}}else if(g==="decision")Z[i][j]=Z[i][j]||a&&b?1n:0n;else{Z[i][j]+=a*b;if(mod)Z[i][j]=(Z[i][j]%mod+mod)%mod}}return Z}
for(let g of goals){let r=H.query(step,g);ok(P.verifyObservation(step,pc.plan,r)&&same(r.values,brute(step,[0,1],g)),"step kernel");let K=Array.from({length:3},(_,i)=>Array.from({length:3},(_,j)=>r.values[i+3*j])),mode=g==="count"||g==="partition"?g+"-mod":g,opt=mode.endsWith("-mod")?{modulus:"1000000007"}:{},J=T.open(K,mode,opt);let small=J.jump("12");let ref=K.map(row=>row.map(x=>x===null?null:BigInt(x)));let R=ref;for(let i=1;i<12;i++)R=multiply(R,ref,g,opt.modulus?BigInt(opt.modulus):null);ok(small.status==="exact"&&T.verify(K,small)&&same(small.matrix,R.map(row=>row.map(x=>x===null?null:String(x)))),"short jump");
 let big=J.jump(String(time));ok(big.status==="exact"&&T.verify(K,big),"huge jump");let again=J.jump(String(time+1n));ok(again.status==="exact"&&T.verify(K,again)&&again.metrics.builtPowers===0,"reused powers");let forged={...big,matrix:big.matrix.map((r,i)=>r.map((v,j)=>i===0&&j===0?(v==="0"?"1":"0"):v))};ok(!T.verify(K,forged),"forged time");tamper++;records.push({goal:mode,kernel:K,time:String(time),entry:big.matrix[0][1],metrics:big.metrics,repeatMetrics:again.metrics})}
let link=B.openTransition(step,pc.plan,"count-mod",{modulus:"1000000007"}),lr=link.jump(String(time));ok(link.status==="prepared"&&B.verifyTransition(step,pc.plan,lr),"linked temporal receipt");let badLink=JSON.parse(JSON.stringify(lr));badLink.boundaryObservation.values[0]="100";ok(!B.verifyTransition(step,pc.plan,badLink),"invalid link");tamper++;
let exact=T.open([["2"]],"count",{bits:4096}).jump(String(time));ok(exact.status==="UNKNOWN"&&exact.reason==="bit-budget","huge count accepted");let delayed=T.open([["1"]],"count").jump(String(time));ok(delayed.status==="exact"&&delayed.matrix[0][0]==="1","large constant count");
let s5={coeff:["1","-2","2","-2","-4"],initial:["-3","1","-2","5","-1"]};
let proof=T.exclude(s5,[2,3],5000);ok(proof.status==="proved-no-zero"&&proof.orbits.length===2&&T.verifyExclusion(s5,proof),"Skolem proof");
let seq=s5.initial.map(BigInt);for(let i=5;i<9;i++)seq.push(s5.coeff.reduce((a,c,j)=>a+BigInt(c)*seq[i-5+j],0n));
function det(A){if(!A.length)return 1n;return A[0].reduce((x,v,i)=>x+(i%2?-1n:1n)*v*det(A.slice(1).map(row=>row.filter((_,j)=>j!==i))),0n)}
let hankel=det(Array.from({length:5},(_,i)=>seq.slice(i,i+5)));ok(hankel!==0n,"not true order five");
let tampered=JSON.parse(JSON.stringify(proof));tampered.orbits[0].states[0][0]^=1;ok(!T.verifyExclusion(s5,tampered),"corrupt orbit");tamper++;
let unknown=T.exclude({coeff:["-1","2"],initial:["-1000","-999"]},[2,3,5,7],5000);ok(unknown.status==="UNKNOWN","actual zero excluded");
let C=T.companion(s5),timeMod=T.open(C,"partition-mod",{modulus:"1000000007"}).jump(String(time));ok(T.verify(C,timeMod),"recurrence jump");let observed=timeMod.matrix[0].reduce((a,v,i)=>a+BigInt(v)*BigInt(s5.initial[i]),0n);observed=(observed%1000000007n+1000000007n)%1000000007n;
let tail={coeff:["-3","-1","-3","-1","3"],initial:["-6","1","4","4","4"]},tailProof=T.exclude(tail,[3,5],5000);ok(tailProof.status==="proved-no-zero"&&T.verifyExclusion(tail,tailProof)&&tailProof.orbits.some(o=>o.mu>0),"transient exclusion");
return {differential,changed,tamper,dependentBoundaryRefusals:refusals,incremental:{variables:n,planWork:c.work,admissionWork:h.admissionWork,initial:{work:a.work,computed:a.computed},updated:{work:q.work,computed:q.computed,reused:q.reused},repeat:{work:repeat.work,computed:repeat.computed,reused:repeat.reused},newIntention:{work:other.work,computed:other.computed}},time:{planWork:pc.work,linkedReceiptVerified:true,records,exactHugeCount:exact.status,constantHugeCount:delayed.matrix[0][0]},skolem:{source:s5,hankelDeterminant:String(hankel),certificate:proof,zeroTimes:proof.orbits.map(o=>({modulus:o.modulus,mu:o.mu,period:o.period,zeros:o.states.flatMap((x,i)=>x[0]===0?[i]:[])})),actualZeroControl:unknown.status,hugeTimeResidue:String(observed),transientCertificate:tailProof}}
}
console.log(JSON.stringify(campaign(prepared,temporal,bridge),null,2));
