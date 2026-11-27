"use strict";
function campaign(){
"use strict";
const ok=(b,m)=>{if(!b)throw Error(m)},bit=v=>1n<<BigInt(v-1),cmp=(a,b)=>a-b,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function meter(cap){return {work:0,tick(n=1){if(this.work+n>cap)throw Error("work");this.work+=n}}}
function valid(s){return s&&Number.isInteger(s.n)&&s.n>=1&&s.n<=256&&Array.isArray(s.clauses)&&s.clauses.length<=4096&&s.clauses.every(c=>Array.isArray(c)&&c.length<=3&&c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n))}
const holds=(C,x)=>C.every(c=>c.some(l=>Boolean(x&bit(Math.abs(l)))===(l>0)));
function order(a,b){return a.length-b.length||(a.join(",")<b.join(",")?-1:a.join(",")>b.join(",")?1:0)}
function normalize(C,M){
 let D=new Map();for(let c of C){M.tick(c.length+1);let a=[...new Set(c)].sort(cmp);if(a.some(l=>a.includes(-l)))continue;D.set(a.join(","),a)}
 let out=[];for(let a of [...D.values()].sort(order)){let drop=false;for(let b of out){M.tick(b.length+1);if(b.every(l=>a.includes(l))){drop=true;break}}if(!drop)out.push(a);if(!a.length)return [[]]}return out;
}
function project(C,v,M){
 let P=[],N=[];for(let c of C){M.tick(c.length+1);if(c.includes(v))P.push(c.filter(l=>l!==v));else if(c.includes(-v))N.push(c.filter(l=>l!==-v));else throw Error("bucket")}
 let R=[];for(let p of P)for(let n of N){M.tick(p.length+n.length+1);R.push([...p,...n]);if(R.length>4096)throw Error("pairs")}return normalize(R,M);
}
function independentProject(C,v,M){
 let R=[];for(let i=0;i<C.length;i++)for(let j=i+1;j<C.length;j++){M.tick();let a=C[i],b=C[j];if(a.includes(v)&&b.includes(-v)||a.includes(-v)&&b.includes(v)){let p=[...a,...b].filter(l=>Math.abs(l)!==v);M.tick(p.length+1);R.push(p)}}return normalize(R,M);
}
function signature(C,v,M){
 let V=[v,...[...new Set(C.flat().map(Math.abs))].filter(w=>w!==v).sort(cmp)];
 M.tick(C.reduce((n,c)=>n+c.length+1,0)+V.length);let index=new Map(V.map((w,i)=>[w,i+1]));
 let local=C.map(c=>c.map(l=>Math.sign(l)*index.get(Math.abs(l))).sort(cmp)).sort(order);
 return {V,C:local,key:JSON.stringify([V.length,local])}
}
function lift(R,V,M){return R.map(c=>{M.tick(c.length+1);return c.map(l=>Math.sign(l)*V[Math.abs(l)-1]).sort(cmp)}).sort(order)}
function ruleCheck(r,M){
 try{
 if(!r||!Number.isInteger(r.n)||r.n<1||r.n>7||!Array.isArray(r.C)||!Array.isArray(r.R)||r.C.length>128||r.R.length>128)return false;
 for(let [C,src] of [[r.C,true],[r.R,false]])for(let c of C){if(!Array.isArray(c)||c.length>7)return false;M.tick(c.length+1);if(c.some(l=>!Number.isInteger(l)||l===0||Math.abs(l)>r.n))return false;if(src?(!c.includes(1)&&!c.includes(-1)):c.some(l=>Math.abs(l)===1))return false}
 if(r.key!==JSON.stringify([r.n,r.C])||!eq(normalize(r.C,M),r.C)||!eq(normalize(r.R,M),r.R)||new Set(r.C.flat().map(Math.abs)).size!==r.n)return false;
 function sat(C,x){return C.every(c=>{M.tick(c.length+1);return c.some(l=>Boolean(x&(1<<(Math.abs(l)-1)))===(l>0))})}
 for(let x=0;x<2**r.n;x+=2)if(sat(r.R,x)!==(sat(r.C,x)||sat(r.C,x+1)))return false;return true
 }catch(e){if(e.message==="work")throw e;return false}
}
function admit(rules,M){let D=new Map();for(let r of rules){if(D.has(r.key)||!ruleCheck(r,M))throw Error("inventory");D.set(r.key,r)}return D}
function choose(C,rem,M,policy){
 if(policy==="forward")return rem[0];let p=new Map(),n=new Map();
 for(let c of C)for(let l of c){M.tick();let d=l>0?p:n,v=Math.abs(l);d.set(v,(d.get(v)||0)+1)}
 let best=null;for(let v of rem){M.tick();let a=p.get(v)||0,b=n.get(v)||0,score=a*b*10000+a+b;if(!best||score<best.score)best={v,score}}return best.v;
}
function bucket(C,v,M){let B=[],R=[];for(let c of C){M.tick(c.length+1);(c.includes(v)||c.includes(-v)?B:R).push(c)}return {B,R}}
function run(s,route,D=new Map(),train=false,cap=300000,policy="adaptive"){
 ok(valid(s),"source");let M=meter(cap),stages=[],hist=[],stats={hits:0,misses:0,learned:0,peak:0,pairStages:0,vocabStages:0};
 try{let C=normalize(s.clauses,M),rem=Array.from({length:s.n},(_,i)=>i+1);
 while(C.length&&C[0].length&&rem.length){
 stats.peak=Math.max(stats.peak,C.length);let v=choose(C,rem,M,policy);rem=rem.filter(w=>w!==v);let {B,R}=bucket(C,v,M);if(!B.length)continue;
 let Q=null,mode="resolution",key=null;
 if(route==="vocab"){
 let V=new Set(B.flat().map(Math.abs));M.tick(B.reduce((n,c)=>n+c.length+1,0));
 if(V.size<=7&&B.length<=128){let q=signature(B,v,M),r=D.get(q.key);
 if(r){stats.hits++}else{stats.misses++;if(train&&D.size<2048){let out=project(q.C,1,M);if(out.length<=128){let t={n:q.V.length,key:q.key,C:q.C,R:out};ok(ruleCheck(t,M),"new rule");D.set(t.key,t);stats.learned++;r=t}}}
 if(r){Q=lift(r.R,q.V,M);mode="vocab";key=q.key;stats.vocabStages++}
 }}
 if(Q===null){Q=project(B,v,M);stats.pairStages++}
 hist.push({v,B});stages.push({v,mode,key,Q});C=normalize([...R,...Q],M);if(C.length>4096)throw Error("clauses");
 }
 ok(!C.length||!C[0].length,"unfinished");let x=0n;if(!C.length){for(let {v,B} of hist.reverse()){M.tick(B.reduce((a,c)=>a+c.length+1,0));if(!holds(B,x)){x|=bit(v);ok(holds(B,x),"reconstruct")}}ok(holds(s.clauses,x),"witness")}
 return {status:C.length?"UNSAT":"SAT",witness:C.length?null:String(x),stages,stats:{...stats,work:M.work}};
 }catch(e){if(["work","pairs","clauses"].includes(e.message))return {status:"UNKNOWN",reason:e.message,completed:stages.length,stats:{...stats,work:M.work}};throw e}
}
function verify(s,c,D=new Map(),cap=12000000){
 let M=meter(cap);try{
 if(!valid(s)||!["SAT","UNSAT"].includes(c?.status)||!Array.isArray(c.stages)||c.stages.length>s.n)return {ok:false,work:M.work};let C=normalize(s.clauses,M),seen=new Set();
 for(let st of c.stages){
 if(!C.length||!C[0].length||!Number.isInteger(st.v)||st.v<1||st.v>s.n||seen.has(st.v))return {ok:false,work:M.work};seen.add(st.v);let {B,R}=bucket(C,st.v,M);if(!B.length)return {ok:false,work:M.work};let Q;
 if(st.mode==="vocab"){let q=signature(B,st.v,M),r=D.get(q.key);if(!r||st.key!==q.key||r.n!==q.V.length)return {ok:false,work:M.work};Q=lift(r.R,q.V,M)}
 else if(st.mode==="resolution"&&st.key===null)Q=independentProject(B,st.v,M);else return {ok:false,work:M.work};
 if(!eq(Q,st.Q))return {ok:false,work:M.work};C=normalize([...R,...Q],M);
 }
 if(c.status==="UNSAT")return {ok:C.length===1&&!C[0].length&&c.witness===null,work:M.work};
 if(C.length||typeof c.witness!=="string"||!/^(0|[1-9][0-9]*)$/.test(c.witness)||c.witness.length>bit(s.n+1).toString().length)return {ok:false,work:M.work};let x=BigInt(c.witness);M.tick(s.clauses.reduce((a,c)=>a+c.length+1,0));return {ok:x<bit(s.n+1)&&holds(s.clauses,x),work:M.work}
 }catch{return {ok:false,work:M.work}}
}
function summary(s,p,D=new Map(),train=false,cap=300000,policy="adaptive"){
 let c=run(s,p,D,train,cap,policy),v=c.status==="UNKNOWN"?{ok:false,work:0}:verify(s,c,D);return {status:v.ok?c.status:"UNKNOWN",reason:c.status==="UNKNOWN"?c.reason:v.ok?null:"checker",...c.stats,checker:v.work,completed:c.completed??c.stages.length}
}
function brute(s){for(let x=0n;x<bit(s.n+1);x++)if(holds(s.clauses,x))return "SAT";return "UNSAT"}
let seed=0x1243abn;function rand(n){seed^=seed<<13n;seed^=seed>>17n;seed^=seed<<5n;seed&=0xffffffffn;return Number(seed%BigInt(n))}
function gen(n,m){return {n,clauses:Array.from({length:m},()=>{let v=[];while(v.length<3){let i=1+rand(n);if(!v.includes(i))v.push(i)}return v.map(i=>rand(2)?i:-i)})}}
function heavy(neg){let C=[];for(let i=2;i<=7;i++)for(let j=i+1;j<=7;j++){C.push([1,neg?-i:i,j]);C.push([-1,-i,neg?-j:j])}return {n:7,clauses:C}}
let D=new Map(),training=[];seed=0x18a92bn;
for(let i=0;i<120;i++){let n=3+rand(6),s=gen(n,3+rand(28));let a=summary(s,"vocab",D,true);ok(a.status===brute(s),"train");training.push(a)}
for(let b of [0,1])training.push(summary(heavy(b),"vocab",D,true,300000,"forward"));
let rules=[...D.values()],admission=meter(12000000),frozen=admit(JSON.parse(JSON.stringify(rules)),admission);
let tamper=0,unchanged=0;for(let r of rules.slice(0,40)){let bad={...r,R:r.R.length?[]:[[]]};if(!eq(bad.R,r.R)&&!ruleCheck(bad,meter(1000000)))tamper++;else unchanged++}
let duplicateRefused=false;try{admit([...rules,rules[0]],meter(12000000))}catch{duplicateRefused=true}ok(duplicateRefused,"duplicate");
seed=0x1243abn;let small=0,smallUnsat=0,smallRefused=0,stageTamper=0;
for(let i=0;i<240;i++){let n=3+rand(6),s=gen(n,3+rand(28)),truth=brute(s);if(truth==="UNSAT")smallUnsat++;
for(let p of ["resolve","vocab"]){let c=run(s,p,frozen),v=c.status==="UNKNOWN"?{ok:false}:verify(s,c,frozen);if(c.status==="UNKNOWN"){smallRefused++;continue}ok(c.status===truth&&v.ok,"small");small++;
if(c.stages.length){let st=c.stages[0],bad={...c,stages:[{...st,Q:st.Q.length?[]:[[]]},...c.stages.slice(1)]};ok(!verify(s,bad,frozen).ok,"tamper stage");stageTamper++}}}
let dense=[];for(let i=0;i<12;i++){let s=gen(18,78),truth=brute(s),a=summary(s,"resolve"),b=summary(s,"vocab",frozen);for(let q of [a,b])if(q.status!=="UNKNOWN")ok(q.status===truth,"dense");dense.push({i,truth,resolve:a,vocab:b})}
let heldout=[];for(let i=0;i<16;i++){let s=gen(12+i%3,48+4*(i%4)),truth=brute(s),a=summary(s,"resolve"),b=summary(s,"vocab",frozen);for(let q of [a,b])if(q.status!=="UNKNOWN")ok(q.status===truth,"heldout");heldout.push({i,truth,resolve:a,vocab:b})}
let large=[];for(let n of [24,32,40])for(let i=0;i<4;i++){let s=gen(n,Math.floor(4.3*n)),a=summary(s,"resolve"),b=summary(s,"vocab",frozen);if(a.status!=="UNKNOWN"&&b.status!=="UNKNOWN")ok(a.status===b.status,"large");large.push({n,i,resolve:a,vocab:b})}
let combined=[];for(let k of [4,8,16,32]){let n=7*k,s={n,clauses:[]};for(let j=0;j<k;j++){let g=heavy(j%2),V=Array.from({length:7},(_,i)=>i*k+j+1);for(let c of g.clauses)s.clauses.push(c.map(l=>Math.sign(l)*V[Math.abs(l)-1]))}
let a=summary(s,"resolve",new Map(),false,3000000,"forward"),b=summary(s,"vocab",frozen,false,3000000,"forward");if(a.status!=="UNKNOWN"&&b.status!=="UNKNOWN")ok(a.status===b.status,"combined");combined.push({k,n,resolve:a,vocab:b})}
let reuse=[],permuted=[];for(let i=0;i<128;i++){
 let s=heavy(i%2),V=Array.from({length:7},(_,j)=>1+j*2+rand(2)),q={n:14,clauses:s.clauses.map(c=>c.map(l=>Math.sign(l)*V[Math.abs(l)-1]))};
 for(let j=q.clauses.length-1;j>0;j--){let k=rand(j+1);[q.clauses[j],q.clauses[k]]=[q.clauses[k],q.clauses[j]]}
 let a=summary(q,"resolve",new Map(),false,300000,"forward"),b=summary(q,"vocab",frozen,false,300000,"forward");ok(a.status===brute(s)&&b.status===a.status,"reuse");reuse.push({resolve:a,vocab:b});
 if(i<16){let P=[1,2,3,4,5,6,7];for(let j=P.length-1;j>0;j--){let k=rand(j+1);[P[j],P[k]]=[P[k],P[j]]}let t={n:7,clauses:s.clauses.map(c=>c.map(l=>Math.sign(l)*P[Math.abs(l)-1]))};let c=summary(t,"resolve",new Map(),false,300000,"forward"),d=summary(t,"vocab",frozen,false,300000,"forward");ok(c.status===brute(s)&&d.status===c.status,"permuted");permuted.push({resolve:c,vocab:d})}
}

function components(s,M){
 let parent=Array.from({length:s.n+1},(_,i)=>i);
 function root(v){while(parent[v]!==v){M.tick();v=parent[v]}return v}
 function join(a,b){a=root(a);b=root(b);if(a!==b)parent[Math.max(a,b)]=Math.min(a,b)}
 let empty=false,used=new Set();
 for(let c of s.clauses){M.tick(c.length+1);if(!c.length){empty=true;continue}let a=Math.abs(c[0]);for(let l of c){let v=Math.abs(l);used.add(v);join(a,v)}}
 if(empty)return [{V:[],s:{n:1,clauses:[[]]}}];
 let groups=new Map();for(let v of [...used].sort(cmp)){M.tick();let r=root(v);if(!groups.has(r))groups.set(r,{V:[],C:[]});groups.get(r).V.push(v)}
 for(let c of s.clauses){M.tick(c.length+1);groups.get(root(Math.abs(c[0]))).C.push(c)}
 return [...groups.values()].map(g=>{let d=new Map(g.V.map((v,i)=>[v,i+1]));M.tick(g.V.length+g.C.reduce((a,c)=>a+c.length+1,0));return {V:g.V,s:{n:g.V.length,clauses:g.C.map(c=>c.map(l=>Math.sign(l)*d.get(Math.abs(l))))}}});
}
function composed(s,p,D,cap=3000000){
 let M=meter(cap),C=components(s,M),formation=M.work,proofs=[],x=0n,hits=0,checker=0;
 try{
 for(let g of C){let r=run(g.s,p,D,false,cap-M.work,"forward");M.tick(r.stats.work);if(r.status==="UNKNOWN")return {status:"UNKNOWN",reason:r.reason,work:M.work,checker,hits,formation,components:C.length};
 hits+=r.stats.hits;proofs.push({V:g.V,receipt:r});if(r.status==="UNSAT")break;
 let y=BigInt(r.witness);for(let j=0;j<g.V.length;j++){M.tick();if(y&bit(j+1))x|=bit(g.V[j])}
 }
 // Independent outer partition checker: build clause ownership by exact
 // original-variable support and compare every translated clause.
 let V=meter(12000000),owner=new Map(),expected=[];
 for(let i=0;i<C.length;i++){let g=C[i];expected.push([]);for(let v of g.V){V.tick();ok(!owner.has(v),"overlap");owner.set(v,i)}}
 if(s.clauses.some(c=>!c.length)){ok(C.length===1&&C[0].s.clauses.length===1&&!C[0].s.clauses[0].length,"empty component")}
 else for(let c of s.clauses){V.tick(c.length+1);let i=owner.get(Math.abs(c[0]));ok(i!==undefined&&c.every(l=>owner.get(Math.abs(l))===i),"coverage");let g=C[i];expected[i].push(c.map(l=>Math.sign(l)*(g.V.indexOf(Math.abs(l))+1)))}
 if(!s.clauses.some(c=>!c.length))for(let i=0;i<C.length;i++)ok(eq(expected[i],C[i].s.clauses),"translated clauses");
 for(let i=0;i<proofs.length;i++){let g=C[i],p=proofs[i];ok(eq(p.V,g.V),"component binding");let q=verify(g.s,p.receipt,D,12000000-V.work);V.tick(q.work);ok(q.ok,"child proof")}
 let unsat=proofs.some(p=>p.receipt.status==="UNSAT");if(!unsat){ok(proofs.length===C.length&&holds(s.clauses,x),"composed witness");V.tick(s.clauses.reduce((a,c)=>a+c.length+1,0))}
 return {status:unsat?"UNSAT":"SAT",work:M.work,checker:V.work,hits,formation,components:C.length};
 }catch(e){if(e.message==="work")return {status:"UNKNOWN",reason:"work",work:M.work,checker,hits,formation,components:C.length};throw e}
}
let decomposed=[];
for(let k of [4,8,16,32]){
 let s={n:7*k,clauses:[]};
 for(let j=0;j<k;j++){let g=heavy(j%2),V=Array.from({length:7},(_,i)=>i*k+j+1);for(let c of g.clauses)s.clauses.push(c.map(l=>Math.sign(l)*V[Math.abs(l)-1]))}
 let a=composed(s,"resolve",new Map()),b=composed(s,"vocab",frozen);
 ok(a.status==="SAT"&&b.status==="SAT","decomposed");decomposed.push({k,n:s.n,resolve:a,vocab:b})
}

function totals(A){let T={};for(let p of ["resolve","vocab"])T[p]={solved:A.filter(x=>x[p].status!=="UNKNOWN").length,producer:A.reduce((a,x)=>a+x[p].work,0),checker:A.reduce((a,x)=>a+x[p].checker,0),hits:A.reduce((a,x)=>a+x[p].hits,0),misses:A.reduce((a,x)=>a+x[p].misses,0)};return T}
return {rules:rules.length,inventoryBytes:JSON.stringify(rules).length,trainingProducer:training.reduce((a,x)=>a+x.work,0),trainingChecker:training.reduce((a,x)=>a+x.checker,0),admissionWork:admission.work,tamper,unchanged,duplicateRefused,small,smallUnsat,smallRefused,stageTamper,dense,heldout,large,combined,reuse,permuted,decomposed,totals:{dense:totals(dense),heldout:totals(heldout),large:totals(large),reuse:totals(reuse),permuted:totals(permuted)},ruleInventory:rules};
}
console.log(JSON.stringify(campaign(),null,2));
