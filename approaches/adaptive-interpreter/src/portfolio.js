// SG-011: source-bound, intention-qualified portfolio.
function makePortfolio(){
"use strict";
const bit=i=>1n<<BigInt(i),pop=x=>{let n=0;while(x){x&=x-1n;n++}return n},par=x=>pop(x)%2;
const canon=c=>[...new Set(c)].sort((a,b)=>a-b),key=c=>canon(c).join(","),taut=c=>c.some(x=>c.includes(-x));
const lit=(x,l)=>Boolean(x&bit(Math.abs(l)-1))===(l>0),accept=(C,x)=>C.every(c=>c.some(l=>lit(x,l)));
const sum=a=>a.reduce((s,x)=>s+x,0n),fact=n=>{let x=1n;for(let i=2;i<=n;i++)x*=BigInt(i);return x};
function valid(s){if(!s||!Number.isInteger(s.n)||s.n<1)return false;
if(s.kind==="cnf")return s.n<=8192&&Array.isArray(s.clauses)&&s.clauses.length<=200000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=128&&c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n));
if(s.kind==="matrix")return s.n<=256&&Array.isArray(s.entries)&&s.entries.length===s.n&&s.entries.every(r=>Array.isArray(r)&&r.length===s.n&&r.every(x=>typeof x==="string"&&/^(0|-?[1-9][0-9]{0,39})$/.test(x)));
return false}
const binding=s=>JSON.stringify(s.kind==="cnf"?{kind:s.kind,n:s.n,clauses:s.clauses}:{kind:s.kind,n:s.n,entries:s.entries});
function meter(limit){return {work:0,charge(n=1){if(this.work+n>limit)throw Error("budget");this.work+=n}}}
function normalize(C){return [...new Map(C.map(c=>canon(c)).filter(c=>!taut(c)).map(c=>[key(c),c])).values()]}
function xorRecognize(s,M){let groups=new Map();for(let c of normalize(s.clauses)){M.charge(c.length+1);let v=c.map(Math.abs).sort((a,b)=>a-b);if(!v.length||v.length>3)return null;let k=v.join(","),g=groups.get(k)||{v,C:[]};g.C.push(c);groups.set(k,g)}
let E=[];for(let {v,C} of groups.values()){let vals=[];for(let x=0;x<2**v.length;x++){M.charge(C.length*v.length);if(C.every(c=>c.some(l=>Boolean(x>>v.indexOf(Math.abs(l))&1)===(l>0))))vals.push(x)}
if(vals.length!==2**(v.length-1)||vals.some(x=>par(BigInt(x))!==par(BigInt(vals[0]))))return null;E.push({vars:v,rhs:par(BigInt(vals[0]))})}return E}
function solveXor(s,goal,M){let E=xorRecognize(s,M);if(!E)return null;let P=new Map();for(let i=0;i<E.length;i++){let row=E[i].vars.reduce((x,j)=>x|bit(j-1),0n),rhs=E[i].rhs,w=bit(i);while(row){M.charge();let k=row.toString(2).length-1;if(!P.has(k)){P.set(k,{row,rhs,w});break}let p=P.get(k);row^=p.row;rhs^=p.rhs;w^=p.w}if(!row&&rhs)return {method:"xor",value:"0",decision:"UNSAT",proof:{equations:E,dependency:w.toString()}}}
let x=0n;for(let [k,p] of [...P].sort((a,b)=>a[0]-b[0]))if(par(p.row&x)!==p.rhs)x|=bit(k);return {method:"xor",value:goal==="count"?(bit(s.n-P.size)).toString():null,decision:"SAT",proof:{equations:E,witness:x.toString()}}}
function hall(s,M){let C=normalize(s.clauses),active=new Map(C.map((c,i)=>[i,c])),trace=[],removed=[],next=C.length;
// Maintain the exact active occurrence index; only changed variables need reconsideration.
const pos=new Map(),neg=new Map(),queue=[],queued=new Set();
function incidence(id,c,add){for(const l of c){M.charge();const m=l>0?pos:neg,v=Math.abs(l);let a=m.get(v);if(add){if(!a){a=new Set();m.set(v,a)}a.add(id)}else{if(!a||!a.delete(id))throw Error("incidence mismatch");if(!a.size)m.delete(v)}}}
function eligible(v){M.charge();if(pos.get(v)?.size===1&&neg.get(v)?.size===1&&!queued.has(v)){queue.push(v);queued.add(v)}}
for(const [id,c] of active)incidence(id,c,true);
for(const v of pos.keys())eligible(v);
for(let at=0;at<queue.length;at++){
 const v=queue[at];queued.delete(v);M.charge();
 if(pos.get(v)?.size!==1||neg.get(v)?.size!==1)continue;
 const a=pos.get(v).values().next().value,b=neg.get(v).values().next().value;
 const ca=active.get(a),cb=active.get(b),r=canon([...ca.filter(l=>l!==v),...cb.filter(l=>l!==-v)]);
 M.charge(ca.length+cb.length+r.length);
 if(r.length>128||taut(r))continue;
 trace.push({a,b,v,id:next,clause:r});removed.push({v,ca,cb});
 incidence(a,ca,false);incidence(b,cb,false);active.delete(a);active.delete(b);
 active.set(next,r);incidence(next++,r,true);
 for(const w of new Set([...ca,...cb].map(Math.abs)))eligible(w);
}
let D=[...active].filter(([,c])=>c.length&&c.every(l=>l>0));if(!D.length)return null;let used=new Set();for(let [,c] of D)for(let v of c){if(used.has(v))return null;used.add(v)}
let adj=new Map([...used].map(v=>[v,new Set()]));for(let [,c] of active){M.charge();if(c.length===2&&c.every(l=>l<0&&used.has(-l))){adj.get(-c[0]).add(-c[1]);adj.get(-c[1]).add(-c[0])}}
let pending=new Set(used),G=[];while(pending.size){let first=pending.values().next().value,q=[first];pending.delete(first);for(let i=0;i<q.length;i++)for(let v of adj.get(q[i])){M.charge();if(pending.delete(v))q.push(v)}if(q.some(v=>adj.get(v).size!==q.length-1))return null;G.push(q)}
let owner=new Map();G.forEach((g,i)=>g.forEach(v=>owner.set(v,i)));let edges=D.map(([,c])=>[...new Set(c.map(v=>owner.get(v)))]),right=new Map(),left=new Map();
for(let root=0;root<D.length;root++){let parents=new Map([[root,null]]),seen=new Set(),q=[root],end=null;for(let i=0;i<q.length&&!end;i++){let u=q[i];for(let v of edges[u]){M.charge();if(seen.has(v))continue;seen.add(v);if(!right.has(v)){end=[u,v];break}let w=right.get(v);if(!parents.has(w)){parents.set(w,[u,v]);q.push(w)}}}
if(!end){let ds=[...parents.keys()].map(u=>D[u]),chosen=new Set(ds.flatMap(([,c])=>c)),gs=[...seen].map(v=>G[v].filter(x=>chosen.has(x))).filter(g=>g.length);return {method:"hall-resolution",decision:"UNSAT",value:null,proof:{trace,demands:ds.map(([i])=>i),groups:gs}}}
let [u,v]=end;for(;;){right.set(v,u);left.set(u,v);let z=parents.get(u);if(z===null)break;[u,v]=z}}
let x=0n;for(let [u,v] of left)x|=bit(D[u][1].find(l=>owner.get(l)===v)-1);
for(let {v,ca,cb} of removed.reverse()){let must=ca.filter(l=>l!==v).every(l=>!lit(x,l));if(must)x|=bit(v-1);else x&=~bit(v-1)}
if(accept(s.clauses,x))return {method:"hall-resolution",decision:"SAT",value:null,proof:{witness:x.toString(),trace}};return null}
function masks(C){return C.map(c=>c.reduce((a,l)=>a|bit(Math.abs(l)-1),0n))}
function frontier(s,goal,M,width){let C=s.clauses,A=new Map([[0n,1n]]),S=masks(C),F=Array(C.length+1).fill(0n),past=0n,peak=1;for(let i=C.length-1;i>=0;i--)F[i]=F[i+1]|S[i];for(let j=0;j<C.length;j++){let fresh=S[j]&~past,open=past&F[j];if(pop(open|fresh)>width)throw Error("width");let B=new Map(),xs=[0n];for(let v=fresh;v;v&=v-1n){let b=v&-v;xs=xs.concat(xs.map(x=>x|b))}for(let [x,c] of A)for(let y of xs){M.charge(C[j].length+1);let z=x|y;if(C[j].some(l=>lit(z,l))){let k=z&F[j+1];B.set(k,(B.get(k)||0n)+c)}}A=B;past|=S[j];peak=Math.max(peak,A.size)}let count=(A.get(0n)||0n)*bit(s.n-pop(past));return {method:"frontier-count",decision:count?"SAT":"UNSAT",value:count.toString(),proof:{peak}}}
function dpll(s,M){let C=s.clauses;function rec(x,assigned){let v=0,all=true;for(let c of C){M.charge(c.length+1);if(c.some(l=>assigned&bit(Math.abs(l)-1)&&lit(x,l)))continue;all=false;let free=c.filter(l=>!(assigned&bit(Math.abs(l)-1)));if(!free.length)return {node:{conflict:true}};if(free.length===1){let l=free[0],b=bit(Math.abs(l)-1),r=rec(l>0?x|b:x,assigned|b);return r.witness!==undefined?r:{node:{unit:l,child:r.node}}}if(!v)v=Math.abs(free[0])}if(all)return {witness:x};let b=bit(v-1),l=rec(x,assigned|b);if(l.witness!==undefined)return l;let r=rec(x|b,assigned|b);if(r.witness!==undefined)return r;return {node:{branch:v,zero:l.node,one:r.node}}}
if(s.n>256)return null;let r=rec(0n,0n);return {method:"dpll",decision:r.witness!==undefined?"SAT":"UNSAT",value:null,proof:r.witness!==undefined?{witness:r.witness.toString()}:{tree:r.node}}}
function lowRank(s,M){let A=s.entries.map(r=>r.map(BigInt)),n=s.n,i=-1,j=-1;outer:for(let a=0;a<n;a++)for(let b=0;b<n;b++){M.charge();if(A[a][b]){i=a;j=b;break outer}}if(i<0)return {method:"low-rank",value:"0",proof:{D:"1",U:A.map(()=>[]),V:A.map(()=>[])}};
let D=A[i][j],k=-1,l=-1;outer:for(let a=0;a<n;a++)for(let b=0;b<n;b++){M.charge();if(D*A[a][b]!==A[a][j]*A[i][b]){k=a;l=b;break outer}}
let U,V;if(k<0){U=A.map(r=>[r[j]]);V=A[i].map(x=>[x])}else{D=A[i][j]*A[k][l]-A[i][l]*A[k][j];U=A.map(r=>[r[j],r[l]]);V=A[i].map((x,b)=>[A[k][l]*x-A[i][l]*A[k][b],A[i][j]*A[k][b]-A[k][j]*x]);for(let a=0;a<n;a++)for(let b=0;b<n;b++){M.charge();if(D*A[a][b]!==U[a][0]*V[b][0]+U[a][1]*V[b][1])return null}}
function poly(rows){let p=[1n];for(let [a,b] of rows){let q=Array(p.length+1).fill(0n);for(let k=0;k<p.length;k++){M.charge(2);q[k]+=a*p[k];q[k+1]+=b*p[k]}p=q}return p}
let num;M.charge(3*n);if(U[0].length===1)num=fact(n)*U.reduce((a,r)=>a*r[0],1n)*V.reduce((a,r)=>a*r[0],1n);else{let a=poly(U),b=poly(V);num=sum(a.map((x,k)=>x*b[k]*fact(k)*fact(n-k)))}let den=D**BigInt(n);if(num%den)throw Error("bad division");return {method:"low-rank",value:String(num/den),proof:{D:String(D),U:U.map(r=>r.map(String)),V:V.map(r=>r.map(String))}}}
function permFrontier(s,M,width){let A=s.entries.map(r=>r.map(BigInt)),n=s.n,S=A.map(r=>r.reduce((m,v,j)=>v?m|bit(j):m,0n)),F=Array(n+1).fill(0n);for(let i=n-1;i>=0;i--)F[i]=F[i+1]|S[i];if(pop(F[0])<n)return {method:"permanent-frontier",value:"0",proof:{peak:0}};let P=0n,D=new Map([[0n,1n]]),peak=1;for(let i=0;i<n;i++){if(pop((P&F[i])|S[i])>width)throw Error("width");let B=new Map(),close=F[i]&~F[i+1];for(let [x,c] of D)for(let j=0;j<n;j++)if(A[i][j]){M.charge();let b=bit(j);if(x&b)continue;let y=x|b;if((y&close)!==close)continue;let k=y&F[i+1];B.set(k,(B.get(k)||0n)+c*A[i][j])}D=B;P|=S[i];peak=Math.max(peak,D.size)}return {method:"permanent-frontier",value:String(D.get(0n)||0n),proof:{peak}}}
function verify(s,goal,r,budget=10000000,telemetry=null){let M=meter(budget);try{
if(!valid(s)||!(s.kind==="cnf"?["decision","count"].includes(goal):goal==="permanent")||!r||r.source!==binding(s)||r.goal!==goal||r.status!=="exact")return false;M.charge(s.kind==="cnf"?s.clauses.reduce((a,c)=>a+c.length+1,0):s.n*s.n);let p=r.proof||{},v=r.value;
const integer=x=>typeof x==="string"&&/^(0|-?[1-9][0-9]*)$/.test(x),witness=()=>integer(p.witness)&&BigInt(p.witness)>=0n&&BigInt(p.witness)<bit(s.n)&&accept(s.clauses,BigInt(p.witness));
if(s.kind==="cnf"&&goal==="decision"&&r.decision==="SAT"&&["hall-resolution","dpll","xor"].includes(r.method))return v===null&&witness();
if(s.kind==="cnf"&&r.method==="xor"){if(!Array.isArray(p.equations)||p.equations.length>s.clauses.length)return false;let groups=new Map();for(let c of normalize(s.clauses)){let k=c.map(Math.abs).sort((a,b)=>a-b).join(",");let a=groups.get(k)||[];a.push(c);groups.set(k,a)}let rows=[];for(let e of p.equations){if(!Array.isArray(e.vars)||!e.vars.length||e.vars.length>3||!e.vars.every((x,i)=>Number.isInteger(x)&&x>0&&x<=s.n&&(!i||x>e.vars[i-1]))||![0,1].includes(e.rhs))return false;let k=e.vars.join(","),C=groups.get(k);if(!C)return false;groups.delete(k);for(let x=0;x<2**e.vars.length;x++){M.charge(C.length*e.vars.length);if(C.every(c=>c.some(l=>Boolean(x>>e.vars.indexOf(Math.abs(l))&1)===(l>0)))!==(par(BigInt(x))===e.rhs))return false}rows.push([e.vars.reduce((x,j)=>x|bit(j-1),0n),e.rhs])}if(groups.size)return false;
if(r.decision==="UNSAT"){if(!integer(p.dependency))return false;let w=BigInt(p.dependency);if(w<=0n||w>=bit(rows.length))return false;let a=0n,b=0;rows.forEach(([x,y],i)=>{if(w&bit(i)){a^=x;b^=y}});return !a&&b===1&&v==="0"}
let P=new Map();for(let [x,b] of rows){while(x){M.charge();let k=x&-x;if(!P.has(k)){P.set(k,[x,b]);break}let [y,c]=P.get(k);x^=y;b^=c}if(!x&&b)return false}return r.decision==="SAT"&&witness()&&v===String(bit(s.n-P.size))}
if(s.kind==="cnf"&&goal==="decision"&&r.method==="hall-resolution"&&r.decision==="UNSAT"&&v===null){let C=normalize(s.clauses);if(!Array.isArray(p.trace)||p.trace.length>s.n||!Array.isArray(p.demands)||!Array.isArray(p.groups))return false;for(let t of p.trace){M.charge();if(t.id!==C.length||!Number.isInteger(t.a)||!Number.isInteger(t.b)||t.a<0||t.b<0||t.a>=C.length||t.b>=C.length||!Number.isInteger(t.v)||t.v<1||t.v>s.n||!C[t.a].includes(t.v)||!C[t.b].includes(-t.v))return false;let c=canon([...C[t.a].filter(l=>l!==t.v),...C[t.b].filter(l=>l!==-t.v)]);if(key(c)!==key(t.clause))return false;C.push(c)}
let ds=p.demands.map(i=>C[i]);if(ds.some(c=>!c||!c.length||c.some(l=>l<=0))||p.groups.length>=ds.length||p.groups.some(g=>!Array.isArray(g)||!g.length))return false;let a=ds.flat(),b=p.groups.flat();if(new Set(a).size!==a.length||a.slice().sort((x,y)=>x-y).join(",")!==b.slice().sort((x,y)=>x-y).join(","))return false;let known=new Set(C.map(key));for(let g of p.groups)for(let i=0;i<g.length;i++)for(let j=i+1;j<g.length;j++){M.charge();if(!known.has(key([-g[i],-g[j]])))return false}return true}
if(s.kind==="cnf"&&goal==="decision"&&r.method==="dpll"&&r.decision==="UNSAT"&&v===null){function check(t,x,a){M.charge();if(!t||typeof t!=="object")return false;let residual=s.clauses.filter(c=>!c.some(l=>a&bit(Math.abs(l)-1)&&lit(x,l))).map(c=>c.filter(l=>!(a&bit(Math.abs(l)-1))));M.charge(s.clauses.reduce((n,c)=>n+c.length+1,0));if(t.conflict===true)return residual.some(c=>!c.length);if(Number.isInteger(t.unit)){let l=t.unit;if(!residual.some(c=>c.length===1&&c[0]===l))return false;let b=bit(Math.abs(l)-1);return check(t.child,l>0?x|b:x,a|b)}let j=t.branch;if(!Number.isInteger(j)||j<1||j>s.n)return false;let b=bit(j-1);return !(a&b)&&check(t.zero,x,a|b)&&check(t.one,x|b,a|b)}return check(p.tree,0n,0n)}
// independent Fourier verifier, not the Boolean-state frontier producer
if(s.kind==="cnf"&&r.method==="frontier-count"){if(!integer(v)||s.n>8192)return false;let C=normalize(s.clauses),S=masks(C),F=Array(C.length+1).fill(0n),A=new Map([[0n,1n]]),exp=0;for(let i=C.length-1;i>=0;i--)F[i]=F[i+1]|S[i];for(let i=0;i<C.length;i++){let c=C[i],k=c.length;if(k>12)return false;exp+=k;let terms=[[0n,bit(k)-1n]];for(let t=1;t<2**k;t++){let u=0n,a=-1n;for(let j=0;j<k;j++)if(t>>j&1){u|=bit(Math.abs(c[j])-1);a*=BigInt(Math.sign(c[j]))}terms.push([u,a])}let B=new Map();for(let [x,a] of A)for(let [u,b] of terms){M.charge();let y=x^u;if(y&~F[i+1])continue;B.set(y,(B.get(y)||0n)+a*b)}A=new Map([...B].filter(([,a])=>a!==0n))}let q=(A.get(0n)||0n)*bit(s.n),d=bit(exp);return q>=0n&&q%d===0n&&v===String(q/d)&&r.decision===(q?"SAT":"UNSAT")}
if(s.kind==="matrix"&&goal==="permanent"&&integer(v)){let A=s.entries.map(r=>r.map(BigInt)),n=s.n;
if(r.method==="low-rank"){if(!integer(p.D)||!Array.isArray(p.U)||!Array.isArray(p.V)||p.U.length!==n||p.V.length!==n)return false;let d=BigInt(p.D),k=p.U[0].length;if(!d||k>2||![...p.U,...p.V].every(a=>Array.isArray(a)&&a.length===k&&a.every(integer)))return false;let U=p.U.map(a=>a.map(BigInt)),V=p.V.map(a=>a.map(BigInt));for(let i=0;i<n;i++)for(let j=0;j<n;j++){M.charge();if(d*A[i][j]!==sum(U[i].map((x,l)=>x*V[j][l])))return false}
function poly(rows){if(!rows.length)return [1n];if(rows.length===1)return rows[0].slice();let h=rows.length>>1,a=poly(rows.slice(0,h)),b=poly(rows.slice(h)),z=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++){M.charge();z[i+j]+=a[i]*b[j]}return z}
let num=0n;if(k){let a=poly(U),b=poly(V);num=sum(a.map((x,i)=>x*b[i]*fact(i)*fact(n-i)))}return num===BigInt(v)*d**BigInt(n)}
if(r.method==="permanent-frontier"){ // independent XOR coefficient semantics
let S=A.map(row=>row.reduce((s,v,j)=>v?s|bit(j):s,0n)),F=Array(n+1).fill(0n);for(let i=n-1;i>=0;i--)F[i]=F[i+1]|S[i];let target=bit(n)-1n;if(target&~F[0])return v==="0";let D=new Map([[0n,1n]]);for(let i=0;i<n;i++){let B=new Map(),close=F[i]&~F[i+1];for(let [x,c] of D)for(let j=0;j<n;j++)if(A[i][j]){M.charge();let y=x^bit(j);if((y&close)!==close)continue;let k=y&F[i+1];B.set(k,(B.get(k)||0n)+c*A[i][j])}D=B}return v===String(D.get(0n)||0n)}}
return false}catch{return false}finally{if(telemetry)telemetry.work=M.work}}
function run(s,goal,options={}){if(!valid(s)||!(s.kind==="cnf"?["decision","count"].includes(goal):goal==="permanent"))throw Error("source or intention");let {work=3000000,width=12,verification=10000000}=options;if(!Number.isSafeInteger(work)||work<0||work>20000000||!Number.isInteger(width)||width<0||width>16||!Number.isSafeInteger(verification)||verification<0||verification>20000000)throw Error("budget");let attempts=[],remaining=work,source=binding(s);
let methods=s.kind==="matrix"?[["low-rank",lowRank],["permanent-frontier",(s,m)=>permFrontier(s,m,width)]]:[["xor",(s,m)=>solveXor(s,goal,m)],...(goal==="decision"?[["hall-resolution",hall]]:[]),["frontier-count",(s,m)=>frontier(s,goal,m,width)],...(goal==="decision"?[["dpll",dpll]]:[])];
for(let [name,fn] of methods){if(!remaining)break;let M=meter(remaining),r=null,reason="not-applicable",audit={work:0};try{M.charge(s.kind==="cnf"?s.clauses.reduce((a,c)=>a+c.length+1,0):s.n*s.n);r=fn(s,M)}catch(e){if(!["budget","width"].includes(e.message))throw e;reason=e.message}remaining=Math.max(0,remaining-M.work);if(r){r={...r,source,goal,status:"exact"};if(verify(s,goal,r,verification,audit)){attempts.push({method:name,work:M.work,verificationWork:audit.work,status:"verified"});return {...r,attempts}}reason="verification-refused"}attempts.push({method:name,work:M.work,verificationWork:audit.work,status:reason});if(reason==="budget")break}
return {source,goal,status:"UNKNOWN",value:null,decision:goal==="permanent"?undefined:"UNKNOWN",attempts}}
// A proposal is not an admitted decision. Expose the existing Hall
// language without invoking unrelated portfolio fallbacks.
function proposeHall(s,{work=1000000}={}){
 if(!valid(s)||s.kind!=="cnf"||!Number.isSafeInteger(work)||work<0||work>20000000)throw Error("source or budget");
 let M=meter(work);try{M.charge(s.clauses.reduce((a,c)=>a+c.length+1,0));let r=hall(s,M);
 return r?{...r,source:binding(s),goal:"decision",status:"proposal",work:M.work}:{status:"UNKNOWN",reason:"not-applicable",work:M.work};
 }catch(e){if(e.message==="budget")return {status:"UNKNOWN",reason:"work",work:M.work};throw e;}
}
return {run,verify,proposeHall}
}
module.exports = makePortfolio();
