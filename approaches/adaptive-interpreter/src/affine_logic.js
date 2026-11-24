// SG-018: source-qualified local relation hulls and global affine proof closure.
function makeAffineLogic(){
"use strict";
const ok=(b,m)=>{if(!b)throw Error(m)},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const bind=s=>JSON.stringify({n:s.n,clauses:s.clauses}),valid=s=>s&&Number.isInteger(s.n)&&s.n>=1&&s.n<=4096&&Array.isArray(s.clauses)&&s.clauses.length<=50000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=12&&c.every(x=>Number.isInteger(x)&&x!==0&&Math.abs(x)<=s.n));
const bit=x=>1n<<BigInt(x),scope=c=>[...new Set(c.map(Math.abs))].sort((a,b)=>a-b),key=a=>a.join(","),merge=(a,b)=>[...new Set([...a,...b])].sort((a,b)=>a-b),pop=x=>{let n=0;while(x){x&=x-1n;n++}return n};
function meter(limit){ok(Number.isSafeInteger(limit)&&limit>=0&&limit<=20000000,"budget");return{work:0,tick(n=1){if(this.work+n>limit)throw Error("work");this.work+=n}}}
function local(s,V,ids,M){let map=new Map(V.map((x,i)=>[x,i])),out=[];for(let u=0;u<2**V.length;u++){let yes=true;for(let i of ids){let sat=false;for(let l of s.clauses[i]){M.tick();let j=map.get(Math.abs(l));if(j===undefined)throw Error("scope");if(Boolean(u&(1<<j))===(l>0)){sat=true;break}}if(!sat){yes=false;break}}if(yes)out.push(u)}return out}
function relations(V,A,M){if(!A.length)return [1n];let a=A[0],out=[];for(let m=1;m<2**V.length;m++){let q=pop(BigInt(m&a))%2,yes=true;for(let x of A){M.tick();if(pop(BigInt(m&x))%2!==q){yes=false;break}}if(yes){let row=BigInt(q);for(let i=0;i<V.length;i++)if(m&(1<<i))row|=bit(V[i]);out.push(row)}}return out}
function solve(s,{width=5,work=5000000,scopeCap=50000}={}){ok(valid(s)&&Number.isInteger(width)&&width>=1&&width<=8&&Number.isInteger(scopeCap)&&scopeCap>=1&&scopeCap<=100000,"source");let M=meter(work),source=bind(s),scopes=new Map(),queue=[],basis=new Map(),nodes=[],localTests=0,assignments=0,equations=0,root=null;
 function add(V){let k=key(V);if(V.length>width||scopes.has(k))return;if(scopes.size>=scopeCap)throw Error("scope-cap");scopes.set(k,V);queue.push(V)}
 function insert(row,id){while(row){let p=row.toString(2).length-1,b=basis.get(p);if(!b){basis.set(p,{row,id});if(p===0)root=id;return}M.tick();row^=b.row;nodes.push({op:"xor",a:id,b:b.id,row:String(row)});id=nodes.length-1}}
 function result(){let used=new Set(),todo=[root];while(todo.length){let i=todo.pop();if(used.has(i))continue;used.add(i);let p=nodes[i];if(p.op==="xor")todo.push(p.a,p.b)}let ids=[...used].sort((a,b)=>a-b),map=new Map(ids.map((x,i)=>[x,i])),proof=ids.map(i=>{let p={...nodes[i]};if(p.op==="xor"){p.a=map.get(p.a);p.b=map.get(p.b)}return p});return {source,status:"proved-unsat",width,proof,metrics:{work:M.work,scopes:scopes.size,localTests,assignments,equations,rank:basis.size,proofNodes:proof.length}}}
 try{let cs=s.clauses.map(scope),inc=new Map();for(let i=0;i<cs.length;i++){for(let x of cs[i]){let a=inc.get(x)||[];a.push(i);inc.set(x,a)}add(cs[i])}
 // Expand only by a clause sharing at least two coordinates, except
 // unary scopes are checked but never expanded. Width bounds each local table.
 for(let j=0;j<queue.length;j++){let V=queue[j],set=new Set(V),ids=new Set();if(!V.length){for(let i=0;i<cs.length;i++)if(!cs[i].length)ids.add(i)}else for(let x of V)for(let i of inc.get(x)||[]){M.tick();ids.add(i)}
 let contained=[...ids].filter(i=>cs[i].every(x=>set.has(x)));let A=local(s,V,contained,M);localTests++;assignments+=2**V.length;
 for(let row of relations(V,A,M)){equations++;nodes.push({op:"local",scope:V,clauses:contained,row:String(row)});insert(row,nodes.length-1);if(root!==null)return result()}
 for(let i of ids){M.tick();if(cs[i].filter(x=>set.has(x)).length>=2)add(merge(V,cs[i]))}
 }
 return {source,status:"UNKNOWN",reason:"local-affine-closure",width,metrics:{work:M.work,scopes:scopes.size,localTests,assignments,equations,rank:basis.size}}
 }catch(e){if(["work","scope-cap"].includes(e.message))return {source,status:"UNKNOWN",reason:e.message,width,metrics:{work:M.work,scopes:scopes.size,localTests,assignments,equations,rank:basis.size}};throw e}}
function verify(s,r,limit=10000000){try{if(!valid(s)||r?.source!==bind(s)||r.status!=="proved-unsat"||!Number.isInteger(r.width)||r.width<1||r.width>8||!Array.isArray(r.proof)||!r.proof.length||r.proof.length>200000)return false;let M=meter(limit),rows=[];for(let i=0;i<r.proof.length;i++){let p=r.proof[i];if(!p||typeof p.row!=="string"||!/^(0|[1-9][0-9]*)$/.test(p.row))return false;let row=BigInt(p.row);if(row>=1n<<BigInt(s.n+1))return false;
 if(p.op==="xor"){if(![p.a,p.b].every(j=>Number.isInteger(j)&&j>=0&&j<i)||row!==(rows[p.a]^rows[p.b]))return false}
 else if(p.op==="local"){let V=p.scope;if(!Array.isArray(V)||V.length>r.width||!V.every((x,i)=>Number.isInteger(x)&&x>=1&&x<=s.n&&(!i||x>V[i-1]))||!Array.isArray(p.clauses)||!p.clauses.every(j=>Number.isInteger(j)&&j>=0&&j<s.clauses.length)||row&~V.reduce((a,x)=>a|bit(x),1n))return false;
 // Replay directly against each local Boolean assignment, using a global
 // bit mask rather than the producer's compact assignment coordinates.
 for(let u=0;u<2**V.length;u++){let mask=1n;for(let k=0;k<V.length;k++)if(u&(1<<k))mask|=bit(V[k]);let yes=true;for(let j of p.clauses){let sat=false;for(let l of s.clauses[j]){M.tick();if(!V.includes(Math.abs(l)))return false;if(Boolean(mask&bit(Math.abs(l)))===(l>0)){sat=true;break}}if(!sat){yes=false;break}}if(yes&&pop(mask&row)%2)return false}
 // Validate all clause scopes even if short-circuit evaluation skipped a literal.
 if(!p.clauses.every(j=>s.clauses[j].every(l=>V.includes(Math.abs(l)))))return false
 }else return false;rows.push(row)}return rows.at(-1)===1n}catch{return false}}
return {solve,verify}
}
module.exports=makeAffineLogic();
