// SG-018: source-qualified Mycielski graph-coloring translations.
function makeColor(){
"use strict";
const ok=(b,m)=>{if(!b)throw Error(m)},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),bind=s=>JSON.stringify({n:s.n,clauses:s.clauses});
function valid(s){return s&&Number.isInteger(s.n)&&s.n>=1&&s.n<=20000&&Array.isArray(s.clauses)&&s.clauses.length<=500000&&s.clauses.every(c=>Array.isArray(c)&&c.length<=16&&c.every(x=>Number.isInteger(x)&&x!==0&&Math.abs(x)<=s.n))}
function meter(limit){ok(Number.isSafeInteger(limit)&&limit>=0&&limit<=20000000,"budget");return {work:0,tick(n=1){if(this.work+n>limit)throw Error("work");this.work+=n}}}
const ck=c=>[...new Set(c)].sort((a,b)=>a-b).join(",");
const edge=(a,b)=>a<b?a+","+b:b+","+a;
function graph(s,k,M){if(!Number.isInteger(k)||k<1||k>16||s.n%k)return null;let n=s.n/k,C=new Set();for(let c of s.clauses){M.tick();C.add(ck(c))}let x=(v,c)=>v*k+c+1;for(let i=0;i<n;i++){M.tick();if(!C.has(ck(Array.from({length:k},(_,c)=>x(i,c)))))return null;for(let a=0;a<k;a++)for(let b=a+1;b<k;b++){M.tick();if(!C.has(ck([-x(i,a),-x(i,b)])))return null}}
 let masks=new Map();for(let c of s.clauses){M.tick();if(c.length!==2||c[0]>=0||c[1]>=0)continue;let a=-c[0]-1,b=-c[1]-1,u=Math.floor(a/k),v=Math.floor(b/k);if(u!==v&&a%k===b%k){let e=edge(u,v);masks.set(e,(masks.get(e)||0)|(1<<(a%k)))}}
 let E=[...masks].filter(([,m])=>m===(1<<k)-1).map(([e])=>e.split(",").map(Number));let adj=Array.from({length:n},()=>new Set());for(let [u,v] of E){adj[u].add(v);adj[v].add(u)}return {n,adj}}
function sub(G,V){let map=new Map(V.map((x,i)=>[x,i]));return {n:V.length,adj:V.map(x=>new Set([...G.adj[x]].filter(y=>map.has(y)).map(y=>map.get(y))))}}
function extract(G,M){let n=(G.n-1)/2;if(!Number.isInteger(n)||n<2)return null;
 for(let apex=0;apex<G.n;apex++){M.tick();if(G.adj[apex].size!==n)continue;let twins=[...G.adj[apex]].sort((a,b)=>a-b),T=new Set(twins),V=Array.from({length:G.n},(_,i)=>i).filter(i=>i!==apex&&!T.has(i));if(twins.some(u=>[...G.adj[u]].some(v=>T.has(v))))continue;
 let signatures=new Map();for(let v of V){M.tick();let k=[...G.adj[v]].filter(x=>!T.has(x)&&x!==apex).sort((a,b)=>a-b).join(",");let a=signatures.get(k)||[];a.push(v);signatures.set(k,a)}
 let paired=new Map();for(let t of twins){M.tick();let k=[...G.adj[t]].filter(x=>x!==apex).sort((a,b)=>a-b).join(","),a=signatures.get(k);if(!a?.length)break;paired.set(a.pop(),t)}
 if(paired.size===n)return {apex,original:V,twins:V.map(x=>paired.get(x))}
 }return null}
function checkStep(G,p,M){if(!p||!Number.isInteger(p.apex)||p.apex<0||p.apex>=G.n||!Array.isArray(p.original)||!Array.isArray(p.twins)||p.original.length!==p.twins.length||2*p.original.length+1!==G.n)return false;let all=[p.apex,...p.original,...p.twins];if(!all.every(x=>Number.isInteger(x)&&x>=0&&x<G.n)||new Set(all).size!==G.n)return false;
 for(let i=0;i<p.original.length;i++){M.tick();if(!G.adj[p.apex].has(p.twins[i]))return false;for(let j=0;j<p.original.length;j++){M.tick();if(G.adj[p.original[i]].has(p.original[j])&&(!G.adj[p.twins[i]].has(p.original[j])||!G.adj[p.twins[j]].has(p.original[i])))return false}}return true}
function oddCycle(G,M){let c=Array(G.n).fill(-1),parent=Array(G.n).fill(-1);for(let root=0;root<G.n;root++){if(c[root]>=0)continue;c[root]=0;let Q=[root];for(let j=0;j<Q.length;j++){let u=Q[j];for(let v of G.adj[u]){M.tick();if(c[v]<0){c[v]=1-c[u];parent[v]=u;Q.push(v)}else if(c[v]===c[u]){let a=[],b=[];for(let x=u;x>=0;x=parent[x])a.push(x);for(let x=v;x>=0;x=parent[x])b.push(x);while(a.length>1&&b.length>1&&a.at(-2)===b.at(-2)){a.pop();b.pop()}while(a.at(-1)===b.at(-1)&&a.length>1&&b.length>1){a.pop();b.pop()} // robust path via first common ancestor
 a=[];b=[];for(let x=u;x>=0;x=parent[x])a.push(x);let pos=new Map(a.map((x,i)=>[x,i]));let y=v;while(!pos.has(y)){b.push(y);y=parent[y]}return [...a.slice(0,pos.get(y)+1),...b.reverse()]}}}}return null}
function verify(s,r,limit=10000000){try{if(!valid(s)||r?.source!==bind(s)||r.status!=="proved-unsat"||!Array.isArray(r.steps)||r.steps.length>16)return false;let M=meter(limit),k=r.colors,G=graph(s,k,M);if(!G)return false;for(let p of r.steps){if(k<=2||!checkStep(G,p,M))return false;G=sub(G,p.original);k--}let a=r.oddCycle;return k===2&&Array.isArray(a)&&a.length>=3&&a.length%2===1&&new Set(a).size===a.length&&a.every((v,i)=>Number.isInteger(v)&&v>=0&&v<G.n&&G.adj[v].has(a[(i+1)%a.length]))
}catch{return false}}
function solve(s,k,{work=5000000,verification=10000000}={}){ok(valid(s),"source");let M=meter(work),source=bind(s),steps=[],sizes=[];try{let G=graph(s,k,M);if(!G)return {source,status:"UNKNOWN",reason:"coloring-source",work:M.work};let colors=k;sizes.push(G.n);while(k>2){let p=extract(G,M);if(!p)return {source,status:"UNKNOWN",reason:"no-mycielski-chart",steps,sizes,work:M.work};if(!checkStep(G,p,M))throw Error("construction");steps.push(p);G=sub(G,p.original);sizes.push(G.n);k--}let cycle=k===2?oddCycle(G,M):null;if(!cycle)return {source,status:"UNKNOWN",reason:"no-odd-cycle",steps,sizes,work:M.work};let r={source,status:"proved-unsat",colors,steps,oddCycle:cycle,metrics:{work:M.work,sizes,translations:steps.length,cycleLength:cycle.length}};return verify(s,r,verification)?r:{source,status:"UNKNOWN",reason:"verification-refused",work:M.work}
}catch(e){if(e.message==="work")return{source,status:"UNKNOWN",reason:"work",steps,sizes,work:M.work};throw e}}
return {solve,verify}
}
module.exports=makeColor();
