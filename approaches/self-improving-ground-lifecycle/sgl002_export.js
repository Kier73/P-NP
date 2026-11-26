"use strict";
function exportBridge(C,W){
 const assert=(b,m)=>{if(!b)throw Error(m)};
 const source={kind:"cnf",n:19,clauses:[]},nodes=[4,1,7,2,6,3,5],groups=[];
 for(let i=0;i<6;i++){const a=nodes[i],b=nodes[i+1],g=8+i*2,h=g+1,ids=[];for(const u of [-g,g])for(const v of [-h,h]){ids.push(source.clauses.length);source.clauses.push([-a,b,u,v]);}groups.push({a,b,ids});}
 const train=[],held=[];
 function observe(a,b){const s={...source,clauses:[...source.clauses,[a],[-b]]},r=C.solve(s,{propagation:"watched"});assert(r.status==="exact","native result");let audit={};if(r.decision==="UNSAT")assert(W.check(s,r.learned,20000000,audit),"native replay");else assert(C.verify(s,r,10000000,audit),"native witness");return {a,b,decision:r.decision,proof:r,replayWork:audit.work};}
 for(let i=0;i<6;i+=2)train.push(observe(nodes[i],nodes[i+2]));
 for(const [i,j] of [[0,4],[2,6],[0,6],[6,0]])held.push(observe(nodes[i],nodes[j]));
 assert(train.every(x=>x.decision==="UNSAT")&&held.map(x=>x.decision).join(",")==="UNSAT,UNSAT,UNSAT,SAT","source observations");
 // Independent exhaustive local ANF parity check, distinct from native SAT.
 function xor(A,B){const s=new Set(A);for(const b of B){if(s.has(b))s.delete(b);else s.add(b);}return [...s].sort((a,b)=>a-b);}
 function mul(A,B){let p=[];for(const a of A)for(const b of B)p=xor(p,[a|b]);return p;}
 const bit=v=>1<<(v-1),clause=c=>c.reduce((p,l)=>mul(p,l<0?[bit(-l)]:[0,bit(l)]),[0]),imp=(a,b)=>mul([bit(a)],[0,bit(b)]);
 for(const g of groups){const p=g.ids.reduce((z,i)=>xor(z,clause(source.clauses[i])),[]);assert(JSON.stringify(p)===JSON.stringify(imp(g.a,g.b)),"local algebra");}
 for(let i=0;i<5;i++){const [a,b,c]=nodes.slice(i,i+3);const p=xor(mul(imp(a,b),[0,bit(c)]),mul(imp(b,c),[bit(a)]));assert(JSON.stringify(p)===JSON.stringify(imp(a,c)),"composition algebra");}
 return {schema:"sgl002.bridge.v1",source,nodes,groups,train,held,localIdentities:6,compositionIdentities:5};
}
console.log(JSON.stringify(exportBridge(require("../adaptive-interpreter/src/conflict_ground.js"),require("../adaptive-interpreter/src/watched_refutation.js")),null,2));
