// SG-032: certified semantic residual lower bounds from induced crossing matchings.
function makeObstruction(){
"use strict";
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function graph(s){
 if(s?.kind!=="cnf"||!Number.isInteger(s.n)||s.n<1||s.n>4096||!Array.isArray(s.clauses)||s.clauses.length>50000||!s.clauses.every(c=>Array.isArray(c)&&c.length===2&&c.every(l=>Number.isInteger(l)&&l<0&&-l<=s.n)&&c[0]!==c[1]))throw Error("graph source");
 const A=Array.from({length:s.n+1},()=>new Set()),E=[];
 for(const c of s.clauses){let a=-c[0],b=-c[1];if(A[a].has(b))continue;A[a].add(b);A[b].add(a);E.push([Math.min(a,b),Math.max(a,b)]);}
 return {A,E};
}
function cut(s,prefix){
 if(!Array.isArray(prefix)||new Set(prefix).size!==prefix.length||!prefix.every(v=>Number.isInteger(v)&&v>=1&&v<=s.n))throw Error("prefix");
 const {A,E}=graph(s),P=new Set(prefix),cross=E.filter(([a,b])=>P.has(a)!==P.has(b)).map(([a,b])=>P.has(a)?[a,b]:[b,a]),blocked=new Set(),matching=[];
 let work=E.length+prefix.length;
 for(const [a,b] of cross){work++;if(blocked.has(a)||blocked.has(b))continue;matching.push([a,b]);for(const v of [a,b]){blocked.add(v);for(const u of A[v]){work++;blocked.add(u);}}}
 const r={source:JSON.stringify(s),prefix:prefix.slice(),matching,crossing:cross.length,lower:String(1n<<BigInt(matching.length)),work};
 if(!verify(s,r))throw Error("matching");return r;
}
function verify(s,r){
 try{
 const {A,E}=graph(s);
 if(r?.source!==JSON.stringify(s)||!Array.isArray(r.prefix)||new Set(r.prefix).size!==r.prefix.length||!r.prefix.every(v=>Number.isInteger(v)&&v>=1&&v<=s.n)||!Array.isArray(r.matching)||r.matching.length>s.n/2)return false;
 const P=new Set(r.prefix),used=new Set();
 for(const e of r.matching){if(!Array.isArray(e)||e.length!==2)return false;const [a,b]=e;if(!P.has(a)||P.has(b)||!A[a]?.has(b)||used.has(a)||used.has(b))return false;for(const v of used)if(A[a].has(v)||A[b].has(v))return false;used.add(a);used.add(b);}
 return r.crossing===E.filter(([a,b])=>P.has(a)!==P.has(b)).length&&r.lower===String(1n<<BigInt(r.matching.length));
 }catch{return false;}
}
function grid(k){if(!Number.isInteger(k)||k<2||k>64)throw Error("grid");const clauses=[];for(let i=0;i<k;i++)for(let j=0;j<k;j++){const a=i*k+j+1;if(i+1<k)clauses.push([-a,-(a+k)]);if(j+1<k)clauses.push([-a,-(a+1)]);}return {kind:"cnf",n:k*k,clauses};}
return {cut,verify,grid};
}
module.exports=makeObstruction();
