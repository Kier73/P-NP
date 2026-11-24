// SG-017: source-level common-growth removal and normalized time observations.
function makeBlocks(O,D){
"use strict";
const ok=(b,m)=>{if(!b)throw Error(m)},abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a},mod=(x,m)=>(x%m+m)%m,same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const integer=x=>typeof x==="string"&&/^(0|-?[1-9][0-9]{0,39})$/.test(x),valid=s=>s&&Array.isArray(s.coeff)&&s.coeff.length>=1&&s.coeff.length<=12&&Array.isArray(s.initial)&&s.initial.length===s.coeff.length&&[...s.coeff,...s.initial].every(integer),bind=s=>JSON.stringify({coeff:s.coeff,initial:s.initial});
function meter(limit){ok(Number.isSafeInteger(limit)&&limit>=0&&limit<=20000000,"budget");return {work:0,tick(n=1){if(this.work+n>limit)throw Error("work");this.work+=n}}}
const id=d=>Array.from({length:d},(_,i)=>Array.from({length:d},(_,j)=>i===j?1n:0n));
function step(X,c,M){let row=c.map((_,j)=>c.reduce((v,a,i)=>{M.tick();return v+a*X[i][j]},0n));return [...X.slice(1),row]}
function build(s,h,M){let c=s.coeff.map(BigInt),X=id(c.length),rows=[];for(let i=0;i<h;i++){rows.push(X[0]);X=step(X,c,M)}let g=X.flat().reduce(gcd,0n);return {g,X,rows}}
function encode(X){return X.map(r=>r.map(String))}
function frame(s,P){let F;if(P===null)F={c:[s.coeff.map(BigInt)],initial:s.initial.map(BigInt)};else{if(!D.verify(s,P))return null;F={c:P.factors.map(f=>f.slice(0,-1).map(x=>-BigInt(x))),initial:P.components.flatMap(c=>c.initial.map(BigInt))}}let g=F.initial.reduce(gcd,0n);if(g>1n)F.initial=F.initial.map(x=>x/g);return F}
function combine(X){let d=X.reduce((a,b)=>a+b.length,0),rows=[],offset=0;for(let B of X){for(let r of B)rows.push([...Array(offset).fill(0n),...r,...Array(d-offset-B.length).fill(0n)]);offset+=B.length}return rows}
function discover(F,maxBlock,M){let X=F.c.map(c=>id(c.length)),rows=[];for(let h=1;h<=maxBlock;h++){rows.push(X.flatMap(B=>B[0]));X=X.map((B,i)=>step(B,F.c[i],M));let g=X.flat(2).reduce(gcd,0n);if(g>1n)return {h,g,B:combine(X).map(r=>r.map(x=>x/g)),rows,initial:F.initial}}return null}
function matrixSource(s,p,M){if(!p||!Number.isInteger(p.h)||p.h<1||p.h>64||typeof p.g!=="string"||!/^[1-9][0-9]*$/.test(p.g)||p.g.length>3000)return null;
 // Independent construction from each standard-basis initial recurrence.
 let F=frame(s,p.decomposition??null);if(!F)return null;let blocks=[],observations=Array.from({length:p.h},()=>[]);for(let c of F.c){let d=c.length,cols=[];for(let j=0;j<d;j++){let a=Array.from({length:d},(_,i)=>i===j?1n:0n);while(a.length<d+p.h){let v=0n;for(let k=0;k<d;k++){M.tick();v+=c[k]*a[a.length-d+k]}a.push(v)}cols.push(a)}blocks.push(Array.from({length:d},(_,i)=>cols.map(a=>a[p.h+i])));for(let i=0;i<p.h;i++)observations[i].push(...cols.map(a=>a[i]))}
 let g=BigInt(p.g),X=combine(blocks),rows=observations;if(g<=1n||X.flat().some(x=>x%g))return null;let B=X.map(r=>r.map(x=>x/g));if(!same(encode(B),p.B)||!same(encode(rows),p.rows))return null;return {h:p.h,g,B,rows,initial:F.initial}}
function vector(B,x,m,M){return B.map(r=>Number(mod(r.reduce((z,b,i)=>{M.tick();return z+b*BigInt(x[i])},0n),BigInt(m))))}
function orbit(s,V,m,limit,M){let x=V.initial.map(a=>Number(mod(a,BigInt(m)))),seen=new Map(),states=[];while(states.length<=limit){let key=x.join(",");if(seen.has(key))return {modulus:m,states,mu:seen.get(key),period:states.length-seen.get(key)};if(states.length===limit)break;seen.set(key,states.length);states.push(x);x=vector(V.B,x,m,M)}return null}
function checkOrbit(s,V,o,M){if(!o||!Number.isInteger(o.modulus)||o.modulus<2||o.modulus>4096||!Number.isInteger(o.mu)||o.mu<0||!Number.isInteger(o.period)||o.period<1||!Array.isArray(o.states)||o.states.length!==o.mu+o.period||o.states.length>100000||!same(o.states[0],V.initial.map(a=>Number(mod(a,BigInt(o.modulus))))))return false;
 let seen=new Set(),d=s.coeff.length;for(let i=0;i<o.states.length;i++){let x=o.states[i];if(!Array.isArray(x)||x.length!==d||!x.every(a=>Number.isInteger(a)&&a>=0&&a<o.modulus)||seen.has(x.join(",")))return false;seen.add(x.join(","));if(!same(vector(V.B,x,o.modulus,M),o.states[i+1]??o.states[o.mu]))return false}return true}
function at(o,j){return o.states[j<o.states.length?j:o.mu+(j-o.mu)%o.period]}
function hit(V,r,x,m,M){let z=0n;for(let i=0;i<x.length;i++){M.tick();z+=V.rows[r][i]*BigInt(x[i])}return mod(z,BigInt(m))===0n}
function constraints(V,r,os,M){return os.map(o=>({m:BigInt(o.period),r:o.states.flatMap((x,j)=>j>=o.mu&&hit(V,r,x,o.modulus,M)?[BigInt(j%o.period)]:[])}))}
function prefix(V,r,os,M){let start=Math.max(...os.map(o=>o.mu));for(let j=0;j<start;j++)if(os.every(o=>hit(V,r,at(o,j),o.modulus,M)))return j;return null}
function verify(s,r,{work=10000000,joinWork=5000000,frontier=100000}={}){try{let M=meter(work);if(!valid(s)||r?.status!=="proved-no-zero"||r.source!==bind(s)||!r.proof)return false;let p=r.proof,V=matrixSource(s,p,M);if(!V||!Array.isArray(p.orbits)||!p.orbits.length||p.orbits.length>32||new Set(p.orbits.map(o=>o.modulus)).size!==p.orbits.length||!p.orbits.every(o=>checkOrbit(s,V,o,M))||!Array.isArray(p.branches)||p.branches.length!==V.h)return false;
 for(let i=0;i<V.h;i++){if(prefix(V,i,p.orbits,M)!==null||!O.replay(constraints(V,i,p.orbits,M),p.branches[i],joinWork,frontier))return false}return true
 }catch{return false}}
function solve(s,{decomposition=null,maxBlock=24,moduli=[2,3,4,5,7,8,9,11,13,16,17,19,23,25,27,32],orbitLimit=10000,work=3000000,joinWork=1000000,frontier=100000,verification=10000000}={}){
 ok(valid(s)&&Number.isInteger(maxBlock)&&maxBlock>=1&&maxBlock<=64&&Array.isArray(moduli)&&moduli.length>=1&&moduli.length<=32&&new Set(moduli).size===moduli.length&&moduli.every(m=>Number.isInteger(m)&&m>=2&&m<=4096)&&Number.isInteger(orbitLimit)&&orbitLimit>=1&&orbitLimit<=100000,"source");
 let M=meter(work),source=bind(s),attempts=[];try{let F=frame(s,decomposition);if(!F)return {source,status:"UNKNOWN",reason:"invalid-decomposition",work:M.work};let V=discover(F,maxBlock,M);if(!V)return {source,status:"UNKNOWN",reason:"no-common-block-scale",work:M.work};let base={decomposition,h:V.h,g:String(V.g),B:encode(V.B),rows:encode(V.rows)},os=[],residual=[];
 for(let m of moduli){let o=orbit(s,V,m,orbitLimit,M);attempts.push({modulus:m,status:o?"closed":"orbit-budget",visited:o?.states.length??orbitLimit});if(!o)continue;os.push(o);let branches=[],bad=[];for(let r=0;r<V.h;r++){let j=prefix(V,r,os,M),q=O.join(constraints(V,r,os,M),joinWork,frontier);M.tick(q.work);if(j!==null||q.status!=="empty"){bad.push({r,prefixWitness:j,...q});continue}branches.push(q.layers)}
 if(!bad.length){let result={source,status:"proved-no-zero",proof:{...base,orbits:os,branches},attempts,metrics:{work:M.work,orbitStates:os.reduce((a,o)=>a+o.states.length,0)}};return verify(s,result,{work:verification,joinWork:verification,frontier})?result:{source,status:"UNKNOWN",reason:"verification-refused",work:M.work,attempts}}
 residual=bad}
 return {source,status:"UNKNOWN",reason:"compatible-normalized-observations",proof:{...base,orbits:os},attempts,residual,work:M.work}
 }catch(e){if(e.message==="work")return {source,status:"UNKNOWN",reason:"work",work:M.work,attempts};throw e}}
return {solve,verify}
}
module.exports=makeBlocks(require('./observers.js'),require('./spectral_projectors.js'));
