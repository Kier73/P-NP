// SG-012: partial parity recognition with exact nonlinear residuals.
function makeMixed(relations){
"use strict";
const valid=s=>s?.kind==="cnf"&&Number.isInteger(s.n)&&s.n>=1&&s.n<=512&&Array.isArray(s.clauses)&&s.clauses.length<=4096&&s.clauses.every(c=>Array.isArray(c)&&c.length<=128&&c.every(l=>Number.isInteger(l)&&l!==0&&Math.abs(l)<=s.n));
const bind=s=>JSON.stringify({kind:"cnf",n:s.n,clauses:s.clauses}),unique=a=>[...new Set(a)].sort((a,b)=>a-b);
const scope=c=>unique(c.map(l=>Math.abs(l)-1)),par=x=>{let b=0;while(x){b^=1;x&=x-1}return b};
function budget(limit){return {work:0,charge(n=1){if(this.work+n>limit)throw Error("budget");this.work+=n}}}
function translate(s,M,cap){
 const groups=new Map();for(let i=0;i<s.clauses.length;i++){let c=s.clauses[i],v=scope(c),key=v.join(",");M.charge(c.length+1);if(!groups.has(key))groups.set(key,{vars:v,ids:[]});groups.get(key).ids.push(i)}
 let affine=[],factors=[],proof=[];
 for(let {vars,ids} of groups.values()){
 if(2**vars.length>cap)throw Error("width");
 let table=[];for(let x=0;x<2**vars.length;x++){let ok=true;for(let i of ids){let c=s.clauses[i];M.charge(c.length+1);if(!c.some(l=>Boolean(x>>vars.indexOf(Math.abs(l)-1)&1)===(l>0)))ok=false}table.push(ok)}
 let rhs=vars.length&&[0,1].find(b=>table.every((v,x)=>v===(par(x)===b)));
 if(vars.length&&rhs!==undefined){affine.push({vars,rhs});proof.push({ids,type:"affine",rhs})}else{factors.push({scope:vars,cells:table.map(v=>v?"1":null)});proof.push({ids,type:"factor"})}
 }
 return {source:{kind:"relations",domains:Array(s.n).fill(2),affine,factors},proof}
}
function verify(s,goal,r,limit=10000000,telemetry=null,cap=65536){
 let M=budget(limit);try{
 if(!valid(s)||!["decision","count"].includes(goal)||r?.status!=="exact"||r.method!=="mixed-cnf"||r.goal!==goal||r.source!==bind(s)||!Array.isArray(r.proof?.groups))return false;
 let seen=new Set(),affine=[],factors=[];
 for(let g of r.proof.groups){
 if(!Array.isArray(g.ids)||!g.ids.length||g.ids.some(i=>!Number.isInteger(i)||i<0||i>=s.clauses.length||seen.has(i)))return false;
 for(let i of g.ids){if(seen.has(i))return false;seen.add(i)}
 let v=scope(s.clauses[g.ids[0]]);if(2**v.length>cap||g.ids.some(i=>scope(s.clauses[i]).join(",")!==v.join(",")))return false;
 // Independent check: mark falsifying assignments from each source clause.
 let cells=Array(2**v.length).fill("1");
 for(let id of g.ids){let c=s.clauses[id];let mask=0,wanted=0;for(let l of c){M.charge();let b=1<<v.indexOf(Math.abs(l)-1);if(mask&b&&Boolean(wanted&b)!==(l<0)){mask=-1;break}mask|=b;if(l<0)wanted|=b}if(mask<0)continue;for(let x=0;x<cells.length;x++){M.charge();if((x&mask)===wanted)cells[x]=null}}
 if(g.type==="affine"){if(!v.length||![0,1].includes(g.rhs)||!cells.every((c,x)=>(c!==null)===(par(x)===g.rhs)))return false;affine.push({vars:v,rhs:g.rhs})}
 else if(g.type==="factor")factors.push({scope:v,cells});else return false;
 }
 if(seen.size!==s.clauses.length)return false;
 let source={kind:"relations",domains:Array(s.n).fill(2),affine,factors},a={work:0},inner=r.proof.inner;
 let ok=relations.verify(source,goal,inner,Math.max(0,limit-M.work),a,cap);M.charge(a.work);
 return ok&&r.value===inner.value&&(goal!=="decision"||r.decision===inner.decision);
 }catch{return false}finally{if(telemetry)telemetry.work=M.work}
}
function run(s,goal,{work=3000000,verification=10000000,cells=65536}={}){
 if(!valid(s)||!["decision","count"].includes(goal))throw Error("source or intention");
 if(!Number.isSafeInteger(work)||work<0||work>20000000||!Number.isSafeInteger(verification)||verification<0||verification>20000000||!Number.isInteger(cells)||cells<1||cells>65536)throw Error("budget");
 let M=budget(work),source=bind(s),a={work:0},inner=null;
 const unknown=(reason)=>({source,goal,status:"UNKNOWN",value:null,attempts:[{method:"mixed-cnf",status:reason,work:M.work,verificationWork:a.work},...(inner?.attempts||[])]});
 try{
 let t=translate(s,M,cells);inner=relations.run(t.source,goal,{work:work-M.work,verification,cells});
 if(inner.status!=="exact")return unknown("residual-refused");
 let r={source,goal,status:"exact",method:"mixed-cnf",value:inner.value,...(goal==="decision"?{decision:inner.decision}:{}),proof:{groups:t.proof,inner},metrics:{affine:t.source.affine.length,residualFactors:t.source.factors.length,...inner.metrics}};
 if(!verify(s,goal,r,verification,a,cells))return unknown("verification-refused");r.attempts=[{method:r.method,status:"verified",work:M.work,verificationWork:a.work},...inner.attempts];return r;
 }catch(e){if(["budget","width"].includes(e.message))return unknown(e.message);throw e}
}
return {run,verify}
}
module.exports = makeMixed(require('./relations.js'));
