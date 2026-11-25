const H=require('../src/persistent_paired.js'),saved=require('../evidence/projection-residuals.json'),prev=require('../evidence/SG-025.json');
function campaign(H,saved,prev){
const modes=["cold","ledger","cache","hybrid","atlas"],ok=(x,m)=>{if(!x)throw Error(m)},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),copy=x=>JSON.parse(JSON.stringify(x));
let seed=29029;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
const models=s=>Array.from({length:2**s.n},(_,k)=>Array.from({length:s.n},(_,i)=>k>>i&1)).filter(w=>s.clauses.every(c=>c.some(l=>w[Math.abs(l)-1]===Number(l>0))));
const oracle=(E,q)=>E.some(x=>E.some(y=>x.some((b,i)=>b!==y[i])&&q.inputs.every(v=>x[v-1]===y[v-1])&&(q.target===null||x[q.target-1]!==y[q.target-1])))?"SAT":"UNSAT";
const stat=r=>({status:r.status,exact:r.exact,reused:r.reused,atlas:r.rows?.filter(q=>q.pairRefs).length,total:r.total,cost:r.cost,ledgerClauses:r.ledgerClauses,ledgerLiterals:r.ledgerLiterals,transcriptBytes:r.transcriptBytes,results:r.rows?.map(q=>q.status),reuse:r.rows?.flatMap((q,i)=>q.reused!==undefined||q.pairRefs?[{i,...(q.pairRefs?{pairRefs:q.pairRefs}:{from:q.reused})}]:[])});
const diff={sources:0,observations:0,tamper:0,totals:Object.fromEntries(modes.map(m=>[m,0])),reused:Object.fromEntries(modes.map(m=>[m,0]))};
const Q=[{inputs:[],target:1},{inputs:[2],target:1},{inputs:[3],target:1},{inputs:[2,3],target:1},{inputs:[],target:2},{inputs:[],target:3},{inputs:[1],target:2},{inputs:[1,2],target:null}];
for(let i=0;i<40;i++){
 const n=3+rnd(4),s={kind:"cnf",n,clauses:[]};
 for(let j=0;j<n*(i%3);j++){let c=[];for(let k=0;k<3;k++){const v=1+rnd(n);c.push(rnd(2)?v:-v);}s.clauses.push(c);}
 if(i%5===0)s.clauses.push([1]);if(i%11===0)s.clauses.push([]);
 const E=models(s),expected=Q.map(q=>oracle(E,q));
 for(const mode of modes){const r=H.run(s,Q,{mode});ok(r.status==="verified"&&H.verify(s,r)&&same(expected,r.rows.map(q=>q.status)),"differential "+i+" "+mode);diff.observations+=Q.length;diff.totals[mode]+=r.total;diff.reused[mode]+=r.reused;
  const bad=copy(r);bad.rows[0].status=bad.rows[0].status==="SAT"?"UNSAT":"SAT";ok(!H.verify(s,bad),"status forgery");diff.tamper++;
 }
 diff.sources++;
}
const denseQ=[{inputs:[],target:1},{inputs:[35],target:1},{inputs:[53],target:1},{inputs:[53,61],target:1},{inputs:[],target:2},{inputs:[],target:3},{inputs:[1],target:2},{inputs:[1,2],target:null}];
const workloads=[];
function measure(name,s,intentions,opts={}){
 const results={};for(const mode of modes){let r=H.run(s,intentions,{...opts,mode});ok(r.status==="verified"&&H.verify(s,r),"workload "+name+" "+mode);results[mode]=stat(r);}
 for(let i=0;i<intentions.length;i++){const E=modes.map(m=>results[m].results[i]).filter(x=>x!=="UNKNOWN");ok(new Set(E).size<=1,"inconsistent exact outcomes");}
 workloads.push({name,n:s.n,work:opts.work??1000000,learning:opts.learning??2000000,intentions,results});return results;
}
for(const i of [3,6])measure("saved-"+i,saved.records[i].source,Q,{work:300000,learning:1000000});
for(const i of [10,11]){measure("saved-"+i+"-low",saved.records[i].source,denseQ,{work:300000,learning:1000000});measure("saved-"+i+"-high",saved.records[i].source,denseQ,{work:1000000,learning:1000000});}
const learned=saved.records[8].source,ledger=prev.records[8].certificate.ledger,LQ=[{inputs:[],target:null},{inputs:[50],target:null},{inputs:[50,82],target:null},{inputs:[50,82,83],target:null},{inputs:[1,50,82,83],target:null},{inputs:[],target:50},{inputs:[],target:82},{inputs:[],target:83}];
measure("saved-8-prior-ledger",learned,LQ,{ledger,work:500000,learning:1000000});
const control={kind:"cnf",n:3,clauses:[[-1,-2,3],[1,-3],[2,-3]]},CQ=[{inputs:[],target:3},{inputs:[1],target:3},{inputs:[1,2],target:3},{inputs:[1,2],target:null},{inputs:[1],target:2},{inputs:[2],target:3}];
const restart={};for(const mode of modes){const a=H.run(control,CQ.slice(0,3),{mode}),b=H.run(control,CQ.slice(3),{mode,prior:a}),one=H.run(control,CQ,{mode});ok(b.status==="verified"&&H.verify(control,b)&&same(b.rows.map(q=>q.status),one.rows.map(q=>q.status)),"resume "+mode);restart[mode]={first:a.total,continuation:b.total,combined:a.total+b.total,oneSession:one.total,newReused:b.newReused,resumeAdmission:b.cost.resumeAdmission};const independent=H.run(control,CQ.slice(3),{mode});ok(independent.status==="verified","independent batch");restart[mode].independentSecond=independent.total;restart[mode].independentCombined=a.total+independent.total;const bad=copy(a);bad.rows[0].assumptions.push(999);ok(H.run(control,CQ.slice(3),{mode,prior:bad}).reason==="prior-refused","bad checkpoint");diff.tamper++;}
const s=saved.records[11].source,r=H.run(s,denseQ,{mode:"atlas",work:1000000,learning:1000000}),i=r.rows.findIndex(q=>q.pairRefs);ok(i>=0,"cross-pair control");let bad=copy(r);bad.rows[i].pairRefs[0].row=i;ok(!H.verify(s,bad),"future proof");diff.tamper++;bad=copy(r);bad.rows[i].pair.x[0]^=1;ok(!H.verify(s,bad),"pair alteration");diff.tamper++;
const denseAtlasPairs=r.rows.flatMap((q,i)=>q.pairRefs?[{i,intention:q.intention,refs:q.pairRefs,pair:q.pair}]:[]);
return {diff,workloads,restart,denseAtlasPairs};
}
console.log(JSON.stringify(campaign(H,saved,prev),null,2));
