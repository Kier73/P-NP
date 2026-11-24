const J=require('../src/mixed_time.js'),O=require('../src/observers.js'),R=require('../src/recurrence.js'),T=require('../src/temporal.js');
function campaign(J,O,R,T){
const ok=(b,m)=>{if(!b)throw Error(m)},s={coeff:["3","-1","-2","1"],initial:["6","-9","-30","-6"]},opt={moduli:[2,3,5,7],depth:8,orbitLimit:2000};
let a=O.exclude(s,opt.moduli,{orbitLimit:2000}),b=J.solve(s,{...opt,moduli:[]}),r=J.solve(s,opt);ok(a.status==="UNKNOWN"&&b.status==="UNKNOWN"&&r.status==="proved-no-zero"&&J.verify(s,r),"complementary observers");
let tamper=0;for(let edit of [p=>p.cutoff=0,p=>p.branches.pop(),p=>p.branches[0].padic[0].receipt.residue="0",p=>p.orbits[0].states[0][0]=1,p=>p.branches[0].layers.at(-1).classes=1]){let x=JSON.parse(JSON.stringify(r));edit(x.proof);ok(!J.verify(s,x),"mixed tamper");tamper++}
let zero={coeff:s.coeff,initial:["6","-9","-30","0"]};let z=J.solve(zero,opt);ok(z.status==="UNKNOWN","actual zero excluded");
let a2=R.run(s,{moduli:opt.moduli,padicDepth:8,orbitLimit:2000});ok(a2.status==="proved-no-zero"&&R.verify(s,a2),"adaptive");let triple={coeff:["-6859","2888","-1311","304","-69","8"],initial:["3","-1","-67","231","2823","1667"]};
let p=R.run(triple,{moduli:[2],orbitLimit:2000});ok(p.status==="proved-no-zero"&&R.verify(triple,p),"portfolio triple");
return {source:s,options:opt,modularOnly:a,padicOnly:b,combined:r,zeroControl:z,tamperRejections:tamper,adaptive:[{source:s,method:a2.method},{source:triple,method:p.method}]}
}
console.log(JSON.stringify(campaign(J,O,R,T),null,2));
