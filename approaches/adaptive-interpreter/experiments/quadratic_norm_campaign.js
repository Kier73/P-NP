const N=require('../src/quadratic_norm.js'),R=require('../src/recurrence.js'),O=require('../src/observers.js');
function campaign(N,R,O){
const ok=(x,m)=>{if(!x)throw Error(m)},source={coeff:["-2","1","-1","-2","1"],initial:["5","2","-2","-3","4"]},ps=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47],modular=O.exclude(source,ps,{orbitLimit:10000});
ok(modular.status==="UNKNOWN"&&modular.reason==="compatible-observations","modular control");
let r=R.run(source,{moduli:ps,orbitLimit:10000,factorLimit:50});ok(r.method==="quadratic-norm"&&r.status==="proved-no-zero"&&R.verify(source,r),"norm fallback");
let a=source.initial.map(BigInt);for(let i=a.length;i<256;i++)a.push(source.coeff.reduce((v,c,j)=>v+BigInt(c)*a[i-source.coeff.length+j],0n));ok(a.every(x=>x!==0n),"prefix control");
let zero={coeff:source.coeff,initial:["5","20","-2","-3","-14"]},z=N.solve(zero);ok(z.status==="proved-zero"&&z.time==="7"&&N.verify(zero,z),"zero witness");
let q=R.run(zero,{moduli:[2,3,5],factorLimit:50});ok(q.method==="quadratic-norm"&&q.time==="7"&&R.verify(zero,q),"zero fallback");
let tests=0;for(let mutate of [p=>p.norm="127",p=>p.periodic[0]="8",p=>p.rows[0].prime=7,p=>p.rows[0].cutoff=0,p=>p.cutoff=9,p=>p.squareOddPart="3",p=>p.initial[0]="2"]){let b=JSON.parse(JSON.stringify(r.certificate));mutate(b.proof);ok(!N.verify(source,b),"tamper");tests++}
let differential=0,admitted=0,refused=0;for(let c of [3,9,15,21,27,33])for(let b of [3,9,15,21]){let w=[BigInt(c),BigInt(b),3n,-BigInt(c),-BigInt(b),-3n],v=[1n,-5n];for(let i=2;i<128;i++)v.push(v[i-1]-2n*v[i-2]);let u=v.map((x,i)=>(x+w[i%6])/2n),s={coeff:source.coeff,initial:u.slice(0,5).map(String)},p=N.solve(s);if(p.status==="UNKNOWN"){refused++;continue}ok(N.verify(s,p),"norm receipt");let expected=u.slice(0,p.proof.cutoff).findIndex(x=>x===0n);ok(p.status===(expected<0?"proved-no-zero":"proved-zero")&&(expected<0||p.time===String(expected)),"direct norm differential");admitted++;differential++}
return {source,checkedPrefix:256,modular,adaptive:r,zero:{source:zero,certificate:z,adaptive:q},tamperRejections:tests,differential,admitted,refused}
}
console.log(JSON.stringify(campaign(N,R,O),null,2));
