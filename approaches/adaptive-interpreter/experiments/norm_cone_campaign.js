const C=require('../src/norm_cone.js'),G=require('../src/general_norm.js');
function campaign(C,G){
 const ok=(b,m)=>{if(!b)throw Error(m)},seq=(s,n)=>{let a=s.initial.map(BigInt);while(a.length<n)a.push(s.coeff.reduce((v,c,j)=>v+BigInt(c)*a[a.length-s.coeff.length+j],0n));return a};
 let s={coeff:["-36","12","-12","2"],initial:["1","-3","-14","62"]},r=C.solve(s);ok(r.status==="proved-no-zero"&&C.verify(s,r),"projective norm");
 let m=r.proof.prime**r.proof.depth,[a,b,c]=r.proof.coefficients.map(Number),primitive=0;for(let x=0;x<m;x++)for(let y=0;y<m;y++)for(let z=0;z<m;z++){if(!(x%2||y%2||z%2))continue;primitive++;ok((a*x*x+b*y*y+c*z*z)%m!==0,"primitive solution")}
 let A=seq(s,256);ok(A.every(x=>x!==0n),"sequence");for(let k=1;k<=64;k++)ok(A.slice(2*k).every(x=>x%(1n<<BigInt(k))===0n),"modular collapse");
 let named=[s,{coeff:["-4","6","-6","3"],initial:["12","8","-14","-32"]},{coeff:["-81","45","-24","5"],initial:["8","3","-63","-171"]},{coeff:["-49","21","-16","3"],initial:["6","1","-35","-58"]}],records=[],tamper=0;
 for(let x of named){let q=C.solve(x);ok(q.status==="proved-no-zero"&&C.verify(x,q)&&seq(x,256).every(x=>x!==0n),"control");for(let mutate of [p=>p.coefficients[0]=String(BigInt(p.coefficients[0])+1n),p=>p.norms[0]="1",p=>p.depth=0]){let b=JSON.parse(JSON.stringify(q));mutate(b.proof);ok(!C.verify(x,b),"tamper");tamper++}records.push(q)}
 let zero={coeff:s.coeff,initial:["0","1","2","3"]},z=C.solve(zero);ok(z.status==="UNKNOWN","actual zero excluded");
 let limited={coeff:["10","-2","1","0","-10","2"],initial:["1","-1","-65","-130","446","2244"]},u=G.solve(limited,{prefix:16,moduli:[3,4,5,7,8,9,16,25,27,64],padicDepth:8}),v=G.solve(limited);ok(u.status==="UNKNOWN"&&v.status==="proved-no-zero"&&G.verify(limited,v),"refinement control");
 return {records,primitiveTuples:primitive,modularCollapseDepth:64,tamperRejections:tamper,zeroControl:z,refinement:{source:limited,limited:u,expanded:v}}
}
console.log(JSON.stringify(campaign(C,G),null,2));
