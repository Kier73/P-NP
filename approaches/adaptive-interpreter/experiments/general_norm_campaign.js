const D=require('../src/spectral_projectors.js'),P=require('../src/padic_time.js'),G=require('../src/general_norm.js'),R=require('../src/recurrence.js'),O=require('../src/observers.js');
function campaign(D,P,G,R,O){
 const ok=(b,m)=>{if(!b)throw Error(m)},mod=(x,m)=>(x%m+m)%m;let seed=16382,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n};
 function mul(a,b){let p=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)p[i+j]+=a[i]*b[j];return p}
 function seq(s,n){let a=s.initial.map(BigInt),c=s.coeff.map(BigInt);while(a.length<n)a.push(c.reduce((v,x,i)=>v+x*a[a.length-c.length+i],0n));return a}
 function source(a,A,x,y,w){let L=w.length,C=mul([BigInt(A),-BigInt(a),1n],[-1n,...Array(L-1).fill(0n),1n]),v=[BigInt(x),BigInt(y)];while(v.length<L+2)v.push(BigInt(a)*v.at(-1)-BigInt(A)*v.at(-2));return {coeff:C.slice(0,-1).map(x=>String(-x)),initial:v.map((x,i)=>String(x+BigInt(w[i%L])))}}
 let cases=0,tamper=0,projectionChecks=0;for(let t=0;t<48;t++){let roots=[-3,-1,2,5].slice(0,2+rnd(3)),F=roots.map(b=>{let p=[1n],m=1+rnd(2);for(let k=0;k<m;k++)p=mul(p,[-BigInt(b),1n]);return p.map(String)}),C=F.reduce((p,f)=>mul(p,f.map(BigInt)),[1n]),s={coeff:C.slice(0,-1).map(x=>String(-x)),initial:Array.from({length:C.length-1},()=>String(rnd(21)-10))},r=D.split(s,F);ok(r.status==="exact"&&D.verify(s,r),"projection");let a=seq(s,32),v=r.components.map((c,i)=>seq({coeff:F[i].slice(0,-1).map(x=>String(-x)),initial:c.initial},32));for(let i=0;i<32;i++){ok(v.reduce((z,c)=>z+c[i],0n)===BigInt(r.D)*a[i],"reconstruct");projectionChecks++}let bad=JSON.parse(JSON.stringify(r));bad.components[0].projector[0]=String(BigInt(bad.components[0].projector[0])+1n);ok(!D.verify(s,bad),"projector forgery");tamper++;cases++}
 let repeated={coeff:["-1","2"],initial:["1","2"]};ok(D.split(repeated,[["-1","1"],["-1","1"]]).reason==="non-coprime-factors","noncoprime");
 let padicCases=0,orbitStates=0,types={empty:0,all:0,class:0};
 for(let p of [2,3,5,7])for(let k=1;k<=4;k++)for(let t=0;t<12;t++){let A=p*(1+rnd(3)),a=1+rnd(12);while(a%p===0)a++;let s={A:String(A),a:String(a),x:String(rnd(17)-8),y:String(rnd(17)-8),target:String(rnd(17)-8),p,k},r=P.solve(s);ok(r.status==="exact"&&P.verify(s,r),"p-adic certificate");let m=BigInt(p)**BigInt(k),x=mod(BigInt(s.x),m),y=mod(BigInt(s.y),m);function step(){[x,y]=[y,mod(BigInt(a)*y-BigInt(A)*x,m)]}for(let j=0;j<k;j++)step();let x0=x,y0=y,n=BigInt(k),visits=0;do{let expected=x===mod(BigInt(s.target),m),claimed=r.kind==="all"||r.kind==="class"&&mod(n-BigInt(r.residue),BigInt(r.period))===0n;ok(expected===claimed,"tail orbit differential");step();n++;visits++;ok(visits<=Number(m),"orbit bound")}while(x!==x0||y!==y0);orbitStates+=visits;types[r.kind]++;padicCases++;
 let bad=JSON.parse(JSON.stringify(r));bad.lambda=String(BigInt(bad.lambda)+1n);ok(!P.verify(s,bad),"unit root forgery");tamper++}
 function direct(s,n){let m=BigInt(s.p)**BigInt(s.k),R=[[1n,0n],[0n,1n]],B=[[0n,1n],[-BigInt(s.A),BigInt(s.a)]];function mm(X,Y){return X.map((row,i)=>row.map((_,j)=>mod(X[i][0]*Y[0][j]+X[i][1]*Y[1][j],m)))}while(n){if(n&1n)R=mm(R,B);B=mm(B,B);n>>=1n}return mod(R[0][0]*BigInt(s.x)+R[0][1]*BigInt(s.y),m)}
 let distant=[];for(let k of [16,32,64,128]){let s={A:"3",a:"1",x:"1",y:"1",target:"1",p:3,k},r=P.solve(s);ok(r.kind==="class"&&P.verify(s,r),"distant time class");let q=BigInt(r.residue),d=BigInt(r.period);if(q<BigInt(k))q+=d;let m=3n**BigInt(k);ok(direct(s,q)===1n&&direct(s,q+d)===1n&&direct(s,q+1n)!==1n,"independent power");let bad={...r,residue:String(BigInt(r.residue)+1n)};ok(!P.verify(s,bad),"forged log");tamper++;distant.push({source:s,certificate:r,firstTailTime:String(q),modulus:String(m)})}
 let named=[
 ["det3-nonsquare-zero-periodic",source(1,3,12,12,[-3,0])],
 ["det6-mixed-square-valuation",source(3,6,6,-2,[5,4,-6,-7,0])],
 ["det5-padic-branch",source(4,5,6,1,[-2,1])],
 ["det5-stable-valuation",source(3,5,2,-5,[-1,-10,3,-3,-13])],
 ["det6-zero-periodic",source(4,6,2,-4,[-1,2,0])],
 ["det9-square-base",source(2,9,3,-1,[3,-5])],
 ["det2-sg015",{coeff:["-2","1","-1","-2","1"],initial:["5","2","-2","-3","4"]}]
 ];
 let records=[],ps=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47];for(let [name,s] of named){let r=G.solve(s);ok(r.status==="proved-no-zero"&&G.verify(s,r)&&seq(s,256).every(x=>x!==0n),"norm control "+name);let bad=JSON.parse(JSON.stringify(r));bad.proof.norm=String(BigInt(bad.proof.norm)+1n);ok(!G.verify(s,bad),"norm forgery");tamper++;bad=JSON.parse(JSON.stringify(r));bad.proof.branches.pop();ok(!G.verify(s,bad),"missing branch");tamper++;
 let modular=O.exclude(s,ps,{orbitLimit:3000});records.push({name,source:s,certificate:r,modular:{status:modular.status,orbitVisits:modular.orbitVisits,residual:modular.residual??null}})}
 let adaptive=[];for(let x of records.slice(0,2)){let q=R.run(x.source,{moduli:ps,orbitLimit:3000,factorLimit:50});ok(q.status==="proved-no-zero"&&q.method==="general-norm"&&R.verify(x.source,q),"adaptive fallback");adaptive.push({name:x.name,receipt:q})}
 let v0=12n,v1=12n;for(let i=0;i<6;i++)[v0,v1]=[v1,v1-3n*v0];let zero=source(1,3,12,12,[Number(-v0),0]);let zr=G.solve(zero);ok(zr.status==="proved-zero"&&G.verify(zero,zr),"zero control");
 let outcomes={"proved-zero":0,"proved-no-zero":0,UNKNOWN:0},residual=null,random=0;
 for(let t=0;t<80;t++){let A=2+rnd(9),a=1+rnd(5);if(a*a>=4*A)continue;let s=source(a,A,1+rnd(7),rnd(15)-7,Array.from({length:2+rnd(4)},()=>rnd(17)-8)),r=G.solve(s,{prefix:16,moduli:[3,4,5,7,8,9,16,25,27,64],padicDepth:8});outcomes[r.status]++;random++;
 if(r.status==="UNKNOWN"){if(!residual&&r.reason==="norm-equation-residual")residual={source:s,receipt:r};continue}
 ok(G.verify(s,r),"general verification");let terms=seq(s,256);ok(r.status==="proved-zero"?terms[Number(r.time)]===0n:terms.every(x=>x!==0n),"general direct control")}
 ok(residual!==null,"no residual corpus");
 return {projectors:{cases,projectionChecks,noncoprimeRefused:true},padic:{cases:padicCases,orbitStates,types,distant},norm:{records,adaptive,zero:{source:zero,receipt:zr},random,outcomes,residual},tamperRejections:tamper}
}
console.log(JSON.stringify(campaign(D,P,G,R,O),null,2));
