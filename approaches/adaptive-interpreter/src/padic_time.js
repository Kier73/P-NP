// SG-016: Hensel projection and digit-lifted exact time congruences.
function makePadic(){
"use strict";
const ok=(b,m)=>{if(!b)throw Error(m)},integer=x=>typeof x==="string"&&/^(0|-?[1-9][0-9]{0,79})$/.test(x),mod=(x,m)=>(x%m+m)%m,gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function prime(p){if(!Number.isInteger(p)||p<2||p>256)return false;for(let i=2;i*i<=p;i++)if(p%i===0)return false;return true}
function meter(limit){ok(Number.isSafeInteger(limit)&&limit>=0&&limit<=20000000,"budget");return {work:0,tick(){if(this.work>=limit)throw Error("work");this.work++}}}
function pow(a,n,m,M){let v=1n;while(n){M.tick();if(n&1n)v=v*a%m;a=a*a%m;n>>=1n}return mod(v,m)}
function inv(a,m){let x=1n,y=0n,b=m;a=mod(a,m);while(b){let q=a/b;[a,b]=[b,a-q*b];[x,y]=[y,x-q*y]}ok(a===1n,"inverse");return mod(x,m)}
const valid=s=>s&&["A","a","x","y","target"].every(k=>integer(s[k]))&&BigInt(s.A)>0n&&prime(s.p)&&Number.isInteger(s.k)&&s.k>=1&&s.k<=128&&BigInt(s.A)%BigInt(s.p)===0n&&BigInt(s.a)%BigInt(s.p)!==0n;
const bind=s=>JSON.stringify({A:s.A,a:s.a,x:s.x,y:s.y,target:s.target,p:s.p,k:s.k});
function setup(s,lambda){let p=BigInt(s.p),m=p**BigInt(s.k),a=BigInt(s.a),A=BigInt(s.A),x=BigInt(s.x),y=BigInt(s.y),t=mod(BigInt(s.target),m);if(lambda<0n||lambda>=m||mod(lambda-a,p)!==0n||mod(lambda*lambda-a*lambda+A,m)!==0n)return null;let mu=mod(a-lambda,m),c=mod((y-mu*x)*inv(lambda-mu,m),m);
 let g=gcd(c,m);if(t%g)return {c,m,mu,kind:"empty"};if(g===m)return {c,m,mu,kind:"all"};let K=m/g,T=mod((t/g)*inv(c/g,K),K),e=0;for(let z=K;z>1n;z/=p)e++;return {c,m,mu,kind:"log",K,T,e}}
function root(s,M){let p=BigInt(s.p),a=BigInt(s.a),A=BigInt(s.A),r=mod(a,p),m=p;for(let i=1;i<s.k;i++){let n=m*p;let f=(r*r-a*r+A)/m;let d=mod(-f*inv(2n*r-a,p),p);r+=m*d;M.tick();ok(mod(r*r-a*r+A,n)===0n,"lift");m=n}return r}
function solve(s,{work=3000000}={}){ok(valid(s),"source");let M=meter(work),source=bind(s);try{let p=BigInt(s.p),l=root(s,M),D=setup(s,l),base={source,status:"exact",lambda:String(l),coefficient:String(D.c),cutoff:s.k,levels:[]};if(D.kind!=="log")return {...base,kind:D.kind,work:M.work};let a=l%p,t=D.T%p,v=1n,d=0n,r=null;
 do{M.tick();if(v===t)r=d;d++;v=v*a%p}while(v!==1n);
 base.levels.push({order:String(d),residue:r===null?null:String(r)});
 if(r===null)return {...base,kind:"empty",work:M.work};
 let m=p;for(let k=2;k<=D.e;k++){m*=p;let g=pow(l,d,m,M),order=g===1n?d:d*p,h=pow(l,r,m,M),rr=null;
 for(let j=0n;j<order/d;j++){M.tick();if(h===D.T%m)rr=r+j*d;h=h*g%m}
 base.levels.push({order:String(order),residue:rr===null?null:String(rr)});d=order;r=rr;if(r===null)return {...base,kind:"empty",work:M.work}}
 return {...base,kind:"class",period:String(d),residue:String(r),work:M.work}
 }catch(e){if(e.message==="work")return {source,status:"UNKNOWN",reason:"work",work:M.work};throw e}}
function verify(s,r,limit=10000000){try{let M=meter(limit);if(!valid(s)||r?.source!==bind(s)||r.status!=="exact"||typeof r.lambda!=="string"||!/^(0|[1-9][0-9]*)$/.test(r.lambda)||r.lambda.length>310||r.cutoff!==s.k||!Array.isArray(r.levels)||r.levels.length>128)return false;let p=BigInt(s.p),l=BigInt(r.lambda),D=setup(s,l);if(!D||r.coefficient!==String(D.c))return false;
 if(D.kind!=="log")return r.kind===D.kind&&!r.levels.length;
 let m=p,d=1n;while(d<p&&pow(l,d,m,M)!==1n)d++;if(d>=p)return false;let q=null;for(let j=0n;j<d;j++)if(pow(l,j,m,M)===D.T%m)q=j;
 if(!same(r.levels[0],{order:String(d),residue:q===null?null:String(q)}))return false;
 if(q===null)return r.kind==="empty"&&r.levels.length===1;
 for(let k=2;k<=D.e;k++){m*=p;let order=pow(l,d,m,M)===1n?d:d*p;if(pow(l,order,m,M)!==1n)return false;let a=null;for(let j=0n;j<order/d;j++){let v=q+j*d;if(pow(l,v,m,M)===D.T%m)a=v}if(!same(r.levels[k-1],{order:String(order),residue:a===null?null:String(a)}))return false;d=order;q=a;if(q===null)return r.kind==="empty"&&r.levels.length===k}
 return r.levels.length===D.e&&r.kind==="class"&&r.period===String(d)&&r.residue===String(q)
 }catch{return false}}
return {solve,verify}
}
module.exports=makePadic();
