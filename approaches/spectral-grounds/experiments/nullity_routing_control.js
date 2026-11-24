// SG-008: factorized target with stabilizer and nonstabilizer gauge controls.
const controls = function controls(){
const assert=(v,m)=>{if(!v)throw Error(m)},par=x=>{let r=0;while(x){r^=1;x&=x-1}return r},rank=rows=>{let b=new Map();for(let x of rows){while(x){let k=31-Math.clz32(x);if(b.has(k))x^=b.get(k);else{b.set(k,x);break}}}return b.size};
function labels(v,n){let a=[];for(let x=0;x<1<<n;x++)for(let z=0;z<1<<n;z++)if([1,-1].some(s=>v.every((c,j)=>c*(par(j&z)?-1:1)===s*v[j^x])))a.push(x|(z<<n));let r=rank(a);assert(a.length===2**r&&r<=n,"invalid labels");return {a,r,nu:n-r}}
const endpoints=[0,4,1,2],middle=[[[1,2]],[],[[0,4]],[]],unused=new Set([3,5,6,7]),out=[];
for(let gauge of [false,true]){
const maps=Array.from({length:4},(_,v)=>{let es=[];for(let j=0;j<2;j++)for(let t=0;t<2;t++)es.push((v<2?v*2+j:j*2+v-2)*2+t);let i=new Map(es.map((e,k)=>[e,k])),read=(x,e)=>x>>i.get(e)&1;
return Array.from({length:16},(_,x)=>{let valid=es.every(e=>!unused.has(e)||!read(x,e))&&middle[v].every(([s,t])=>read(x,s)===read(x,t)),y=read(x,endpoints[v]),w=1;if(gauge&&i.has(0))w=v<2?(read(x,0)?2:1):(read(x,0)?1:2);return Array.from({length:2},(_,z)=>valid&&y===z?w:0)})});
assert(maps.every(A=>A.some(c=>c[0]!==0&&c[1]===0)&&A.some(c=>c[1]!==0&&c[0]===0)),"not full row rank");
let V=Array(16).fill(0);for(let x=0;x<256;x++){let local=[x&15,(x>>4)&15,(x&3)|((x>>2)&12),((x>>2)&3)|((x>>4)&12)];for(let y=0;y<16;y++){let a=1;for(let v=0;v<4;v++)a*=maps[v][local[v]][y>>v&1];V[y]+=a}}
for(let y=0;y<16;y++){let expected=(((y&1)===(y>>1&1))&&((y>>2&1)===(y>>3&1)))?(gauge?2:1):0;assert(V[y]===expected,"target coefficient mismatch")}
let L=maps.map(A=>labels(A.flat(),5)),Y=labels(V,4),D=L.map(s=>{let d=new Map();for(let l of s.a){let x=l&31,z=l>>5,p=(x>>1)|((z>>1)<<4),q=(x&1)|((z&1)<<1);assert(!d.has(p),"nonfunctional Choi relation");d.set(p,q)}return d});
let H=[],image=[],Z=new Set(Y.a);
const local=x=>[x&15,(x>>4)&15,(x&3)|((x>>2)&12),((x>>2)&3)|((x>>4)&12)];
for(let x=0;x<256;x++)for(let z=0;z<256;z++){let xx=local(x),zz=local(z),q=D.map((d,i)=>d.get(xx[i]|(zz[i]<<4)));if(q.some(v=>v===undefined))continue;let y=q.reduce((a,v,i)=>a|((v&1)<<i)|((v>>1)<<(i+4)),0);assert(Z.has(y),"wrong transported label");H.push(x|(z<<8));image.push(y)}
let nu=L.reduce((s,v)=>s+v.nu,0);assert(rank(H)<=8&&rank(image)>=4-nu&&rank(image)<=4,"nullity theorem");out.push({gauge,localNullities:L.map(v=>v.nu),totalNullity:nu,sourceBellPairs:8,targetQubits:4,compatibleDimension:rank(H),imageDimension:rank(image),targetSupport:V.filter(Boolean).length,scale:gauge?2:1})
}
return out};
console.log(JSON.stringify(controls(), null, 2));
