// SG-002 finite spectral constraint Ground. Run with Node.js; no dependencies.
const main = function main(){
  const assert=(v,m)=>{if(!v)throw Error(m)};
  const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
  const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);assert(b!==0n,"zero denominator");if(b<0n){a=-a;b=-b}const g=gcd(a,b);return [a/g,b/g]};
  const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),sub=(a,b)=>Q(a[0]*b[1]-b[0]*a[1],a[1]*b[1]),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),cmp=(a,b)=>a[0]*b[1]-b[0]*a[1],fmt=a=>a[1]===1n?String(a[0]):a.join("/");
  const mod=(a,p)=>((a%p)+p)%p, key=x=>x.join(",");
  function tensor(shape,entries,p){const data=new Map();for(const [x,c] of entries){assert(x.length===shape.length&&x.every((v,i)=>Number.isInteger(v)&&v>=0&&v<shape[i]),"coordinate outside shape");const k=key(x),v=mod((data.get(k)||0)+c,p);if(v)data.set(k,v);else data.delete(k)}return {shape,p,data}}
  const coords=t=>[...t.data].map(([k,v])=>[k.split(",").map(Number),v]);
  const equal=(a,b)=>a.p===b.p&&key(a.shape)===key(b.shape)&&a.data.size===b.data.size&&[...a.data].every(([k,v])=>b.data.get(k)===v);
  function project(t,shape,maps){assert(maps.length===shape.length&&maps.every((m,i)=>m.length===t.shape[i]&&m.every(v=>v===null||Number.isInteger(v)&&v>=0&&v<shape[i])),"invalid local map");return tensor(shape,coords(t).flatMap(([x,v])=>{let y=x.map((a,i)=>maps[i][a]);return y.includes(null)?[]:[[y,v]]}),t.p)}
  function product(a,b){assert(a.p===b.p&&a.shape.length===b.shape.length,"incompatible product");return tensor(a.shape.map((s,i)=>s*b.shape[i]),coords(a).flatMap(([x,v])=>coords(b).map(([y,w])=>[x.map((k,i)=>k*b.shape[i]+y[i]),v*w])),a.p)}
  function sum(a,b){assert(a.p===b.p&&key(a.shape)===key(b.shape),"incompatible sum");return tensor(a.shape,[...coords(a),...coords(b)],a.p)}
  function rank(t,cut){let left=new Map(),right=new Map(),entries=[];for(const [x,v] of coords(t)){const a=key(x.filter((_,i)=>cut.includes(i))),b=key(x.filter((_,i)=>!cut.includes(i)));if(!left.has(a))left.set(a,left.size);if(!right.has(b))right.set(b,right.size);entries.push([left.get(a),right.get(b),v])}const m=Array.from({length:left.size},()=>Array(right.size).fill(0));for(const [i,j,v] of entries)m[i][j]=v;let r=0;for(let j=0;j<right.size&&r<m.length;j++){let i=r;while(i<m.length&&!m[i][j])i++;if(i===m.length)continue;[m[i],m[r]]=[m[r],m[i]];let inv=1;while(mod(inv*m[r][j],t.p)!==1)inv++;for(let k=r+1;k<m.length;k++){const f=mod(m[k][j]*inv,t.p);for(let l=j;l<right.size;l++)m[k][l]=mod(m[k][l]-f*m[r][l],t.p)}r++}return r}
  function catalog(p){
    const ts={},rules=[];
    const put=(id,t)=>{assert(!ts[id]&&t.data.size>0,"duplicate or zero tensor");ts[id]=t;return id};
    const wire=(id,a,b,q)=>put(id,tensor(Array.from({length:3},(_,i)=>i===a||i===b?q:1),Array.from({length:q},(_,k)=>[Array.from({length:3},(_,i)=>i===a||i===b?k:0),1]),p));
    const restriction=(id,src,dst,maps)=>{assert(equal(project(ts[src],ts[dst].shape,maps),ts[dst]),"bad restriction "+id);rules.push({id,kind:"restriction",src,dst,maps})};
    const prod=(id,a,b)=>{put(id,product(ts[a],ts[b]));rules.push({id:"product:"+id,kind:"product",a,b,out:id})};
    wire("AB2",0,1,2);wire("BC2",1,2,2);wire("AC2",0,2,2);
    put("GHZ2",tensor([2,2,2],[[[0,0,0],1],[[1,1,1],1]],p));
    prod("PATH","AB2","BC2");
    restriction("path-to-ghz","PATH","GHZ2",[[0,1],[0,null,null,1],[0,1]]);
    restriction("ghz-to-ab","GHZ2","AB2",[[0,1],[0,1],[0,0]]);
    restriction("ghz-to-bc","GHZ2","BC2",[[0,0],[0,1],[0,1]]);
    restriction("ghz-to-ac","GHZ2","AC2",[[0,1],[0,0],[0,1]]);
    wire("AC4",0,2,4);wire("BC4",1,2,4);
    const shape=[5,5,8], ma=[[1,2,3,4],[0],[0,1,2,3]],mb=[[0],[1,2,3,4],[4,5,6,7]];
    put("T1",project(ts.AC4,shape,ma));put("T2",project(ts.BC4,shape,mb));
    restriction("embed-ac","AC4","T1",ma);restriction("embed-bc","BC4","T2",mb);
    restriction("recover-ac","T1","AC4",[[null,0,1,2,3],[0,null,null,null,null],[0,1,2,3,null,null,null,null]]);
    restriction("recover-bc","T2","BC4",[[0,null,null,null,null],[null,0,1,2,3],[null,null,null,null,0,1,2,3]]);
    put("S",sum(ts.T1,ts.T2));rules.push({id:"sum:S",kind:"sum",a:"T1",b:"T2",out:"S"});
    return {ts,rules};
  }
  // Each bound follows from a checked relation plus earlier bounds. Unobserved
  // values start in [1, support size], not at a guessed point.
  function propagate(cat,observations){
    const bounds={},trace=[];let contradiction=null;
    const narrow=(id,side,v,rule)=>{if(contradiction)return false;const b=bounds[id];assert(b,"unknown tensor");if(side==="lo"?cmp(v,b.lo)<=0n:cmp(v,b.hi)>=0n)return false;b[side]=v;trace.push({id,side,value:fmt(v),rule});if(cmp(b.lo,b.hi)>0n)contradiction={id,lo:fmt(b.lo),hi:fmt(b.hi),rule};return true};
    for(const [id,t] of Object.entries(cat.ts))bounds[id]={lo:Q(1),hi:Q(t.data.size)};
    for(const [id,pair] of Object.entries(observations)){narrow(id,"lo",Q(...pair),"observation:"+id);narrow(id,"hi",Q(...pair),"observation:"+id)}
    for(let pass=0;pass<100&&!contradiction;pass++){
      let change=false;const n=(id,s,v,r)=>{if(narrow(id,s,v,r))change=true};
      for(const r of cat.rules){
        if(contradiction)break;
        if(r.kind==="restriction"){n(r.dst,"hi",bounds[r.src].hi,r.id);n(r.src,"lo",bounds[r.dst].lo,r.id)}
        else {const a=bounds[r.a],b=bounds[r.b],o=bounds[r.out];
          if(r.kind==="product"){n(r.out,"lo",mul(a.lo,b.lo),r.id);n(r.out,"hi",mul(a.hi,b.hi),r.id);n(r.a,"lo",div(o.lo,b.hi),r.id);n(r.b,"lo",div(o.lo,a.hi),r.id);n(r.a,"hi",div(o.hi,b.lo),r.id);n(r.b,"hi",div(o.hi,a.lo),r.id)}
          else if(r.kind==="sum"){n(r.out,"hi",add(a.hi,b.hi),r.id);n(r.a,"lo",sub(o.lo,b.hi),r.id);n(r.b,"lo",sub(o.lo,a.hi),r.id)}
        }
      }
      if(!change)return {status:"partial-compatible",bounds:Object.fromEntries(Object.entries(bounds).map(([k,v])=>[k,[fmt(v.lo),fmt(v.hi)]])),trace};
    }
    return {status:contradiction?"excluded":"unknown-budget",contradiction,trace,bounds:Object.fromEntries(Object.entries(bounds).map(([k,v])=>[k,[fmt(v.lo),fmt(v.hi)]]))};
  }
  const report=[];
  for(const p of [2,3,5]){
    const c=catalog(p),cuts=[[0],[1],[2]],ranks=Object.fromEntries(Object.entries(c.ts).map(([id,t])=>[id,cuts.map(cut=>rank(t,cut))]));
    // Positive controls: entire catalog under each singleton flattening rank.
    for(let k=0;k<3;k++){let obs=Object.fromEntries(Object.entries(ranks).map(([id,rs])=>[id,[rs[k]]]));assert(propagate(c,obs).status==="partial-compatible","valid flattening excluded")}
    assert(JSON.stringify([ranks.T1,ranks.T2,ranks.S])===JSON.stringify([[4,1,4],[1,4,4],[5,5,8]]),"rank witness disagrees");
    const fusion=propagate(c,{AC4:[2],BC4:[2],S:[5]});
    assert(fusion.status==="excluded"&&fusion.contradiction.id==="S","fusion not excluded");
    const partial=propagate(c,{AB2:[2],BC2:[2],AC2:[2]});
    assert(partial.status==="partial-compatible"&&JSON.stringify(partial.bounds.GHZ2)==='["2","2"]'&&JSON.stringify(partial.bounds.PATH)==='["4","4"]',"propagation failed");
    const unobserved=propagate(c,{});
    assert(unobserved.status==="partial-compatible"&&JSON.stringify(unobserved.bounds.GHZ2)==='["1","2"]',"invented observation");
    const badMap=[[0,1],[0,0,0,1],[0,1]];
    assert(!equal(project(c.ts.PATH,c.ts.GHZ2.shape,badMap),c.ts.GHZ2),"invalid map accepted");
    report.push({field:p,tensors:Object.keys(c.ts).length,relations:c.rules.length,verifiedRestrictions:c.rules.filter(r=>r.kind==="restriction").length,ranks,positiveControls:3,fusion,partial:{status:partial.status,bounds:partial.bounds},unobservedGHZ:unobserved.bounds.GHZ2,invalidMapRejected:true});
  }
  return report;
};
console.log(JSON.stringify(main(), null, 2));
