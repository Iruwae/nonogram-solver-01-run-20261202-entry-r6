import{readFileSync as a,readdirSync as b,writeFileSync as c,mkdirSync as d}from"node:fs";
const E=process.env,I=E.MAKEFUN_INPUT_DIR||"/input",O=E.MAKEFUN_OUTPUT_DIR||"/output";
function S(x,y){
  const N=x.length,K=y.length,T=K+1;
  const e=new Array(N+1);e[0]=0;
  for(let i=0;i<N;i++)e[i+1]=e[i]+(x[i]===2?1:0);
  const o=new Uint8Array((N+1)*T);
  for(let p=0;p<=N;p++)for(let j=0;j<K;j++){
    const q=p+y[j];
    if(q<=N&&e[q]-e[p]===0&&(q===N||x[q]!==1))o[p*T+j]=1;
  }
  const n=(p,j)=>{const q=p+y[j];return q===N?N:q+1};
  const F=new Uint8Array((N+2)*T),B=new Uint8Array((N+2)*T);
  F[0]=1;
  for(let p=0;p<=N;p++)for(let j=0;j<=K;j++){
    if(!F[p*T+j])continue;
    if(p<N&&x[p]!==1)F[(p+1)*T+j]=1;
    if(j<K&&o[p*T+j])F[n(p,j)*T+j+1]=1;
  }
  B[N*T+K]=1;
  for(let p=N;p>=0;p--)for(let j=K;j>=0;j--){
    if(p<N&&x[p]!==1&&B[(p+1)*T+j])B[p*T+j]=1;
    if(j<K&&o[p*T+j]&&B[n(p,j)*T+j+1])B[p*T+j]=1;
  }
  if(!B[0])return null;
  const r=x.slice();
  for(let i=0;i<N;i++){
    if(x[i]!==0)continue;
    let f=0,g=0;
    for(let j=0;j<=K;j++){
      if(F[i*T+j]&&B[(i+1)*T+j])g=1;
      if(j>0){const s=i-y[j-1];if(s>=0&&o[s*T+j-1]&&F[s*T+j-1]&&B[(i+1)*T+j])g=1}
      if(j<K){
        const l=Math.max(0,i-y[j]+1),h=Math.min(i,N-y[j]);
        for(let s=l;s<=h;s++)if(o[s*T+j]&&F[s*T+j]&&B[n(s,j)*T+j+1])f=1;
      }
    }
    if(!f&&!g)return null;
    if(g&&!f)r[i]=2;else if(f&&!g)r[i]=1;
  }
  return r;
}
function P(g,R,C,W,H,q,r){
  const i=new Array(H).fill(0),j=new Array(W).fill(0);
  for(const x of q)i[x]=1;
  for(const x of r)j[x]=1;
  while(q.length||r.length){
    while(q.length){
      const x=q.pop();i[x]=0;
      const s=S(g[x],R[x]);
      if(!s)return 0;
      for(let y=0;y<W;y++)if(s[y]!==g[x][y]){g[x][y]=s[y];if(!j[y]){j[y]=1;r.push(y)}}
    }
    while(r.length){
      const y=r.pop();j[y]=0;
      const l=[];for(let x=0;x<H;x++)l.push(g[x][y]);
      const s=S(l,C[y]);
      if(!s)return 0;
      for(let x=0;x<H;x++)if(s[x]!==g[x][y]){g[x][y]=s[x];if(!i[x]){i[x]=1;q.push(x)}}
    }
  }
  return 1;
}
function M(w,x,y){
  const N=x.length,K=y.length,T=K+1;
  const u=w.slice();
  for(let i=0;i<N;i++){if(x[i]===1)u[i]=1;else if(x[i]===2)u[i]=0}
  const A=new Float64Array((N+2)*T),B=new Float64Array((N+2)*T);
  A[0]=1;
  for(let p=0;p<=N;p++)for(let j=0;j<=K;j++){
    const z=A[p*T+j];if(!z)continue;
    if(p<N&&x[p]!==1)A[(p+1)*T+j]+=z*(1-u[p]);
    if(j<K){const q=p+y[j];
      if(q<=N){let k=1,v=1;
        for(let t=p;t<q;t++){if(x[t]===2){v=0;break}k*=u[t]}
        if(v&&(q===N||x[q]!==1)){if(q<N)k*=1-u[q];A[(q===N?N:q+1)*T+j+1]+=z*k}}}
  }
  if(!A[N*T+K])return null;
  B[N*T+K]=1;
  for(let p=N;p>=0;p--)for(let j=K;j>=0;j--){
    if(p<N&&x[p]!==1)B[p*T+j]+=B[(p+1)*T+j]*(1-u[p]);
    if(j<K){const q=p+y[j];
      if(q<=N){let k=1,v=1;
        for(let t=p;t<q;t++){if(x[t]===2){v=0;break}k*=u[t]}
        if(v&&(q===N||x[q]!==1)){if(q<N)k*=1-u[q];B[p*T+j]+=B[(q===N?N:q+1)*T+j+1]*k}}}
  }
  const G=A[N*T+K],m=new Array(N);
  for(let i=0;i<N;i++){
    if(x[i]!==0){m[i]=x[i]===1?1:0;continue}
    let f=0;
    for(let j=0;j<K;j++){
      const l=Math.max(0,i-y[j]+1),h=Math.min(i,N-y[j]);
      for(let s=l;s<=h;s++){
        const q=s+y[j];let k=1,v=1;
        for(let t=s;t<q;t++){if(x[t]===2){v=0;break}k*=u[t]}
        if(v&&(q===N||x[q]!==1)){if(q<N)k*=1-u[q];f+=A[s*T+j]*k*B[(q===N?N:q+1)*T+j+1]}
      }
    }
    m[i]=f/G;
  }
  return m;
}
const V=(m,w)=>{const z=Math.min(1-1e-6,Math.max(1e-6,w));const a=m/z,b=(1-m)/(1-z);return a/(a+b)};
function B(R,C,W,H,g,n,r,s){
  if(!r){r=Array.from({length:H},()=>new Array(W).fill(.5));s=Array.from({length:H},()=>new Array(W).fill(.5))}
  for(let t=0;t<n;t++){
    const o=[];
    for(let x=0;x<H;x++){const w=[];for(let y=0;y<W;y++)w.push(s[x][y]);const m=M(w,g[x],R[x]);o.push(m?m.map((v,y)=>V(v,w[y])):new Array(W).fill(.5))}
    const p=Array.from({length:H},()=>new Array(W));
    for(let y=0;y<W;y++){const w=[],l=[];for(let x=0;x<H;x++){w.push(r[x][y]);l.push(g[x][y])}const m=M(w,l,C[y]);for(let x=0;x<H;x++)p[x][y]=m?V(m[x],w[x]):.5}
    for(let x=0;x<H;x++)for(let y=0;y<W;y++){r[x][y]=.5*r[x][y]+.5*o[x][y];s[x][y]=.5*s[x][y]+.5*p[x][y]}
  }
  const e=Array.from({length:H},()=>new Array(W));
  for(let x=0;x<H;x++)for(let y=0;y<W;y++){const a=r[x][y],d=s[x][y];e[x][y]=a*d/(a*d+(1-a)*(1-d))}
  return[e,r,s];
}
let N=0;
function D(g,R,C,W,H,e){
  N++;
  let b=null,h=-1,v=.5;
  for(let x=0;x<H;x++)for(let y=0;y<W;y++){
    if(g[x][y]!==0)continue;
    const p=e[x][y],s=Math.abs(p-.5);
    if(s>h){h=s;b=[x,y];v=p}
  }
  if(!b)return 1;
  const[x,y]=b;
  for(const z of v>=.5?[1,2]:[2,1]){
    const f=g.map(q=>q.slice());f[x][y]=z;
    if(P(f,R,C,W,H,[x],[y])&&D(f,R,C,W,H,e)){for(let q=0;q<H;q++)g[q]=f[q];return 1}
  }
  return 0;
}
for(const id of b(I).sort()){
  const L=a(I+"/"+id+"/puzzle.txt","utf8").split("\n");
  const[W,H]=L[0].split(" ").map(Number);
  const R=[],C=[];
  for(let x=0;x<H;x++)R.push(L[1+x].split(" ").map(Number).filter(z=>z>0));
  for(let y=0;y<W;y++)C.push(L[1+H+y].split(" ").map(Number).filter(z=>z>0));
  const g=Array.from({length:H},()=>new Array(W).fill(0));
  P(g,R,C,W,H,Array.from({length:H},(_,x)=>x),Array.from({length:W},(_,y)=>y));
  let r,s,e=null,o=0;
  while(1){
    o++;
    [e,r,s]=B(R,C,W,H,g,8,r,s);
    const l=[];
    for(let x=0;x<H;x++)for(let y=0;y<W;y++)if(g[x][y]===0)l.push({x,y,p:e[x][y]});
    if(!l.length)break;
    l.sort((x,y)=>Math.abs(y.p-.5)-Math.abs(x.p-.5));
    let f=0,q=0;
    for(const{x,y,p}of l){
      if(g[x][y]!==0)continue;
      if(Math.abs(p-.5)<.45)break;
      const v=p>=.5?1:2;
      const t=g.map(z=>z.slice());t[x][y]=v;
      if(P(t,R,C,W,H,[x],[y])){for(let z=0;z<H;z++)g[z]=t[z];f++}
      else{
        const u=g.map(z=>z.slice());u[x][y]=3-v;
        if(P(u,R,C,W,H,[x],[y])){for(let z=0;z<H;z++)g[z]=u[z];f++}
        else{q=1;break}
      }
      if(f>=50)break;
    }
    if(q||!f)break;
    if(o>80)break;
  }
  let u=0;
  for(let x=0;x<H;x++)for(let y=0;y<W;y++)if(g[x][y]===0)u=1;
  if(u)D(g,R,C,W,H,e||B(R,C,W,H,g,8)[0]);
  const o2=g.map(x=>x.map(y=>y===1?"#":".").join("")).join("\n")+"\n";
  d(O+"/"+id,{recursive:true});
  c(O+"/"+id+"/solution.txt",o2);
}
