'use strict';
/* Exact integer transport on birth labels, no hashing in the checks. Default n<=18000. */
const N=+(process.argv[2]||18000);
const die=(x)=>{throw Error(x);};
let d=new Int32Array(N+2),p=new Int32Array(N+2);
let dd=new Int32Array(N+2),pp=new Int32Array(N+2);
const mark=[false],hist=[[]],motif=[[0,0,0,0,0]],survivors=[],wordPass=[];
const phase=[2,0,1,5,7,6]; // three flags weighted 4,2,1
const hsort=(a)=>Array.from(a.entries()).sort((x,y)=>x[0].localeCompare(y[0]));
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function inc(m,k){m.set(k,(m.get(k)||0)+1)}
function end(v){while(d[v])v=d[v];return v}
function measure(n){
    const l=new Int32Array(n+1), arity=new Int32Array(n+1);
    const H=[];
    let L=0,R=0,C=0,S3=0,S5=0;
    for(let v=0;v<=n;v++){
        let k=0,a=d[v],b=0;
        while(a){b=a;k++;a=p[a];}
        arity[v]=k;l[v]=b;
        if(!k)continue;
        H[k]=(H[k]||0)+1;
        if(k>=3){if(!d[b])L++;if(!d[d[v]])R++;}
        if(k===2&&!d[b]&&!d[d[v]])C++;
        if(v&&k===1&&!d[b]){
            if((n-(v===1?0:v))%6===3)S3++;
            if((n-(v===1?0:v))%6===5)S5++;
        }
    }
    return {H,L,R,C,S3,S5,l,arity};
}
function wordDeck(edge,a,n){
    const incoming=new Uint8Array(n+1),count=new Map();
    for(let v=1;v<=n;v++)if(edge[v])incoming[edge[v]]=1;
    for(let v=1;v<=n;v++)if(!incoming[v]){
        let values=[];
        for(let w=v;w;w=edge[w])values.push(a[w]);
        inc(count,values.join(','));
    }
    return count;
}
let lastMeasure=null,markCount=0,maxGap=0,lastMark=0;
for(let n=1;n<=N;n++){
    pp.fill(0,0,n+1);
    const oldLast=d[0];
    if(oldLast)pp[oldLast]=n;
    dd[0]=oldLast?end(oldLast):n;
    for(let v=1;v<n;v++){
        if(d[v])pp[d[v]]=v;
        dd[v]=p[v]?end(p[v]):0;
    }
    dd[n]=0;[d,dd]=[dd,d];[p,pp]=[pp,p];
    const m=measure(n),old=motif[n-1];
    motif[n]=[m.L,m.R,m.C,m.S3,m.S5];hist[n]=m.H;
    if(m.S3!==old[2]||m.S5!==old[0]||m.C!==old[4]+(n===2?1:0)||m.R!==old[3])die("motifs "+n);
    mark[n]=!d[d[0]];
    if(mark[n]){
        markCount++;
        if(lastMark)maxGap=Math.max(maxGap,n-lastMark);
        lastMark=n;
    }
    if(n<=1024){
        const q=new Int32Array(n+1);
        for(let v=1;v<=n;v++)if(p[v])q[p[v]]=v;
        for(let v=1;v<=n;v++){
            const flags=(d[v]?4:0)+(q[v]?2:0)+(p[v]?1:0);
            if(flags!==phase[(n-(v===1?0:v))%6])die("phase "+n+":"+v);
        }
    }
    if(n>=2&&mark[n-1]){
        const delta=hist[n-2].slice();delta[2]=(delta[2]||0)+1;
        if(equal(delta,m.H)){
            const pre=lastMeasure, c0=motif[n-2][2], c1=m.C;
            const w0=pre.w0,w1=pre.w1;
            if(n>=3&&(w0.get("1,0")||0)-(w1.get("1,0")||0)!==c0-c1)die("two-word balance "+(n-1));
            const pass=equal(hsort(w0),hsort(w1));
            if(n-1>4)survivors.push({n:n-1,cMinus:c0,cPlus:c1,first10:w0.get("1,0")||0,last10:w1.get("1,0")||0,wordPass:pass});
            if(pass)wordPass.push(n-1);
        }
    }
    lastMeasure=mark[n]?{w0:wordDeck(m.l,m.arity,n),w1:wordDeck(d,m.arity,n)}:null;
    if(mark[n]&&n>=2
       &&(lastMeasure.w0.get("1,0")||0)-(lastMeasure.w1.get("1,0")||0)!==m.S3-m.S5)die("mark deck "+n);
}
console.log(JSON.stringify({N,histogram_last_center:N-1,marks:markCount,maximum_gap:maxGap,survivors,word_pass:wordPass}));
