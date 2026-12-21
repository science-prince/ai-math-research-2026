
// Exact score replay for small cofactor-instance masks. No dependency.
// node verify.js
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const assert=(s)=>{if(!s)throw Error('failed exact replay')};
const pc=x=>{let y=0;for(;x;x&=x-1)y++;return y};
const choose=(a,b)=>{if(b<0||b>a)return 0;b=Math.min(b,a-b);let z=1;for(let k=1;k<=b;k++)z=z*(a+1-k)/k;return z};
const active=(lo,hi)=>hi<lo ? 0 : (2<<hi)-(1<<lo);
function makeScore(d,B) {
  const n=1<<d, F=[], pick=new Map();
  for(let v=0;v<n;v++)for(let u=v;;u=(u-1)&v){
    pick.set(n*v+u,F.length);F.push({u,v,rows:[],up:[]});if(!u)break;
  }
  for(const f of F){
    for(let j=0;j<n;j++)if(!(f.u&~j)&&!(j&~f.v))f.rows.push(j);
    for(let j=0;j<d;j++){const x=1<<j;
      if(f.u&x)f.up.push(pick.get(n*f.v+f.u-x));
      if(!(f.v&x))f.up.push(pick.get(n*(f.v+x)+f.u));
    }
  }
  const M=new Uint16Array(F.length), counts=new Uint16Array(B+1);
  const lookup=Array.from({length:1<<(B+1)},(_,x)=>{
    const q=[];
    for(let e=x&~(x>>1);e;e&=e-1){
      const b=31-Math.clz32(e&-e);let a=b;
      while(a>0&&(x&(1<<(a-1))))--a;
      q.push([b,active(a,b),choose(b,a)]);
    }
    return q;
  });
  return rows=>{
    counts.fill(0);
    for(let i=0;i<F.length;i++){let x=(1<<(B+1))-1;for(const j of F[i].rows)x&=rows[j];M[i]=x;}
    for(let i=0;i<F.length;i++)for(const [b,mask,w] of lookup[M[i]]){
      let good=true;for(const j of F[i].up)if((M[j]&mask)===mask){good=false;break;}
      if(good)counts[b]+=w;
    }
    return Array.from(counts);
  };
}
function topScore(b,c,r,a){
  let z=a+r<=c?choose(b,a):0;
  if(c<=b)z+=choose(b,Math.max(a,c));
  for(let h=1;h<r;h++)if(a+h<=c)z+=choose(r,h)*choose(b,c-h);
  return z;
}
function rankContrast(){
  let seen=0, late=0, varied=0, st=51017;
  function rand(){st=(1664525*st+1013904223)>>>0;return st;}
  for(let r=1;r<=6;r++)for(let B=r;B<=11;B++)for(const c of new Set([B>>1,(B+1)>>1])){
    const b=B-r, n=1<<r, score=makeScore(r,B);
    for(let sample=0;sample<3;sample++){
      const row=Array.from({length:n},(_,i)=>{
        if(i===n-1)return 0;
        const h=pc(i), a=Math.max(0,c-h), cap=c-2-h;
        const f=cap<0?0:(1<<(cap+1))-1;
        const early=sample===0?0:sample===1?f:rand()&f;
        return active(a,B-h)|early;
      });
      const empty=score(row);
      for(let a=0;a<=b;a++){
        const t=a>1?(1<<(a-1))-1:0;
        row[n-1]=active(a,b)|(sample===1?t:sample===2?rand()&t:0);
        const add=score(row);
        assert(eq(add.slice(b+1),empty.slice(b+1)));
        assert(add[b]-empty[b]===topScore(b,c,r,a));
        assert((add[b]-empty[b]===choose(B,c))===(a===Math.max(0,c-r)));
        ++seen;if(b<c-1||r>c+1)++late;if(sample===2)++varied;
      }
    }
  }
  console.log('rank contrasts (all starts, two balanced centers when applicable, three earlier masks):',seen,'past old band:',late,'varied earlier:',varied);
}
function lex(a,b){if(!b)return 1;for(let i=a.length-1;i>=0;i--)if(a[i]!==b[i])return a[i]-b[i];return 0;}
function run(d,B,cutoff){
  // Older forcing only within ranks <=floor(B/2)+1. Enumerate later
  // rows and all earlier choices in the forced rows. -1 means no pruning.
  const n=1<<d, ranks=Array.from({length:n},(_,i)=>pc(i)), score=makeScore(d,B);
  const centers=cutoff===-1?[0]:[...new Set([B>>1,(B+1)>>1])];
  let N=0,opt=[],max=null;
  for(const c of centers){
    const A=Array(n).fill(0), opts=[];
    for(let i=0;i<n;i++){
      const r=ranks[i], cap=B-r;
      if(cap<0)continue;
      if(r<=cutoff){
        const a=Math.max(0,c-r);A[i]=active(a,cap);
        if(a>=2)opts.push([i,(1<<(a-1))-1,A[i]]);
      }else opts.push([i,(2<<cap)-1,0]);
    }
    function rec(t){
      if(t!==opts.length){const [i,end,base]=opts[t];for(let x=0;x<=end;x++){A[i]=base|x;rec(t+1);}return;}
      ++N;const v=score(A),cmp=lex(v,max);
      if(cmp>0){max=v;opt=[];}
      if(cmp>=0)opt.push(A.slice());
    }
    rec(0);
  }
  assert(opt.every(s=>s.every((x,j)=>x===(s[0]>>ranks[j]))));
  const winners=opt.map(s=>s[0]).sort((a,b)=>a-b);
  console.log('caps',d,B,'older cutoff',cutoff,'literal candidates',N,'coefficients high first',max.slice().reverse().join(','),'symmetric masks',winners.join(','));
  return winners;
}
function rankFiveAtSeven(){
  // At b=2, rank-five choices are fully unpruned; all masks in the only
  // earlier row that may contain weight 2 (rank zero) are fully unpruned.
  // Other earlier weights, below b in their own rows, cannot affect L_2:
  // separate adjacent gaps and terminal/earlier regimes (see proof).
  const d=5,B=7,n=1<<d,s=makeScore(d,B),b=2,candidates=[];
  for(const c of [3,4]){
    let max=-1,T=[];
    const rows=Array.from({length:n},(_,e)=>active(Math.max(0,c-pc(e)),B-pc(e)));
    for(let early=0;early<1<<(c-1);early++)for(let top=0;top<1<<(b+1);top++){
      rows[0]=active(c,B)|early;rows[n-1]=top;
      const val=s(rows)[b];
      if(val>max){max=val;T=[];}
      if(val===max)T.push([early,top]);
    }
    candidates.push([max,T]);
  }
  assert(eq(candidates,[[35,[[0,7],[1,7],[2,7],[3,7]]],[37,[[6,7]]]]));
  // c=4 wins, then the only possible earlier optimizer is cap 2.
  const winner=run(5,2,2);
  assert(eq(winner,[6]));
  const mask=active(4,7)|winner[0];
  console.log('caps 5 7: exact branch/tie at b=2 after 96 literal root/top checks',JSON.stringify(candidates),
    'symmetric final mask',mask,'coefficients high first',s(Array.from({length:n},(_,e)=>mask>>pc(e))).reverse().join(','));
}
rankContrast();
const answer4=[[1],[2,3],[6],[13],[29],[58,59]];
const answer5=[[1],[2,3],[6],[13],[29],[58,59],[122,123]];
for(let B=0;B<=5;B++)assert(eq(run(4,B,Math.min(4,B,(B>>1)+1)),answer4[B]));
for(let B=0;B<=6;B++)assert(eq(run(5,B,Math.min(5,B,(B>>1)+1)),answer5[B]));
rankFiveAtSeven();
// A literal complete (not pruned on rank shapes) check at a small boundary.
assert(eq(run(4,2,-1),[6]));
