"use strict";
const phases=[2,16,34,58,82,100,106,118];
const probes=[{J:12813429,depth:10},{J:12817698,depth:15}];
const P=[6,12,24,120,840,2520,5040,55440,720720,1441440,4324320,21621600,367567200,6983776800];
const prime=n=>{for(let d=2;d*d<=n;d++)if(n%d===0)return false;return n>1;};
const aux=Array.from({length:4996},(_,i)=>i+5).filter(l=>prime(l)&&P.some(p=>p%(l-1)===0));
const factor=aux.filter(l=>l<=197).map(l=>{let r=0;while((25+24*r)%l!==0)r++;return [l,r];});
function power(a,e,l){let b=1;while(e){if(e%2)b=b*a%l;e=Math.floor(e/2);a=a*a%l;}return b;}
function fuel(l,w){let f=0,n=l;while(n<w+l){n*=2;f++;}return f;}
const groups=phases.map(()=>[]);
const keys=[], dictionary=new Map();
for(const l of aux){
 const image=new Uint8Array(l);for(let t=0;t<l;t++)image[t*(t-1)*(t+1)%l]=1;
 const seeds=phases.map(()=>0n);
 for(let r=0;r<l;r++){
   const x=(25+24*r)%l;if(!x)continue;
   const base=power(x,120,l);let step=base,h=1;
   while(h<3&&step!==1){step=step*base%l;h++;}
   if(step!==1)continue;
   for(let i=0;i<phases.length;i++){
      let y=power(x,phases[i],l), ok=false;
      for(let j=0;j<h;j++){if(image[(y+l-x)%l]){ok=true;break;}y=y*base%l;}
      if(!ok)seeds[i]|=1n<<BigInt(r);
   }
 }
 for(let i=0;i<groups.length;i++)if(seeds[i]!==0n){
   const key=l+":"+seeds[i].toString(16);
   if(!dictionary.has(key)){dictionary.set(key,keys.length);keys.push([l,seeds[i]]);}
   groups[i].push(dictionary.get(key));
 }
}
function litMask(probe,i) {
 const width=2**probe.depth;
 const table=groups[i].map(index=>{
   const [l,s]=keys[index], flags=new Uint8Array(l);
   for(let u=0;u<l;u++)flags[u]=Number((s>>BigInt(u))&1n);
   return [l,flags];
 });
 let mask=0n,composite=0n;
 for(let j=0;j<width;j++){
  const a=probe.J+j;
  if(table.some(([l,f])=>f[a%l]!==0))mask|=1n<<BigInt(j);
  if(factor.some(([l,r])=>a%l===r))composite|=1n<<BigInt(j);
 }
 const alive=((1n<<BigInt(width))-1n)^(mask|composite);
 return [mask,composite,alive];
}
function pop(n){return n.toString(2).split("1").length-1;}
const refs=probes.map(p=>phases.map((_e,i)=>litMask(p,i)));
const hex=x=>"0x"+x.toString(16);
const pad=(xs,n)=>xs.reduce((a,b,i)=>a+(i?(i%n===0?",\n  ":","):"")+b,"");
const rows=keys.map(([l,s])=>"⟨"+l+","+hex(s)+","+fuel(l,1024)+","+fuel(l,32768)+"⟩");
const fields=[
 "def patterns : Array Pattern := #[\n  "+pad(rows,9)+"]",
 "def phaseIds : Array (Array Nat) := #[\n  "+groups.map(ids=>"#["+ids.join(",")+"]").join(",\n  ")+"]",
 "def factorRows : Array Pattern := #[\n  "+pad(factor.map(([l,r])=>"⟨"+l+","+hex(1n<<BigInt(r))+","+fuel(l,1024)+","+fuel(l,32768)+"⟩"),9)+"]"
];
const sampleIndices=[1,6];
console.log(JSON.stringify({
  phases,probes,aux:aux.length,factorCount:factor.length,keyCount:keys.length,
  references:groups.map(x=>x.length),expectedCounts:refs.map(ar=>ar.map(x=>pop(x[2]))),
  sampleIndices,samples:refs.map(a=>sampleIndices.map(i=>a[i].map(hex))),lean:fields.join("\n\n")
}));
