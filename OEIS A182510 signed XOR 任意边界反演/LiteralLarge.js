// Independent whole signed BigInt recurrence with no fixed-width truncation.
const N=Number(process.argv[1]),tm=Date.now();let x=0n,y=1n;const zeros=N>=0?[0]:[];
for(let n=2;n<=N;n++){let z=(y^BigInt(n))-x;x=y;y=z;if(y===0n)zeros.push(n);if(n%67108864===0)console.log("STEP",n,"zeros",JSON.stringify(zeros),"elapsedMs",Date.now()-tm);}
console.log("LITERAL",N,"zeros",JSON.stringify(zeros),"elapsedMs",Date.now()-tm,"EXIT_OK");