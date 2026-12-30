// Direct scalar recurrence modulo 2^w only, not signed actual values.
const W=Number(process.argv[1]);if(W<1||W>29)throw Error('width');
const M=2**W,P=3*M,mask=M-1;let x=0,y=0,rs=[],tm=Date.now();
for(let n=0;n<P;n++){let z=((y^(n&mask))-x)&mask;if(z===0)rs.push(n);x=y;y=z;}
if(x!==0||y!==0)throw Error('period endpoint');
const sha=x=>require("crypto").createHash("sha256").update(JSON.stringify(x)).digest("hex");
console.log('RESIDUES',rs.length,'sha',sha(rs),JSON.stringify(rs));
if(W>=21){
 const p0=new Set([0,36,1179684,1966068,1966080,2359332,3375360,3538980,4161792,5505012,5505024,5898228,5898240,6291444]),p1=new Set([983038,1572862,2555902,3145726]),p2=new Set([49139,380915,933875,1413107,1622003,3145715]);
 const rr=[rs.filter(n=>p0.has(n%6291456)),rs.filter(n=>p1.has(n%3145728)),rs.filter(n=>p2.has(n%3145728))];
 console.log('R3_RESIDUES',JSON.stringify(rr.map(x=>x.length)),'sha',sha(rr),JSON.stringify(rr));
}
console.log('EXIT_OK',Date.now()-tm);