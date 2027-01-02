"""Enlarge only the unseen first-occurrence range of a validated C++ checkpoint.
Same LE layout as check_square_crossings_448.cc on its native Linux runner."""
import hashlib,re,struct,sys
from pathlib import Path
old, new=map(int,sys.argv[1:3])
inp,src_log,out=map(Path,sys.argv[3:])
assert 4<=old<new<=1023 and not out.exists()
raw=inp.read_bytes()
head=struct.Struct('<QIQIQIIIIQQIIIQ')
v=list(head.unpack_from(raw))
magic,pin,n,record,at,prev,last,longest,run,run_start,longest_start,missing,due,viol,dig=v
assert magic==0x2027010203549711 and pin==old and n>3
assert record<=old**2 and 1<=at<=n and viol==0 and due<=old
assert at>=1 and prev==last and 1<=longest_start<=n and run<=longest
log=src_log.read_text()
p=re.search(r'^progress '+str(n)+r' (\d+) (\d+) (\d+) ([a-f0-9]+)$',log,re.M)
assert p and [int(x) for x in p.groups()[:3]]==[record,missing,longest]
assert int(p[4],16)==dig
K=1<<20
offset=head.size+8*K
A=raw[offset:offset+8*(old**2+1)]
B=raw[offset+len(A):]
assert len(A)==8*(old**2+1) and len(B)==4*(old**2+1)
Fs=struct.unpack('<'+'Q'*(old**2+1),A)
Ds=struct.unpack('<'+'I'*(old**2+1),B)
assert sum(t==0 for t in Fs[1:])==missing
assert all(t<=n for t in Fs) and all(a<=record for a in Ds)
assert all(t==0 for t in Fs[record+1:])
qdelta=new**2-old**2
v[1]=new;v[11]+=qdelta
data=head.pack(*v)+raw[head.size:offset]+A+b'\0'*(8*qdelta)+B+b'\0'*(4*qdelta)
out.write_bytes(data)
print('WIDEN',old,new,'at',n,'peak',record,'digest',f'{dig:x}','previous-missing',missing,
      'new-missing',v[11],'input_sha256',hashlib.sha256(raw).hexdigest(),
      'output_sha256',hashlib.sha256(data).hexdigest())
