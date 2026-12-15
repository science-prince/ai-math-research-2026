from fano import verify,links,cycle
from pathlib import Path
def fmt(pair):return ''.join(map(str,pair))
def line(row):return ' '.join(map(fmt,row))+'\n'
def norm(row):
    j = row.index(min(row))
    return row[j:] + row[:j]
old,new=verify()
full = new+[(a,c,b) for a,b,c in old]
P = links(full)
s = ''.join(line([x]+norm(cycle({z:y for y,z in P[x].items()}))) for x in sorted(P))
Path('rotation8.txt').write_text(s)
Path('faces8.txt').write_text(''.join(line(row) for row in sorted(map(norm,full))))
