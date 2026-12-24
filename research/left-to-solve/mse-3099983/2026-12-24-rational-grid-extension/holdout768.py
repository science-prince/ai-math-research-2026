from pathlib import Path
import json
h=Path(__file__).resolve().parent
exec((h/'complete-restricted.py').read_text().split("if __name__")[0])
METRICS=(h/'near-metrics.json').read_text()
M=json.loads(METRICS)
TARGET=[(k,M[k]['A'],M[k]['B']) for k in ('minMax','minAbs','minRel')]
TARGET += [('Thomas 4x5',[0,6557625,13395456,19008000],[i*i for i in (420,2760,4520,7320,16212)]),('Thomas 4x4',[0,622080,275968,2889513],[i*i for i in (156,504,1176,1524)])]

main(TARGET,768,8,440)
