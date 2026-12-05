"""Select a bounded, stratified Init AIR sample from a recorder-census directory.

Usage: python3 select_init_sample.py COMPARISON_DIRECTORY OUTPUT_JSON
The comparison directory contains branch/*.jsonl from the recorder scan.
"""
import json
from pathlib import Path
import sys
root=Path(sys.argv[1]).resolve()
output=Path(sys.argv[2])
rows={}
for p in sorted((root/'branch').glob('*.jsonl'),key=lambda p:p.stat().st_mtime_ns):
 for l in p.open():
  try:r=json.loads(l)
  except ValueError:continue
  if 'index' in r and (r['index'] not in rows or rows[r['index']]['status']!='accepted'):rows[r['index']]=r
pools={k:[] for k in ('iota-certificate','projection-guard-fields','red-quot-lift','defeq-eta','defeq-struct','defeq-unit')}
for i,r in sorted(rows.items()):
 if r['status']=='accepted':
  for k,p in pools.items():
   if r.get('rules',{}).get(k,0):p.append(i)
def spread(xs,n):
 return xs if len(xs)<=n else [xs[j*(len(xs)-1)//(n-1)] for j in range(n)]
rare=set().union(*(set(p) for p in pools.values()))
selected=set().union(*(set(spread(p,50)) for p in pools.values()))
for i in spread(sorted(rare-selected),300-len(selected)) if len(selected)<299 else []:selected.add(i)
uniform=spread([i for i in sorted(rows) if i not in rare],500)
plan=[dict(index=i,category='rare',rows=rows[i].get('rows',8000001)) for i in sorted(selected)]+[dict(index=i,category='uniform',rows=rows[i].get('rows',8000001)) for i in uniform]
output.write_text(json.dumps(plan,indent=2)+'\n')
print('pools',{k:len(v) for k,v in pools.items()},'selected',len(selected),'uniform',len(uniform),'row skips',sum(r['rows']>20000 for r in plan))
