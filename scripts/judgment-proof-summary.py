"""Recompute and check per-target stage summaries against the archived judgment-split proof runs."""
import hashlib
import json
import runpy
from pathlib import Path

m=runpy.run_path('scripts/judgment-split-demo.py')
report=m['REPORT']
read=m['read']
topologies=read(report/'proof-topology.json')
repeated=read(report/'verified-again.json')
output={'roots':{},'targets':{}}
verified=set()
for ids in ([22756],[26605,13263]):
    group='-'.join(map(str,ids))
    units={i:read(report/f'unit-{i}.json') for i in ids}
    pubfile=units[ids[0]].get('publication_file')
    p=read(report/pubfile) if pubfile else units[ids[0]]['publication']
    run=(m['ROOT']/p['plan']['log']).parent
    assert p['run']['exit']==0 and p['verified_members'] and len(p['verified_members'])==len(p['verified_names'])
    proof_hash=hashlib.file_digest((run/'proof/final.proof').open('rb'),'sha256').hexdigest()
    assert proof_hash==p['proof_sha256']
    nodes=topologies[group]
    reach={}
    for n in nodes:
        reach[n['node']]={n['batch']} if n['batch'] is not None else set.union(*(reach[c] for c in n['children']))
    jobs=p['jobs']
    def stages(physical, joins):
        out={}
        for kind in ('certificate','kernel','link','join'):
            selected=[r for r in jobs if r['stage']==kind and r['index'] in (joins if kind=='join' else physical)]
            out[kind]=dict(jobs=len(selected),created=sum(r['created'] for r in selected),
                           worker_seconds=sum(r['seconds'] for r in selected),
                           peak_bytes=max((r['scope_peak_bytes'] for r in selected),default=0))
        return out
    all_physical={r['index'] for r in jobs if r['stage']=='kernel'}
    all_joins={r['index'] for r in jobs if r['stage']=='join'}
    assigned_physical=set()
    assigned_joins=set()
    for i,u in units.items():
        name=u['recorder']['name']
        if len(ids)==1:
            physical={pc['batch'] for pc in p['pieces']}
        else:
            physical={row['batch'] for row in p['physical_batches'] if row['units']==[i]}
        assert len(physical)==len(u['native']['pieces'])
        prunes=[pr for pr in p['prunes'] if reach[int(pr['node'])]==physical]
        assert len(prunes)==1
        end=int(prunes[0]['node'])
        joins={j for j in all_joins if j<=end and reach[j]<=physical}
        assert not (physical&assigned_physical or joins&assigned_joins)
        assigned_physical|=physical
        assigned_joins|=joins
        status=p['target_checks'][name]
        receipt=repeated[str(i)]
        assert receipt['proof_sha256']==proof_hash and list(receipt['verification'])==[name]
        assert read(m['ROOT']/receipt['verification'][name]['log'])==status
        assert status['before_basis']=='empty' and status['conditional'] is False
        assert status['address']==u['native']['exports'][0]
        pieces=[]
        for idx,cp in zip(sorted(physical),u['native']['pieces'],strict=True):
            planned=next(pc for pc in p['pieces'] if pc['batch']==idx)
            assert planned['padded_cells']==cp['cost']['padded_cells'] and planned['rows']==cp['cost']['rows']
            pieces.append(dict(batch=idx,rule_rows=planned['rows'],padded_cells=planned['padded_cells'],
                               stages=stages({idx},set())))
        prwork=next(r for r in jobs if r['stage']=='prune_fit' and r['index']==end)
        v=p.get('verification_jobs',{}).get(name,p['verify'])
        output['targets'][str(i)]=dict(name=name,proof_group=group,piece_count=len(physical),pieces=pieces,
             recorder_seconds=u['recorder']['wall_seconds'],native_fit_seconds=u['costing']['seconds'],
             target_stages=stages(physical,joins),prune=dict(prunes[0],measured=prwork),
             strict_verify_seconds=v['seconds'],verifier=status)
    verified.update(p['verified_names'])
    output['roots'][group]=dict(root=p['plan_statistics']['after_root'],proof_sha256=proof_hash,
             logical_members=len(p['verified_names']),plan_seconds=p['plan']['seconds'],
             plan_peak_kib=p['plan']['peak_rss_kib'],pipeline_seconds=p['run']['seconds'],
             all_stages=stages(all_physical,all_joins),shared_stages=stages(all_physical-assigned_physical,all_joins-assigned_joins),
             final_worker=next(r for r in jobs if r['stage']=='final'),
             mixed_import_batches=p.get('mixed_import_batches',[]),manifest=p['manifest'])
output['distinct_verified_init_names']=len(verified)
assert output==read(report/'proof-summary.json'), 'proof summary differs from durable runs'
for i,r in output['targets'].items():
    print(i,r['piece_count'],r['target_stages'],r['strict_verify_seconds'])
print('Strict root members',len(verified))
