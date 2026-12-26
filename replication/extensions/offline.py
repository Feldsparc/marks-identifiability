"""Recount conditional rates and graphic endpoints from bundled inputs only.
The external replay independently reconstructs weights, partitions and text screens.
"""
import json, csv, sys, re
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from diagnostics import ROOT, require, baselines, rates, fields

def check_figure():
    a=json.loads((ROOT/'results/appellate_h2_h3_h5_h6.json').read_text())
    x=json.loads((ROOT/'results/exploratory_boilerplate_diagnostic.json').read_text())
    s=a['H2_H3_CAP_sensitivities']
    cases=[s['W_full'],a['H2_H3_primary_CAP_W1500'],s['W_1000'],s['W_500'],
           a['H2_H3_CourtListener']['CL_full_1977_2026'],
           x['CAP_W1500_excl_Gregg_Memoirs'],x['CourtListener_full_excl_Gregg_Memoirs']]
    expected=[]
    for i,c in enumerate(cases,1):
        expected.extend([(i-.11,c['cluster_boot_AB']),(i+.11,c['cluster_boot_C'])])
    h=a['H6']
    expected.extend([(4,h['primary_W_1500']['cluster_boot']),(5,h['sensitivities']['CAP_W_full']['cluster_boot'])])
    src=(ROOT/'paper/fig_appellate_windows.tex').read_text()
    rows=re.findall(r'line width=0\.75pt\] \(axis cs:([\d.]+),([\d.]+)\) -- \(axis cs:([\d.]+),([\d.]+)\)',src)
    require(len(rows)==len(expected)==16,"number of intervals")
    for (x1,y1,x2,y2),(idx,r) in zip(rows,expected):
        require((x1,x2)==(f'{idx:.2f}',)*2 and (y1,y2)==(f"{100*r['lo']:.2f}",f"{100*r['hi']:.2f}"),r)
    print("Figure 4 endpoints verified for all 16 intervals.")

def check_rates():
    data = json.loads((ROOT/'extensions/diagnostics.json').read_text())
    with (ROOT/'results/v_primary_census.csv').open(encoding='utf-8') as src:
        records=list(csv.DictReader(src))
    for r in records:
        for side in ('S','D'):
            # The census writer serializes an empty dissent list as "0".
            raw = r[side]
            r[side] = () if side == 'D' and raw == '0' else tuple(map(int, raw.split('-')))
            require(all(n > 0 for n in r[side]), (r['caseId'], side, raw))
        require(sum(r['S'] + r['D']) == int(r['N']), ('bench', r['caseId']))
    require(sum(not r['D'] for r in records) == 6, 'empty dissent in retained census')
    require(baselines(records)==data['baselines'],'table S10A')
    weights={k:F(v) for k,v in data['exact_weights'].items()}
    require(len(weights)==55 and sum(weights.values())==188,'primary weights')
    for key in ['primary','coauthor','all_dissent']:
        g=data['groups'][key]
        binary={}
        for r in records:
            cid=r['caseId']
            w,d=r['S'],r['D']
            if cid in g['changed']:
                change=g['changed'][cid]
                require([list(w),list(d)]==change['before'],cid)
                w,d=map(tuple,change['after'])
            binary[cid]=rates(w,d)[0]
        require(fields(sum(binary.values())/len(records))==g['census_binary'],key)
        require(fields(sum(weights[k]*binary[k] for k in weights)/188)==g['proximity_binary'],key)
        if key=='primary':
            primary=binary
    rows=json.loads((ROOT/'extensions/gregg_links.json').read_text())
    pin=data['pinpoints']
    require(len(rows)==pin['gregg_records']==76,'Gregg matches')
    for k in ('local','lead','raw','explicit_quoting','removed_by_mask'):
        require(sum(r[k] for r in rows)==pin[k],k)
    require(all(r['local']==r['lead']==r['raw'] for r in rows), 'pinpoint set identity')
    require(all(not r['removed_by_mask'] or r['explicit_quoting'] for r in rows), 'masked links')
    for key,flag in [('omit_local_gregg_links','local'),('mask_quoting','removed_by_mask')]:
        wt=defaultdict(F,weights)
        for r in rows:
            if not r[flag]:
                continue
            t=r['targets']
            for k in t:
                wt[k]-=F(1,len(t))
                if k!='1975-173':
                    wt[k]+=F(1,len(t)-1)
        z=pin[key]
        require(sum(wt.values())==z['matched'] and str(wt['1975-173'])==z['gregg_weight'],key)
        require(all(w>=0 for w in wt.values()) and sum(w>0 for w in wt.values())==z['targets'],key)
        require(fields(sum(wt[k]*primary[k] for k in wt)/z['matched'])==z['binary'],key)
    groups = data["groups"]
    require(set(groups["coauthor"]["changed"]) == {"1975-173"}, "coauthor grouping")
    require(groups["primary"]["regimes"]["A"] == 79, "regime A baseline")
    require(groups["all_dissent"]["regimes"]["A"] == 106, "regime A alternative")
    require(len(groups["all_dissent"]["changed"]) == 41, "changed dissent partitions")
    print("Table S10 weighting and both text variants verified from archived inputs.")

def check_robustness():
    from diagnostics import dissent_witnesses
    extra = json.loads((ROOT/'extensions/robustness.json').read_text())
    data = json.loads((ROOT/'extensions/diagnostics.json').read_text())
    rows = extra['opinion_target_sets']
    require(len(rows) == 188 and sum(map(len, rows)) == 240, 'opinion multiplicities')
    require(all(row and sorted(set(row)) == row for row in rows), 'unique targets')
    weights = defaultdict(F)
    for row in rows:
        for cid in row:
            weights[cid] += F(1, len(row))
    require(dict(weights) == {k: F(v) for k, v in data['exact_weights'].items()}, 'weights')
    comb = json.loads((ROOT/'results/combinatorics.json').read_text())
    lineups = comb['U_all_5_9_far_v0']
    lookup = {r['key']: F(r['binary_rate_num'], r['binary_rate_den']) for r in lineups['rows']}
    with (ROOT/'results/v_primary_census.csv').open(encoding='utf-8') as f:
        binary = {r['caseId']: lookup[r['lineup_key']] for r in csv.DictReader(f)}
    # Rebuild by redistributing each removed fraction among the other targets.
    require(set(extra['single_deletions']) == set(weights), 'complete deletion sweep')
    below = []
    threshold = sum(lookup.values()) / (2 * len(lookup))
    for removed, result in extra['single_deletions'].items():
        w = weights.copy()
        del w[removed]
        for row in rows:
            if removed in row:
                for cid in row:
                    if cid != removed:
                        w[cid] += F(1, len(row)*(len(row)-1))
        rate = sum(w[x]*binary[x] for x in w)/sum(w.values())
        require(sum(w.values()) == result['matched'] and fields(rate) == result['binary'], removed)
        if rate < threshold:
            below.append(removed)
    require(below == ['1975-173'], 'deletions below half the baseline')
    entries = json.loads((ROOT/'results/top20_headers_raw.json').read_text())['entries']
    hits = dissent_witnesses(entries)
    require(hits == extra['dissent_witnesses'] and len(hits) == 6 and len(entries) == 22,
            'dissent witnesses')
    require(sum(bool(dissent_witnesses([r])) for r in entries) == 6, 'per-case counting')
    require(all(len(dissent_witnesses(entries[:i] + entries[i+1:])) >= 5
                for i in range(len(entries))), 'single witness removal')
    require(5*5 > 22 and 4*5 <= 22, 'strict audit threshold')
    print("Recounted all 55 target deletions and six source witnesses on 22 records.")


if __name__=='__main__':
    check_figure()
    check_rates()
    check_robustness()
