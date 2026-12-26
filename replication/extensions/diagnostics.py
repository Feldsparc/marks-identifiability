"""Exploratory analyses. Primary decisions and thresholds are left intact.
To verify from source archives, run replay.py --external-dir DIR --cap-only.
To refresh derived files in a working copy run this file with DIR --write.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as F
from pathlib import Path
import argparse, csv, json, re, sys, zipfile
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
import appellate_citations as ac
import scdb_census as sc
import combinatorics as co

def require(condition, label):
    if not condition:
        raise ValueError(label)

@lru_cache(None)
def rates(w,d):
    """Count with only non-unanimous winner masks, then check full enumeration."""
    n = sum(w) + sum(d)
    q = n//2 + 1
    a = co.lineup_counts_ie(w,d,q)
    den = ok_b = ok_t = 0
    masks = list(range(1 << len(w)))
    yes = [sum(sz for i,sz in enumerate(w) if x & (1 << i)) for x in masks]
    for j in masks[1:]:
        sign = 1 if j.bit_count()%2 else -1
        eligible = [yes[x] for x in masks if x & j == 0]
        den += sign * (1 << len(eligible))
        ok_b += sign * (1 << sum(b < q for b in eligible))
        ok_t += sign * (1 << sum(b < n-q+1 for b in eligible))
    factor = 1 << ((1 << len(d))-1)
    counts = (den, den-ok_b, den-ok_t)
    require(tuple(x*factor for x in counts) ==
            (a['subset_defined'],a['binary_conflicts'],a['tri_divergences']), (w,d))
    return F(den-ok_b,den), F(den-ok_t,den)

def avg(pairs):
    items = list(pairs)
    return [sum(xs)/len(items) for xs in zip(*(rates(w,d) for w,d in items))]

def fields(x):
    return {"exact":str(x),"percent":round(100*float(x),8)}

def baselines(V):
    allpairs = [(w,d) for w,d,q in co.valid_lineups()]
    one = {}
    for w,d in allpairs:
        key = sum(w)+sum(d),w
        if key in one:
            require(rates(*one[key]) == rates(w,d), "dissent invariance")
        one[key] = (w,d)
    obs = [(tuple(r['S']),tuple(r['D'])) for r in V]
    out = {}
    for name,seq in [('all_lineups',allpairs),('one_per_N_S',list(one.values())),
                     ('observed_lineups',sorted(set(obs))), ('records',obs)]:
        b,t = avg(seq)
        out[name] = dict(count=len(seq),binary=fields(b),three_way=fields(t),
                         reduction_to_records=fields(1-avg(obs)[0]/b))
    return out

def extended_components(r,field,mode,J):
    comps = r[field+'_justices']
    ids = {x for xs in comps for x in xs}
    uf = sc.UnionFind(sorted(ids))
    for xs in comps:
        for x in xs:
            uf.union(xs[0],x)
    for x in sorted(ids):
        if mode == 'coauthor' and J[x]['opinion'] != '3':
            continue
        for f in ['firstAgreement','secondAgreement']:
            y = sc.parse_pos_int(J[x][f])
            if y in ids and (mode == 'all_dissent' or J[y]['opinion']=='2'):
                uf.union(x,y)
    return tuple(map(len,uf.components()))

def grouping(V,path,weights):
    j = defaultdict(dict)
    records = {r['caseId']: r for r in V}
    for r in sc.read_zipped_csv(path):
        if r['caseId'] in records and r['majority'] in ('1','2') and r['vote'] not in ('6','7'):
            j[r['caseId']][int(r['justice'])] = r
    second = [i for i in records for row in j[i].values() if sc.parse_pos_int(row['secondAgreement'])]
    out = dict(second_fields=len(second),records_with_second=len(set(second)))
    out["gregg_pointers"] = {i:[j['1975-173'][i][k] for k in ('opinion','firstAgreement','secondAgreement')]
                              for i in (95,99,102)}
    for mode in ('primary','coauthor','all_dissent'):
        cnt = Counter()
        tot = cw = 0
        changed = {}
        for cid,r in records.items():
            w,d = orig = tuple(r['S']),tuple(r['D'])
            if mode == 'coauthor':
                w = extended_components(r,'S',mode,j[cid])
            if mode != 'primary':
                d = extended_components(r,'D',mode,j[cid])
            require(max(w)<r['q']<=sum(w) and sum(w)+sum(d)==r['N'], cid)
            if (w,d) != orig:
                changed[cid] = {'before':orig,'after':(w,d)}
            cnt[co.classify_regime(w,d,r['q'])['regime']] += 1
            b,t = rates(w,d)
            if mode=='all_dissent':
                require((b,t)==rates(*orig),cid)
            tot += b
            cw += weights.get(cid,0)*b
        out[mode] = dict(regimes=cnt, changed=changed, census_binary=fields(tot/len(records)),
                         proximity_binary=fields(cw/sum(weights.values())))
    return out

def pinpoints(ext,ops,V,link,unique,nonunique):
    """Screen full raw JSON, selected lead and an individual W1500 interval separately."""
    pat = re.compile(r"428\s*U\.?\s*S\.?\s*(?:153,\s*)?169\s*,?\s*n\.?\s*15")
    gregg = '1975-173'
    keys = {('US',428,153),('SCT',96,2909)}
    ids = {r['caseId'] for r in V}
    require(all(unique[k]==gregg and k not in nonunique for k in keys),'Gregg identifiers')
    # Narrower, explicit attribution cue. Preserve offsets and all text outside
    # the pinpoint, including the possibility of a different unmasked key.
    attributed = re.compile(r"\bquoting\s+Gregg\s+v\.\s+Georgia,\s*"+pat.pattern, re.I)
    rows,modified,masked = [],[],[]
    for op in ops:
        if not (keys & op['keys_1500']):
            masked.append(op)
            modified.append(op)
            continue
        name,mem = op['member_path'].split('/',1)
        with zipfile.ZipFile(ext / ('cap-f2d' if name.startswith('f2d') else 'cap') / name) as archive:
            raw = archive.read(mem).decode('utf-8',errors='ignore')
        opinions = json.loads(raw)['casebody']['opinions']
        opinion = next((o for o in opinions if o.get("type")=="majority"),opinions[0])
        lead = ac.truncate_lead_text(opinion['text'])
        spans = ac.marks_match_spans(lead)
        require(ac.extract_window_keys(lead,spans,1500)==op['keys_1500'],op['cite'])
        near = any(pat.search(lead[max(0,s-1500):e+1500]) for s,e in spans)
        cues = [m for m in attributed.finditer(lead) if any(
            s-1500<=m.start() and m.end()<=e+1500 for s,e in spans)]
        edited = list(lead)
        for m in cues:
            edited[m.start():m.end()] = ' '*(m.end()-m.start())
            # Mask an adjacent parallel S.Ct. identifier as part of the same citation.
            parallel = re.match(r"\s*,\s*96\s*S\.?\s*Ct\.?\s*2909\b",lead[m.end():],re.I)
            if parallel:
                edited[m.end():m.end()+parallel.end()] = ' '*parallel.end()
        after = ac.extract_window_keys(''.join(edited),spans,1500)
        require(after - keys == op['keys_1500'] - keys,op['cite'])
        masked.append(dict(op,keys_1500=after))
        hits = sorted({unique[k] for k in op['keys_1500'] if k not in nonunique and unique.get(k) in ids})
        rows.append(dict(cite=op['cite'],date=op['decision_date'],member=op['member_path'],
                         raw=bool(pat.search(raw)),lead=bool(pat.search(lead)),local=near,explicit_quoting=bool(cues),
                         removed_by_mask=not bool(keys & after),targets=hits))
        modified.append(dict(op,keys_1500=op['keys_1500']-keys) if near else op)
    stress = ac.link_opinions_to_universe(modified,"keys_1500",unique,ids,nonunique)
    quote_only = ac.link_opinions_to_universe(masked,"keys_1500",unique,ids,nonunique)
    b = {r["caseId"]:rates(tuple(r["S"]),tuple(r["D"]))[0] for r in V}
    out = {k:sum(r[k] for r in rows) for k in ['raw','lead','local','explicit_quoting','removed_by_mask']}
    out['gregg_records'] = len(rows)
    for name,z in [('original',link),('omit_local_gregg_links',stress),('mask_quoting',quote_only)]:
        wt = z['lead_frac_weights']
        out[name] = dict(matched=z['n_matched_opinions'],targets=len(wt),
                         gregg_weight=str(wt.get(gregg,0)),
                         binary=fields(sum(v*b[k] for k,v in wt.items())/sum(wt.values())))
    return out, sorted(rows,key=lambda r:r['member'])

def target_deletions(target_sets, binary):
    """Omit one precedent globally, then give each surviving opinion one unit."""
    targets = sorted({cid for row in target_sets for cid in row})
    out = {}
    for cid in targets:
        values = []
        for row in target_sets:
            kept = [x for x in row if x != cid]
            if kept:
                values.append(sum(binary[x] for x in kept) / len(kept))
        out[cid] = {"matched": len(values), "binary": fields(sum(values) / len(values))}
    return out


def dissent_witnesses(entries):
    """Find positive text witnesses only. No legal labels or case-specific exceptions."""
    witnesses = {}
    for entry in entries:
        texts = [' '.join(o['lead_snippet'].split()) for o in entry['opinion_snippets']
                 if o['type'] == 'dissent']
        headings = []
        for text in texts:
            match = re.match(r"(?:Mr\. )?(Chief )?Justice ([\w’'-]+), (?:with whom (.+?) joins?, )?dissenting\. (.*)", text)
            if match:
                headings.append(match.groups())
        hits = set()
        for chief, author, _, body in headings:
            direct = re.match(r"I join Justice ([\w-]+)[’']s dissent(?:ing opinion)?\b", body)
            if direct and direct[1] != author:
                hits.add((author, direct[1]))
            for _, other, joined, _ in headings:
                if author == other or not joined or 'as to' in joined:
                    continue
                if (re.search(r"\bJustice " + re.escape(author) + r"\b", joined)
                        or (chief and 'The Chief Justice' in joined)):
                    hits.add((author, other))
        if hits:
            witnesses[entry['caseId']] = [list(pair) for pair in sorted(hits)]
    return witnesses


def robustness(target_sets, binary, headers):
    return {
        "opinion_target_sets": target_sets,
        "single_deletions": target_deletions(target_sets, binary),
        "dissent_witnesses": dissent_witnesses(headers["entries"]),
    }


def run(ext,scdb,ops,link,write=False):
    V = scdb['V_primary']
    index = scdb['global_index']
    nonunique = {(k[0],int(k[1]),int(k[2])) for k in (x.split(':') for x in index['nonunique_keys'])}
    path = ext/'scdb-2026r1'/'SCDB_2026_01_justiceCentered_Citation.csv.zip'
    weights = link['lead_frac_weights']
    with (ROOT/'results/v_primary_census.csv').open(encoding='utf-8') as f:
        census = {r['caseId']:r for r in csv.DictReader(f)}
    require(len(V)==len(census)==241,'census length')
    for r in V:
        cid = r['caseId']
        require(r['lineup_key']==census[cid]['lineup_key'],cid)
        require(abs(weights.get(cid,0)-F(census[cid]['cap_w1500_weight']))<=F(1,2000000),cid)
    p,rows = pinpoints(ext,ops,V,link,index['unique_map'],nonunique)
    summary = {'baselines':baselines(V),'groups':grouping(V,path,weights),'pinpoints':p,
               'exact_weights':{k:str(v) for k,v in weights.items()}}
    target_sets = sorted(ids for _, ids in link["matched_ops"])
    binary = {r["caseId"]: rates(tuple(r["S"]), tuple(r["D"]))[0] for r in V}
    headers = json.loads((ROOT / "results/top20_headers_raw.json").read_text())
    extra = robustness(target_sets, binary, headers)
    for name,data in [('diagnostics.json',summary),('gregg_links.json',rows),('robustness.json',extra)]:
        file = ROOT/'extensions'/name
        content = json.dumps(data,indent=2,sort_keys=True,ensure_ascii=False)+'\n'
        if write:
            file.write_text(content,encoding='utf-8')
        else:
            require(file.read_text(encoding='utf-8')==content,name)
    print("Dissent invariance, baseline weights, coalition variants and local pinpoint checks complete.")

if __name__=='__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument("directory",type=Path)
    ap.add_argument("--write",action="store_true")
    args = ap.parse_args()
    sys.path.insert(0,str(ROOT))
    import replay
    files = replay.verify_external(args.directory,cap_only=True)
    data = sc.evaluate_scdb_census(files["SCDB_2026_01_caseCentered_Citation.csv.zip"],
                                   files["SCDB_2026_01_justiceCentered_Citation.csv.zip"])
    ops,_ = ac.extract_cap_appellate_marks(args.directory)
    idx = data['global_index']
    bad = {(k[0],int(k[1]),int(k[2])) for k in (x.split(':') for x in idx['nonunique_keys'])}
    link = ac.link_opinions_to_universe(ops,"keys_1500",idx["unique_map"],{r["caseId"] for r in data['V_primary']},bad)
    run(args.directory,data,ops,link,write=args.write)
