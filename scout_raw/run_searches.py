#!/usr/bin/env python3
"""Prior-art scout for PaperBruenDrudge: query OpenAlex, arXiv, Zenodo, GitHub (raw responses saved)."""
import json, urllib.request, urllib.parse, time, os, sys, re

OUT = os.path.dirname(os.path.abspath(__file__))
UA = 'afm-pipeline/1.0 (mailto:jpbald93@gmail.com)'

def get(url, name, headers=None, timeout=60):
    h = {'User-Agent': UA}
    if headers: h.update(headers)
    try:
        req = urllib.request.Request(url, headers=h)
        with urllib.request.urlopen(req, timeout=timeout) as r:
            data = r.read()
        open(os.path.join(OUT, name), 'wb').write(data)
        return data
    except Exception as e:
        print('ERR', name, e)
        open(os.path.join(OUT, name + '.err'), 'w').write(str(e))
        return b''

def oa(name, params):
    qs = urllib.parse.urlencode(params)
    url = 'https://api.openalex.org/works?' + qs
    d = get(url, name + '.json')
    try:
        j = json.loads(d)
        m = j.get('meta', {}); res = j.get('results', [])
        print(f"{name}: count={m.get('count')} returned={len(res)}")
        return m.get('count'), res
    except Exception as e:
        print(name, 'parse err', e); return None, []

def show(res, n=40):
    for w in res[:n]:
        au = ', '.join(a['author']['display_name'] for a in (w.get('authorships') or [])[:3])
        print(f"   {w.get('publication_year')} | {w.get('display_name','')[:110]} | {au[:60]} | {w.get('doi','')}")

# ---------- OpenAlex ----------
c, r = oa('oa_cl_2024', dict(filter='title_and_abstract.search:cameron-liebler,from_publication_date:2024-01-01', **{'per-page': 50}))
show(r)
c, r = oa('oa_cl_2026jun', dict(filter='title_and_abstract.search:cameron-liebler,from_publication_date:2026-06-01', **{'per-page': 50}))
show(r)
for nm, term in [('oa_cl_singer', 'cameron-liebler singer'), ('oa_cl_cyclic', 'cameron-liebler cyclic'),
                 ('oa_cl_quadric', 'cameron-liebler elliptic quadric'), ('oa_cl_bruen', 'bruen drudge'),
                 ('oa_bruen_drudge', 'bruen-drudge'), ('oa_cl_char', 'cameron-liebler characterisation'),
                 ('oa_cl_char2', 'cameron-liebler characterization'), ('oa_cl_subgroup', 'cameron-liebler subgroup cyclic')]:
    c, r = oa(nm, dict(search=term, **{'per-page': 25}))
    if c and c <= 40: show(r, 25)
# locate Bruen-Drudge 1999 and citing works
c, r = oa('oa_bd1999', dict(search='Bruen Drudge construction Cameron-Liebler line classes PG(3,q)', **{'per-page': 5}))
show(r, 5)
bd_id = None
for w in r:
    if 'bruen' in (w.get('display_name') or '').lower() and 'drudge' in (w.get('display_name') or '').lower():
        bd_id = w['id'].split('/')[-1]; print('BD id', bd_id, w['display_name']); break
if bd_id:
    c, r = oa('oa_cites_bd', dict(filter=f'cites:{bd_id}', **{'per-page': 100}))
    show(r, 100)
# recent 2025-2026 all Cameron-Liebler
c, r = oa('oa_cl_recent', dict(filter='title_and_abstract.search:cameron-liebler,from_publication_date:2025-01-01', **{'per-page': 50}))
show(r)
# ---------- arXiv ----------
def arxiv(name, query, maxr=100):
    url = 'https://export.arxiv.org/api/query?' + urllib.parse.urlencode(dict(search_query=query, max_results=maxr, sortBy='submittedDate', sortOrder='descending'))
    d = get(url, name + '.xml')
    txt = d.decode('utf-8', 'replace')
    tot = re.search(r'<opensearch:totalResults[^>]*>(\d+)<', txt)
    entries = re.findall(r'<entry>(.*?)</entry>', txt, re.S)
    print(f"{name}: total={tot.group(1) if tot else '?'} returned={len(entries)}")
    for e in entries[:60]:
        t = re.search(r'<title>(.*?)</title>', e, re.S)
        p = re.search(r'<published>(.*?)</published>', e)
        i = re.search(r'<id>(.*?)</id>', e)
        print('   ', (p.group(1)[:10] if p else ''), '|', ' '.join(t.group(1).split())[:120] if t else '', '|', (i.group(1) if i else ''))
    return entries
arxiv('arxiv_cl', 'all:"Cameron-Liebler"', 100)
arxiv('arxiv_bd', 'all:"Bruen-Drudge" OR all:"Bruen Drudge"', 50)
arxiv('arxiv_cl_singer', 'all:"Cameron-Liebler" AND all:Singer', 50)
arxiv('arxiv_cl_cyclic', 'all:"Cameron-Liebler" AND all:cyclic', 50)
arxiv('arxiv_cl_quadric', 'all:"Cameron-Liebler" AND all:quadric', 50)
# ---------- Zenodo ----------
def zenodo(name, q, size=50):
    url = 'https://zenodo.org/api/records?' + urllib.parse.urlencode(dict(q=q, size=size))
    d = get(url, name + '.json')
    try:
        j = json.loads(d); h = j.get('hits', {})
        print(f"{name}: total={h.get('total')} returned={len(h.get('hits', []))}")
        for x in h.get('hits', [])[:40]:
            md = x.get('metadata', {})
            print('   ', x.get('created', '')[:10], '|', md.get('title', '')[:110], '|', x.get('doi', ''))
    except Exception as e:
        print(name, e)
zenodo('zenodo_cl', 'Cameron-Liebler')
zenodo('zenodo_bd', 'Bruen-Drudge')
zenodo('zenodo_bruen_drudge', '"Bruen Drudge"')
# ---------- GitHub repo search ----------
def gh(name, q):
    url = 'https://api.github.com/search/repositories?' + urllib.parse.urlencode(dict(q=q, per_page=50))
    d = get(url, name + '.json')
    try:
        j = json.loads(d); print(f"{name}: total={j.get('total_count')}")
        for x in j.get('items', [])[:30]:
            print('   ', x.get('full_name'), '|', (x.get('description') or '')[:80])
    except Exception as e:
        print(name, e)
gh('github_cl', 'Cameron-Liebler')
gh('github_bd', 'Bruen-Drudge')
