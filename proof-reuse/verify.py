"""Check exact original modules, archived declaration contents and the pruned source reconstruction."""
from pathlib import Path
import json,hashlib
here=Path(__file__).resolve().parent
def read(p):return (here/p).read_bytes()
def sha(s):return hashlib.sha256(s).hexdigest()
def test(ok,key):
 if not ok:raise ValueError(key)
def index(p,key='name'):
 with (here/p).open(encoding='utf-8')as f:
  data=list(map(json.loads,f))
 out={r[key]:r for r in data}
 test(len(out)==len(data),p)
 return out
def main():
 for row in read('SHA256SUMS').decode().splitlines():
  h,p=row.split('  ',1)
  test(sha(read(p))==h,p)
 mods=index('modules.jsonl');decl=index('catalog.jsonl');refs=index('references.jsonl')
 test(len(mods)==652 and len(decl)==3570 and set(refs)==set(decl),'inventory')
 lost={k:set(m['diagnostic_lines'])for k,m in mods.items()}
 src={k:read(m['source']).decode('utf-8').splitlines(keepends=True)for k,m in mods.items()}
 for k,m in mods.items():
  test(sha(read(m['source']))==m['before'],k)
  test(all(src[k][i-1].strip().startswith('#print axioms ')for i in lost[k]),k)
 for n,r in decl.items():
  m=r['module'];a=r['start'];b=r['end']
  test(1<=a<=b<=len(src[m]) and r['source']==mods[m]['source'],n)
  test(''.join(src[m][a-1:b])==r['text'] and sha(r['text'].encode())==r['sha256'],n)
  test(not lost[m].intersection(range(a,b+1)),n)
  lost[m].update(range(a,b+1))
  test({d for d,k in refs[n]['dependencies'] if d in decl and d!=n}==set(r['archive_dependencies']),n)
 for m,ls in src.items():
  text=''.join(l for i,l in enumerate(ls,1)if i not in lost[m])
  test(sha(text.encode())==mods[m]['pruned'],m)
 test(sum(map(len,lost.values()))==39791,'line count')
 print('Verified all 3,570 declarations, 39,791 removed lines and 652 modules before and after pruning.')
if __name__=='__main__':main()
