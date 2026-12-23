"""Read-only search and retrieval of archived Prime Windows declarations."""
from pathlib import Path
from argparse import ArgumentParser
import json,sys
folder=Path(__file__).resolve().parent
def load():
 with (folder/'catalog.jsonl').open(encoding='utf-8')as f:
  return {r['name']:r for r in map(json.loads,f)}
def main():
 p=ArgumentParser(description=__doc__)
 p.add_argument('query',nargs='+',help='A fully qualified name or words to find')
 p.add_argument('--full',action='store_true',help='Print complete source for each match')
 p.add_argument('--deps',action='store_true',help='Include other archived declarations used by matches')
 p.add_argument('--json',action='store_true',help='Emit one JSON object per match')
 p.add_argument('--limit',type=int,help='Limit the number of search hits before following dependencies')
 a=p.parse_args()
 if a.limit is not None and a.limit<1:p.error('limit must be positive')
 if hasattr(sys.stdout,'reconfigure'):sys.stdout.reconfigure(encoding='utf-8')
 q=' '.join(a.query);terms=q.casefold().split();rows=load()
 if q in rows:names=[q]
 else:
  def match(r):
   h=' '.join([r['module'],r['name'],r['text']]).casefold()
   return all(t in h for t in terms)
  names=[n for n,r in rows.items()if match(r)]
  names.sort(key=lambda n:(-sum(t in n.casefold()for t in terms),n))
 names=names[:a.limit]
 if not names:sys.exit('No matches.')
 listed=set()
 def show(n):
  if n in listed:return
  listed.add(n);r=rows[n]
  if a.deps:
   for k in r['archive_dependencies']:show(k)
  if a.json:print(json.dumps(r,ensure_ascii=False));return
  loc=f"{r['source']} L{r['start']}–{r['end']}"
  print(n,loc,sep='  ')
  if a.full:
   print(r['text'].rstrip())
   if r['archive_dependencies']:print('Also uses',', '.join(r['archive_dependencies']))
   print()
 for n in names:show(n)
if __name__=='__main__':main()
