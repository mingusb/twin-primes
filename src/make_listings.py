"""Render the project's actual Lean text in dependency order."""
from pathlib import Path
import re
from verify_proofs import inputs,ordered,PAPER
def create():
    root=Path(__file__).resolve().parent
    begin=(root/'listings-head.tex').read_text()
    names=[x for x in ordered(inputs()) if x!=PAPER]
    body=[begin,r"""\begin{document}
\renewcommand{\thepage}{L\arabic{page}}
\newcommand{\leanlisting}[2]{\clearpage\pdfbookmark[0]{#1}{#1}\noindent{\sffamily\bfseries\Large\color{navy}#1.lean}\par\smallskip\inputminted{lean4}{#2}}"""]
    extra=['brun/Check','brun/BrunResult','brun/UpperResult','erdos1057/ApplySource']
    extra += ['brun/'+name for name in ["FineKernel","FineLog","FineCover","FinePart0","FinePart1","FinePart2","FineTotal","FineResult"]]
    # Keep page numbers for previously printed modules if the order is still valid.
    target = root/'LeanAppendix.tex'
    prior = re.findall(r'^\\leanlisting\{[^}]+\}\{(.+?)\.lean\}$',
                       target.read_text() if target.exists() else '',re.M)
    current = names + extra
    old = [m for m in prior if m in current]
    plan = old + [m for m in current if m not in old]
    if len(set(plan)) != len(plan) or any(
        dep in names and plan.index(dep) >= plan.index(m)
        for m in names for dep in re.findall(r'^(?:public\s+)?import\s+(\S+)',
                                            (root/(m+'.lean')).read_text(),re.M)):
        plan = current
    body.extend(r'\leanlisting{'+n.split('/')[-1]+'}{'+n+'.lean}' for n in plan)
    body.append(r'\end{document}')
    (root/'LeanAppendix.tex').write_text('\n'.join(body)+'\n')
    print('Listing modules',len(names)+len(extra))
if __name__=='__main__': create()
