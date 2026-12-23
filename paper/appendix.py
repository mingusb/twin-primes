#!/usr/bin/env python3
"""Build the stand-alone, searchable Lean appendix with LuaLaTeX and minted.

Only the surviving project files in the unified Lean build are typeset. The included PaperLib specification
is marked separately. No build directory, generated data packet, or dependency
checkout contributes listings.
"""
import argparse
import concurrent.futures
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import pymupdf as pdf

ROOT = Path(__file__).resolve().parents[1]
CACHE = ROOT / ".fact-cache" / "appendix"
TITLE = "A Calculator for Twin-Prime Bounds"
BASE = "https://github.com/mingusb/twin-primes/blob/main/"
OUT = ROOT / "PrimeWindows-Appendix.pdf"
GROUPS = [
    ("Core results", "src/*.lean"),
    ("Brun’s constant", "src/brun/*.lean"),
    ("External applications and examples", "src/erdos1057/*.lean"),
    ("Additional example", "src/examples/*.lean"),
    ("Sieve estimates with the analytic library", "calculator/close/Strip/*.lean"),
    ("Counting by the number of prime factors", "research/gap-two/modules.txt"),
    ("Calculator and extensions", "calculator/*.lean"),
    ("Recurring gaps with the 50-shift sieve", "calculator/recurrence/*.lean"),
    ("PaperLib statement · vendored under its own licence", "src/PaperLib/NumberTheory/Prime/*.lean"),
    ("Audit programs", "paper/PaperCitations*.lean"),
]

HEAD = r"""\documentclass[10pt,letterpaper]{article}
\usepackage[letterpaper,hmargin=.70in,top=.84in,bottom=.72in,headheight=15pt,headsep=17pt]{geometry}
\usepackage{amsmath,fontspec,xcolor,minted2,fancyhdr}
\usepackage[hidelinks]{hyperref}
\directlua{luaotfload.add_fallback("mathbackup",{"file:FreeSerif.ttf:mode=harf;","file:DejaVuSans.ttf:mode=harf;"})}
\setmainfont{Latin Modern Roman}
\setsansfont{Latin Modern Sans}
\setmonofont{DejaVu Sans Mono}[RawFeature={fallback=mathbackup},Scale=0.95]
\definecolor{navy}{HTML}{18395D}
\definecolor{grayline}{HTML}{58677A}
\pagestyle{fancy}\fancyhf{}
\fancyhead[L]{\sffamily\small\color{navy}A Calculator for Twin-Prime Bounds}
\fancyhead[R]{\sffamily\small\color{navy}\sourcefile}
\renewcommand{\theFancyVerbLine}{\sffamily\fontsize{6.5}{7}\selectfont\color{grayline}\arabic{FancyVerbLine}}
\newcommand{\codesize}{\fontsize{8}{9.85}\selectfont}
\setminted{style=friendly,linenos,numbersep=7pt,xleftmargin=18pt,fontsize=\codesize,breaklines,breakanywhere,breaksymbolleft={},firstnumber=1,tabsize=2}
\newcommand{\sourcefile}{}
\newcommand{\listingfile}[2]{\clearpage\typeout{START #1 \thepage}\renewcommand{\sourcefile}{#1.lean}\noindent{\sffamily\bfseries\large\color{navy}#1.lean}\par\smallskip\inputminted{lean4}{#2}}
\begin{document}
"""


def original_groups():
    seen = set()
    for section, glob in GROUPS:
        if glob.endswith("/modules.txt"):
            manifest = ROOT/glob
            names = manifest.read_text().splitlines()
            if any(not re.fullmatch(r"[A-Za-z][A-Za-z0-9]*", n) for n in names):
                raise ValueError("Invalid module in "+glob)
            files = [manifest.parent/(n+".lean") for n in names]
        else:
            files = [p for p in sorted(ROOT.glob(glob)) if p.is_file() and p.name!="ProofAudit.lean"]
        for p in files:
            tag = p.relative_to(ROOT).as_posix()
            if not re.fullmatch(r"[a-zA-Z0-9./-]+", tag) or tag in seen:
                raise ValueError(tag)
            seen.add(tag)
        for k in range(0,len(files),24):
            yield section, files[k:k+24]


def inventory():
    ordered = {}
    for section, originals in original_groups():
        for original in originals:
            ordered[original.relative_to(ROOT).as_posix()] = (section, [])
    base = ROOT / "Lean"
    seen = set()
    with (base / "sources.tsv").open(encoding="utf-8", newline="") as f:
        for row in csv.DictReader(f, delimiter="\t"):
            if not row["source"].startswith("https://github.com/mingusb/twin-primes/"):
                continue
            path = row["path"]
            if not re.fullmatch(r"Proofs/(?:[a-zA-Z0-9-]+/)*[a-zA-Z0-9-]+\.lean", path) or path in seen:
                raise ValueError("Invalid source path " + path)
            seen.add(path)
            file = base / path
            if hashlib.sha256(file.read_bytes()).hexdigest() != row["compiled_source_sha256"]:
                raise ValueError("Source differs from the checked build " + path)
            ordered[row["prior_path"]][1].append(file)
    if not seen or "Proofs/Solution.lean" in seen:
        raise ValueError("Invalid proof inventory")
    sections = {}
    for section, files in ordered.values():
        sections.setdefault(section, []).extend(files)
    sections["Combined proof import"] = [base / "Proofs/Solution.lean"]
    for section, files in sections.items():
        for k in range(0, len(files), 24):
            yield section, files[k:k+24]


def visible_lines(file):
    # Preserve the original number on every line of code. Repeated empty
    # lines left by pruning would otherwise create entire blank pages.
    lines = file.read_text(encoding="utf-8").splitlines()
    out = []
    for n, line in enumerate(lines, 1):
        if not line.strip() and (not out or not out[-1][1].strip()):
            continue
        out.append((n, line))
    if out and not out[-1][1].strip():
        out.pop()
    if not out:
        raise ValueError("Empty module " + str(file))
    return out, len(lines)


def numbered_listing(file, target):
    lines, count = visible_lines(file)
    listing = r"\listingfile{" + file.stem + "}{" + target.name + "}\n"
    if count == len(lines):
        shutil.copyfile(file, target)
        return listing
    target.write_text("".join(line + "\n" for _, line in lines), encoding="utf-8")
    mapped = r"\ifcase\value{FancyVerbLine}" + "".join(r"\or{" + str(n) + "}" for n,_ in lines) + r"\fi"
    return (r"\let\originalNumber\theFancyVerbLine" + "\n" +
            r"\renewcommand{\theFancyVerbLine}{\sffamily\fontsize{6.5}{7}\selectfont\color{grayline}" +
            mapped + "}\n" + listing + r"\let\theFancyVerbLine\originalNumber" + "\n")


def render(group):
    section, files = group
    digest = hashlib.sha256(HEAD.encode())
    for f in files:
        digest.update(f.relative_to(ROOT).as_posix().encode())
        digest.update(f.read_bytes())
        visible, physical = visible_lines(f)
        if len(visible) != physical:
            digest.update(b"compact-blank-lines-v1")
    cache = CACHE/digest.hexdigest()[:20]
    cache.mkdir(exist_ok=True,parents=True)
    pending = cache/"verified.json"
    if not pending.is_file():
        doc = HEAD
        for i, f in enumerate(files):
            doc += numbered_listing(f, cache / f"s{i}.lean")
        (cache/"book.tex").write_text(doc+r"\end{document}"+"\n")
        with (cache/"run.log").open("w") as log:
            result = subprocess.run(["lualatex","-interaction=nonstopmode","-halt-on-error",
                                     "-file-line-error","-shell-escape","book.tex"],cwd=cache,
                                    stdout=log,stderr=subprocess.STDOUT)
        trace = (cache/"book.log").read_text(errors="replace")
        if result.returncode or "Missing character:" in trace or "Overfull " in trace:
            lines = [s for s in trace.splitlines() if "Missing character:" in s or "Overfull " in s]
            raise RuntimeError(f"{cache} {lines[:3]} {trace[-750:] if result.returncode else ''}")
        starts = re.findall(r"^START (\w+) (\d+)",trace,re.M)
        if [s[0] for s in starts]!=[p.stem for p in files]:
            raise RuntimeError("Lost module boundaries in "+str(cache))
        with pdf.open(cache/"book.pdf") as document:
            for f,(_,j) in zip(files,starts):
                if f.name not in document[int(j)-1].get_text():
                    raise RuntimeError(f"Listing {f.name} displaced on page {j}")
        pending.write_text(json.dumps(starts))
        print("Typeset",files[0].name,"through",files[-1].name,flush=True)
    starts=json.loads(pending.read_text())
    return section,cache/"book.pdf",[(f.relative_to(ROOT).as_posix(),int(j)-1) for f,(_,j) in zip(files,starts)]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs",type=int,default=2)
    p.add_argument("--chunks",action="store_true",help="Typeset sections only")
    args = p.parse_args()
    groups = list(inventory())
    failures = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        tasks = [pool.submit(render,g) for g in groups]
        for f in concurrent.futures.as_completed(tasks):
            if f.exception():
                failures.append(f.exception())
                print("FAILED",f.exception(),flush=True)
    if failures:
        raise RuntimeError(f"{len(failures)} failed chunks")
    if not args.chunks:
        assemble([t.result() for t in tasks])

INK = (.08,.18,.24)
TEAL = (.02,.36,.34)
MUTED = (.29,.39,.43)
LINE = (.76,.83,.84)


def mark(page,x,y,text,size=10,font="helv",color=INK):
    page.insert_text((x,y),text,fontname=font,fontsize=size,color=color)


def go(page,x,y,w,h,target):
    item=dict(kind=pdf.LINK_GOTO, page=target, to=pdf.Point(0,0), zoom=0)
    if isinstance(target,str):
        item=dict(kind=pdf.LINK_URI,uri=target)
    page.insert_link(dict(item,**{"from":pdf.Rect(x,y,x+w,y+h)}))


def assemble(chunks):
    index=json.loads((ROOT/"Lean"/"proofmap.json").read_text())
    groups=[]
    starts={}
    sources={}
    size=0
    lines=0
    for group,f,names in chunks:
        if not groups or groups[-1][0]!=group:
            groups.append([group,size,[]])
        for name,offset in names:
            starts[name]=size+offset
            lines+=len((ROOT/name).read_text().splitlines())
            groups[-1][2].append((name,offset+size))
        with pdf.open(f) as d:
            size+=len(d)
    for i,(name,n) in enumerate(starts.items()):
        for j in range(n,size if i+1==len(starts) else list(starts.values())[i+1]):
            sources[j]=name
    if set(sources)!=set(range(size)):
        raise ValueError("Orphaned listing page")
    nindex=(len(index)+30)//31
    front=nindex+1
    book=pdf.open()
    for _ in range(front):
        book.new_page(width=612,height=792)
    for _,f,_ in chunks:
        with pdf.open(f) as d:
            book.insert_pdf(d,links=False,annots=False)
    def title(k,h,sub):
        p=book[k]
        mark(p,48,52,"COGNATORY     /     NUMBER THEORY",9,"hebo",TEAL)
        mark(p,449,52,"LEAN     "+("%02d" % (k+1)),9,"hebo",TEAL)
        p.draw_line((48,64),(564,64),color=TEAL,width=1.1)
        mark(p,48,101,h,23,"tiro")
        mark(p,48,126,sub,10.5,"helv",MUTED)
        return p
    cover=title(0,TITLE,"Brian Mingus     /     Cognatory, LLC     /     brian@cognatory.com")
    mark(cover,48,184,"Lean source appendix",22,"hebo")
    count=len(starts)
    mark(cover,48,210,f"{count:,} files     /     {lines:,} lines     /     {size:,} listing pages",11,"helv",MUTED)
    mark(cover,48,255,"Find a proof",12,"hebo",TEAL)
    for j,s in enumerate([
        "Select a section below or open the PDF bookmarks to find any file. The next pages follow",
        "the order of the paper. Each link opens the first source file for that calculation.",
        "The online index lists the individual declarations and their hypotheses.",
    ]):
        mark(cover,48,275+16*j,s,10.5)
    mark(cover,48,338,"Index in the paper",10,"hebo",TEAL)
    go(cover,45,322,119,24,1)
    mark(cover,190,338,"Search all declarations",10,"hebo",TEAL)
    go(cover,185,322,144,24,"https://mingusb.github.io/twin-primes/proofs/")
    toc=[[1,"Source appendix",1],[1,"Proofs in manuscript order",2]]
    for j,(g,pg,mods) in enumerate(groups):
        y=391+31*j
        mark(cover,48,y,f"{j+1:02d}",9,"hebo",TEAL)
        mark(cover,79,y,g,10.5)
        mark(cover,449,y,f"{len(mods)} files" if len(mods)!=1 else "1 file",9,"helv",MUTED)
        mark(cover,523,y,"L"+str(pg+1),10,"hebo",TEAL)
        cover.draw_line((48,y+9),(564,y+9),color=LINE,width=.5)
        go(cover,44,y-15,522,26,front+pg)
        toc.append([1,g,front+pg+1])
        toc.extend([2,Path(name).name,front+n+1] for name,n in mods)
    for j,s in enumerate([
        "These listings contain the project code retained for the 2,034 theorems cited in the paper.",
        "The unified build uses Lean 4.38.0-rc2. Dependencies and generated data are separate inputs.",
        "Repeated blank lines are omitted. Line numbers match the source files on GitHub.",
    ]):
        mark(cover,48,699+15*j,s,10,"helv",MUTED)
    for k in range(nindex):
        p=title(1+k,"Proofs in manuscript order",f"Part {k+1} of {nindex}   /   Select a title to open the listing.")
        for i,(slug,item) in enumerate(list(index.items())[k*31:k*31+31]):
            name="Lean/"+item["declarations"][0]["path"]
            pg=starts[name]
            y=156+i*18.4
            label=item["title"]
            fs=min(10,432/pdf.get_text_length(label,fontname="helv",fontsize=1))
            mark(p,48,y,str(31*k+i+1).zfill(2),8.5,"hebo",TEAL)
            mark(p,76,y,label,fs)
            mark(p,525,y,"L"+str(pg+1),9,"hebo",TEAL)
            p.draw_line((48,y+5),(564,y+5),color=LINE,width=.35)
            go(p,44,y-12,522,17,front+pg)
        mark(p,48,751,"Sections",9,"hebo",TEAL)
        go(p,44,734,75,24,0)
        if k+1<nindex:
            mark(p,470,751,"Next index page",9,"hebo",TEAL)
            go(p,457,734,104,24,k+2)
    for i,name in sources.items():
        p=book[i+front]
        mark(p,51,762,name,8,"helv",MUTED)
        go(p,48,748,315,22,BASE+name)
        mark(p,396,762,"Sections",8,"hebo",TEAL)
        go(p,390,748,49,23,0)
        mark(p,451,762,"Proof index",8,"hebo",TEAL)
        go(p,445,748,57,23,1)
        mark(p,523,762,"L"+str(i+1),8,"hebo")
    book.set_metadata(dict(title=TITLE+" - Lean source appendix",author="Brian Mingus",subject="Formal proof listings"))
    book.set_toc(toc,collapse=1)
    book.set_page_labels([dict(startpage=0,prefix="",style="i",firstpagenum=1),
                          dict(startpage=front,prefix="L",style="D",firstpagenum=1)])
    dest=CACHE/"joined.pdf"
    book.save(dest,garbage=3,deflate=True)
    book.close()
    with pdf.open(dest) as d:
        if len(d)!=front+size or len(d.get_toc())!=len(toc):
            raise ValueError("Missing pages or bookmarks")
        for f,n in starts.items():
            if Path(f).name not in d[front+n].get_text():
                raise ValueError("Redirected source " + f)
        for pg in d:
            for link in pg.get_links():
                if link["kind"]==pdf.LINK_GOTO and not (0<=link["page"]<len(d)):
                    raise ValueError(f"Bad index link on page {pg.number}")
    manifest={k:front+n+1 for k,n in starts.items()}
    (ROOT/"paper"/"appendix-pages.json").write_text(json.dumps(manifest,indent=2)+"\n")
    os.replace(dest,OUT)
    print(count,"files",lines,"source lines",size+front,"pages",flush=True)

if __name__ == "__main__":
    main()
