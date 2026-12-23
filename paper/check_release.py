#!/usr/bin/env python3
"""Check local links, the listing inventory and a clean article build."""
import argparse
from collections import Counter
import csv
from hashlib import sha256
import appendix
import json
from pathlib import Path
import re
import subprocess
import tempfile
from urllib.parse import unquote
from zipfile import ZipFile, ZIP_DEFLATED

import pymupdf

ROOT = Path(__file__).resolve().parents[1]
PREFIX = "https://github.com/mingusb/twin-primes/"
LIVE = "https://mingusb.github.io/twin-primes/"
FRONT_LINKS = {
    "PrimeWindows-Research.pdf": LIVE,
    "research/gap-two/Scoring.pdf": LIVE + "?score=moving#momentQuartic",
}


def require(test, message):
    if not test:
        raise ValueError(message)


def path_check(src, url, base=ROOT):
    url = unquote(url.split("#")[0].split("?")[0])
    if not url:
        return
    if url.startswith(PREFIX):
        rel = url[len(PREFIX):]
        if rel.startswith("releases/"):
            known = {
                "releases/tag/2026-12-23",
                "releases/download/2026-12-23/PrimeWindows-proofs.ndjson.zst",
            }
            require(rel in known, f"Unrecognised release link in {src}: {url}")
            return
        url = re.sub(r"^(?:tree|blob|raw)/(?:refs/heads/)?(?:main|2026-12-23)/", "", rel)
        base = ROOT
    elif url.startswith(LIVE):
        base = ROOT / "docs"
        url = url[len(LIVE):]
        if not url or url.endswith("/"):
            url += "index.html"
    elif url.startswith(("http:", "https:", "mailto:")):
        return
    target = (base / url).resolve()
    require(target.is_relative_to(ROOT) and target.exists(), f"Broken path in {src}: {url}")


def check_sources():
    files = [*ROOT.glob("*.md"), ROOT/"Lean/README.md", ROOT/"proof-reuse/README.md"]
    for directory in ("paper", "src", "calculator", "research/gap-two"):
        files.extend((ROOT / directory).rglob("*.md"))
    for src in files:
        if {"node_modules", ".lake", ".fact-cache", "build"}.intersection(src.relative_to(ROOT).parts):
            continue
        for url in re.findall(r"\]\(([^ \n()]+)\)", src.read_text()):
            path_check(src, url, src.parent)
    for src in (ROOT / "docs").rglob("*.html"):
        for url in re.findall(r'(?:src|href)="([^"]+)"', src.read_text()):
            path_check(src, url, src.parent)
    for src in (ROOT / "docs").glob("*.js"):
        for url in re.findall(re.escape(PREFIX) + r"blob/main/[A-Za-z0-9_/.-]+\.[a-zA-Z]+", src.read_text()):
            path_check(src, url)
    pages = json.loads((ROOT / "paper/appendix-pages.json").read_text())
    tracked = subprocess.check_output(["git", "ls-files", "--", "*.lean"], cwd=ROOT, text=True).splitlines()
    original = {f.relative_to(ROOT).as_posix() for _, group in appendix.original_groups() for f in group}
    with (ROOT / "Lean/sources.tsv").open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    root = "Lean/Proofs/Solution.lean"
    compiled = {"Lean/"+r["path"] for r in rows} | {root}
    retained = {"Lean/"+r["path"] for r in rows if r["source"].startswith(PREFIX)} | {root}
    require(set(tracked) == original | compiled, "Unaccounted Lean sources")
    require(set(pages) == retained, "The appendix must cover exactly the retained project sources")
    require(list(pages) == [f.relative_to(ROOT).as_posix() for _, group in appendix.inventory()
                            for f in group], "The appendix order differs from the source inventory")
    for r in rows:
        if r["source"].startswith(PREFIX):
            path = r["prior_path"]
            require(path in original and sha256((ROOT/path).read_bytes()).hexdigest() == r["source_sha256"],
                    f"Wrong original file for {r['path']}")
    print(f"Checked {len(pages)} retained files, {len(compiled)-len(retained)} build inputs "
          f"and {len(original)} original files")
    return pages


def pdf_links(name, pages=None):
    kinds = Counter()
    with pymupdf.open(ROOT / name) as doc:
        if name in FRONT_LINKS:
            front = doc[0]
            buttons = {link.get("uri") for link in front.get_links()
                       if link["from"].y1 <= front.rect.height / 3
                       and link["from"].height >= 16}
            for url in (PREFIX.rstrip("/"), FRONT_LINKS[name]):
                require(url in buttons, f"Missing prominent page-one link in {name}: {url}")
        for page in doc:
            for link in page.get_links():
                kind = link["kind"]
                kinds[kind] += 1
                if kind == pymupdf.LINK_URI:
                    path_check(name, link["uri"])
                elif kind in (pymupdf.LINK_GOTO, pymupdf.LINK_NAMED):
                    require(0 <= link.get("page", -1) < len(doc),
                            f"Broken destination in {name} on page {page.number+1}")
        if pages:
            bookmarks = [(row[1], row[2]) for row in doc.get_toc() if row[0] == 2]
            require(bookmarks == [(Path(k).name, v) for k, v in pages.items()], "Bad file bookmarks")
            index = json.loads((ROOT / "Lean/proofmap.json").read_text(encoding="utf-8"))
            targets = [pages["Lean/"+d["declarations"][0]["path"]]-1 for d in index.values()]
            links = [link["page"] for page in range(1, min(pages.values())-1)
                     for link in doc[page].get_links()
                     if link["kind"] == pymupdf.LINK_GOTO and link["from"].y0 < 730]
            require(links == targets, "Wrong manuscript index targets")
            paths = iter(pages.items())
            path, start = next(paths)
            for next_path, end in [*paths, (None, len(doc)+1)]:
                for i in range(start, end):
                    links = doc[i-1].get_links()
                    require([l.get("uri") for l in links if "uri" in l] == [PREFIX+"blob/main/"+path]
                            and [l["page"] for l in links if l["kind"] == pymupdf.LINK_GOTO] == [0, 1],
                            f"Bad listing footer on page {i}")
                path, start = next_path, end
            for source, num in pages.items():
                path_check(name, source)
                require(1 <= num <= len(doc) and Path(source).name in doc[num-1].get_text(),
                        f"Wrong listing for {source} on page {num}")
        print(f"{name} · {len(doc)} pages, {sum(kinds.values())} links")


def score_note():
    """Check the one-page handout against a fresh build of the source."""
    source = ROOT / "research/gap-two/Scoring.tex"
    with tempfile.TemporaryDirectory() as tmp:
        clean = Path(tmp)
        (clean / source.name).write_bytes(source.read_bytes())
        result = subprocess.run(
            ["pdflatex", "-file-line-error", "-no-shell-escape", "-interaction=nonstopmode",
             "-halt-on-error", source.name], cwd=clean, capture_output=True)
        require(result.returncode == 0, result.stdout[-1200:].decode(errors="replace"))
        require("Overfull" not in (clean / "Scoring.log").read_text(errors="replace"),
                "The one-page equation has an overflowing box")
        with pymupdf.open(clean / "Scoring.pdf") as new, pymupdf.open(source.with_suffix(".pdf")) as old:
            require(len(new) == len(old) == 1, "The score note must be one page")
            require(new[0].get_text() == old[0].get_text(), "The score note PDF is stale")
            require(new[0].rect == old[0].rect == pymupdf.Rect(0, 0, 612, 792),
                    "The score note is not US Letter")
    print("Rebuilt the one-page score and verified the distributed text and paper size")


def article(destination):
    target = destination.resolve()
    require(target.suffix == ".zip", "Expected a .zip output path")
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        archive = folder / "sources.zip"
        with ZipFile(archive, "w", compression=ZIP_DEFLATED) as out:
            for name in ["main.tex", "TwinMacros.tex"]:
                out.write(ROOT / "paper" / name, name)
        clean = folder / "build"
        clean.mkdir()
        with ZipFile(archive) as data:
            data.extractall(clean)
        for _ in range(3):
            cmd = ["pdflatex", "-file-line-error", "-no-shell-escape",
                   "-interaction=nonstopmode", "-halt-on-error", "main.tex"]
            proc = subprocess.run(cmd, cwd=clean, capture_output=True)
            require(proc.returncode == 0, proc.stdout[-1200:].decode(errors="replace"))
        log = (clean / "main.log").read_text(errors="replace")
        bad = [line for line in log.splitlines() if re.search(
            r"Overfull|undefined references|Citation .+ undefined|Reference .+ undefined|multiply defined|pdfTeX warning", line)]
        require(not bad, "\n".join(bad[:10]))
        with pymupdf.open(clean / "main.pdf") as new, pymupdf.open(ROOT / "PrimeWindows-Research.pdf") as old:
            require(len(new) == len(old), "Article length differs")
            for i in range(len(new)):
                require(new[i].get_text() == old[i].get_text(), f"Article differs on page {i+1}")
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(archive.read_bytes())
    print("Rebuilt the article from the two archived sources and compared all pages")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--article-zip", type=Path, help="Also test the LaTeX build and write the source archive")
    args = parser.parse_args()
    inventory = check_sources()
    pdf_links("PrimeWindows-Research.pdf")
    pdf_links("PrimeWindows-Appendix.pdf", inventory)
    pdf_links("paper/status.pdf")
    pdf_links("research/gap-two/Scoring.pdf")
    if args.article_zip:
        score_note()
        article(args.article_zip)
