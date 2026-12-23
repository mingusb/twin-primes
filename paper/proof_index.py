#!/usr/bin/env python3
"""Locate every cited declaration in the printed appendix and build the offline index."""
from argparse import ArgumentParser

from pathlib import Path
from shutil import copyfile
import json
import re

import pymupdf as pdf
from appendix import visible_lines

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
WEB = ROOT / "docs" / "proofs"
LEAN = ROOT / "Lean"
ARTICLE = "PrimeWindows-Research.pdf"
LISTINGS = "PrimeWindows-Appendix.pdf"
ANCHOR = "https://github.com/mingusb/twin-primes/blob/main/paper/PROOFS.md#"


def need(test, msg):
    if not test:
        raise ValueError(msg)


def load(p):
    return json.loads(p.read_text(encoding="utf-8"))


def locate(article, listings):
    manuscript = {}
    for page in article:
        for link in page.get_links():
            url = link.get("uri", "")
            if url.startswith(ANCHOR):
                slug = url[len(ANCHOR):]
                need(slug not in manuscript, "Repeated manuscript anchor " + slug)
                manuscript[slug] = page.number + 1
    starts = load(HERE / "appendix-pages.json")
    locations = {}
    count = 0
    numbered = list(starts.items()) + [(None, len(listings)+1)]
    for (file, first), (_, end) in zip(numbered, numbered[1:]):
        expected, _ = visible_lines(ROOT / file)
        expected_numbers = [i for i, text in expected]
        numbers = []
        for page in range(first, end):
            words = listings[page-1].get_text("words")
            lines = [int(token) for x, y, right, _, token, *_ in words
                     if 59 < right < 63 and 50 < y < 742 and token.isdecimal()]
            for i in lines:
                locations[file, i] = page
            numbers.extend(lines)
        need(numbers == expected_numbers, f"Source lines do not match the PDF for {file} on pages "
             f"{first}–{end-1}: {len(numbers)} numbers, expected {len(expected_numbers)}")
        count += len(numbers)
    print(f"Matched all {count:,} printed line numbers in {len(starts):,} listings.", flush=True)
    return manuscript, locations


def build():
    index = load(LEAN / "proofmap.json")
    with pdf.open(ROOT / ARTICLE) as article, pdf.open(ROOT / LISTINGS) as listings:
        manuscript, locations = locate(article, listings)
    need(list(index) == list(manuscript), "Article citations and index order differ")
    types = {}
    for line in (LEAN / "statements.jsonl").read_text(encoding="utf-8").splitlines():
        item = json.loads(line)
        need(item["name"] not in types, "Duplicate statement " + item["name"])
        types[item["name"]] = item
    groups, by_name, sources = [], {}, {}
    for key, section in index.items():
        slot = len(groups)
        groups.append([key, section["title"], manuscript[key]])
        for entry in section["declarations"]:
            name = entry["name"]
            if name in by_name:
                by_name[name]["groups"].append(slot)
                continue
            path, line = entry["path"], entry["line"]
            if path not in sources:
                sources[path] = (LEAN / path).read_text(encoding="utf-8").splitlines()
            short = name.split(".")[-1]
            declaration = sources[path][line-1].strip()
            need(re.match(r"theorem\s+(?:\S+\.)?" + re.escape(short) + r"(?:\s|:|$)", declaration),
                 f"Wrong source line for {name} in {path}: {declaration}")
            need(entry["module"] == types[name]["module"], "Wrong module for " + name)
            by_name[name] = dict(name=name, path=path, line=line,
                                 page=locations["Lean/"+path, line], groups=[slot],
                                 statement=types[name]["type"], axioms=entry["axioms"])
    need(set(types) == set(by_name) == set(load(LEAN / "theorems.json")), "Missing declarations")
    records = list(by_name.values())
    print(f"Linked {len(records):,} distinct theorems to {len(groups)} paper entries.", flush=True)
    return "window.proofIndex=" + json.dumps(dict(groups=groups, records=records),
                         ensure_ascii=False, separators=(",", ":")) + ";\n"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Update the published index and PDFs")
    args = parser.parse_args()
    script = build().encode("utf-8")
    data = WEB / "data.js"
    if args.write:
        WEB.mkdir(exist_ok=True, parents=True)
        data.write_bytes(script)
        for file in (LISTINGS, ARTICLE):
            copyfile(ROOT/file, WEB/file)
    need(data.read_bytes() == script, "Stale index")
    for file in (LISTINGS, ARTICLE):
        need((WEB/file).read_bytes() == (ROOT/file).read_bytes(), "Outdated web copy of " + file)


if __name__ == "__main__":
    main()
