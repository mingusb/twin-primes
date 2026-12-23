#!/usr/bin/env python3
"""Check the link targets in main.tex against the Lean citation logs."""
from __future__ import annotations
import argparse
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
STD = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def get_cases():
    recorded = {}
    tables = ["citations.txt", "citations-e8.txt", "citations-lift.txt"]
    for line in (row for tab in tables for row in (HERE / tab).read_text().splitlines()):
        kind, m, s, n, axioms = line.split("|")
        deps = axioms.split(",") if axioms else []
        require(kind == "cited" and (m, s) not in recorded, line)
        require(set(deps) <= STD, f"Unexpected axiom in {n}")
        require(n == s or n.endswith("." + s), f"Wrong name {n}")
        recorded[m, s] = (n, deps)
    checks = []
    for path in (HERE/"PaperCitations433.lean", HERE/"PaperCitations436.lean",
                 ROOT/"calculator/recurrence/RecurrenceCitations.lean", ROOT/"research/gap-two/LiftCitations.lean"):
        body = path.read_text()
        checks += re.findall(r"^run_cmd auditOne .(\S+) .(\S+)$", body, re.M)
    require(len(checks) == len(recorded) and set(checks) == set(recorded), "Stale Lean citation audit")
    return recorded


def make():
    recorded = get_cases()
    tex = (HERE / "main.tex").read_text()
    ids = re.findall(r"\\proofref\{([\w-]+)\}", tex)
    require(len(set(ids)) == len(ids), "Repeated proof key")
    tags = (HERE / "citations.tsv").read_text().splitlines()
    source = {}
    for row in tags:
        key, title, items = row.split("\t")
        require(key not in source, key)
        source[key] = (title, items)
    require(set(ids) == set(source), "Missing citation anchor " + str(set(ids)^set(source)))
    for f in re.findall(r"\\go\{([^}]+)\}", tex):
        path = f if "/" in f else "src/" + f
        require((ROOT / (path + ".lean")).is_file(), f"Missing Lean source {f}")
    entries, used = {}, set()
    for key in ids:
        title, items = source[key]
        links = entries[key] = dict(title=title, declarations=[])
        for x in items.split():
            m, parts = x.split(":")
            files = [base / (m + ".lean") for base in
                     [ROOT/"src", ROOT/"calculator", ROOT/"calculator/close/Strip", ROOT/"calculator/recurrence", ROOT/"research/gap-two"]]
            paths = [p for p in files if p.is_file()]
            require(len(paths) == 1, f"Missing or duplicate module {m}")
            p = paths[0]
            mod = "Strip." + m if p.parent.name == "Strip" else m
            text = p.read_text()
            for suffix in parts.split(","):
                name, axioms = recorded[mod, suffix]
                hits = list(re.finditer(r"^(?:@\[.*?\]\s+)?(?:lemma|theorem)\s+" +
                                        re.escape(suffix) + r"(?=[\s:({\[])", text, re.M))
                if not hits and "." in suffix:
                    # A declaration can sit inside an explicit namespace block.
                    ns, _, local = suffix.rpartition(".")
                    block = re.compile(r"^namespace\s+" + re.escape(ns) + r"[ \t]*\n"
                                       r"(.*?)^end\s+" + re.escape(ns) + r"[ \t]*$", re.M | re.S)
                    decl = re.compile(r"^(?:lemma|theorem)\s+" + re.escape(local) +
                                      r"(?=[\s:({\[])", re.M)
                    hits = [hit for span in block.finditer(text)
                            for hit in decl.finditer(text, *span.span(1))]
                require(len(hits) == 1, f"Ambiguous source location {p} / {name}")
                line = 1 + text.count("\n", 0, hits[0].start())
                used.add((mod,suffix))
                links["declarations"].append(dict(module=mod, name=name,
                    path=p.relative_to(ROOT).as_posix(), line=line, axioms=axioms))
    require(used == set(recorded), "Unused theorem in citation log")
    return entries, len(used)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    obj, n = make()
    unified = json.loads((ROOT / "Lean/proofmap.json").read_text(encoding="utf-8"))
    require(list(unified) == list(obj), "Paper sections differ")
    after = ROOT / "Lean/Verification/all.checked"
    before = ROOT / "Lean/Verification/before-dce.checked"
    require(before.read_bytes() == after.read_bytes(), "Axiom audit changed during pruning")
    checked = {}
    for row in after.read_text().splitlines():
        mod, name, axioms, _ = row.split("\t")
        checked[name] = (mod, set(axioms.split(",")) if axioms else set())
    changes = {}
    seen = set()
    for key, entry in obj.items():
        actual = unified[key]
        require(entry["title"] == actual["title"] and
                [d["name"] for d in entry["declarations"]] ==
                [d["name"] for d in actual["declarations"]], "Changed citation " + key)
        for old, new in zip(entry["declarations"], actual["declarations"]):
            name = new["name"]
            seen.add(name)
            a, b = set(old["axioms"]), set(new["axioms"])
            require(checked[name] == (new["module"], b) and b <= STD, "Axiom audit failed for " + name)
            if a != b:
                changes[name] = {"original": sorted(a), "unified": sorted(b)}
    require(seen == set(checked), "Incomplete citation comparison")
    require(len(changes) == 17 and all(set(c["unified"]) == set(c["original"]) | {"Classical.choice"}
            for c in changes.values()), "Unexpected change in standard axioms")
    md = [
        "# What the Lean links check", "",
        f"The {len(obj)} links in the paper refer to {n:,} distinct theorems. Each entry opens "
        "the first line of the declaration in the unified Lean build. Read the hypotheses above "
        "the conclusion. A theorem with a premise establishes the conclusion only if that premise holds.", "",
        "[Search the statements](https://mingusb.github.io/twin-primes/proofs/) · "
        "[Source appendix](../PrimeWindows-Appendix.pdf) · "
        "[Check the export](../Lean/README.md#check-the-export)", "",
        "The [comparison table](CLAIMS.md) identifies outstanding inputs. The [unified index](../Lean/proofmap.json) "
        "records each theorem’s axioms. The [original index](proofmap.json) retains the earlier source locations. "
        "The [comparison](axiom-changes.json) lists the 17 proofs that also use classical choice in the unified build. "
        "Pruning left the axiom list of every theorem unchanged. "
        "Matching a mathematical claim in the paper to its Lean statement requires human review.", ""]
    for key, page in unified.items():
        md += [f"## {key}", "", "**" + page["title"] + "**", ""]
        for d in page["declarations"]:
            md.append(f"- [`{d['name']}`](../Lean/{d['path']}#L{d['line']})")
        md.append("")
    for filename, content in {"axiom-changes.json": json.dumps(changes, indent=2)+"\n",
                              "PROOFS.md":"\n".join(md),
                              "proofmap.json":json.dumps(obj, indent=2, ensure_ascii=False)+"\n"}.items():
        if args.write:
            (HERE / filename).write_text(content)
        else:
            require((HERE / filename).read_text()==content, f"Stale {filename}")
    print(f"{len(obj)} links confirmed, {n} distinct theorems")


if __name__ == "__main__":
    main()
