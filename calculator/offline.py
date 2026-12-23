#!/usr/bin/env python3
"""Bundle the exact interactive calculator in one HTML file, including its data."""
import argparse
from base64 import b64encode
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
SITE = HERE.parent / "docs"
OUTPUT = HERE / "TwinPrimes.html"


def make():
    html = (SITE / "index.html").read_text()
    icon = b64encode((SITE / "icon.svg").read_bytes()).decode("ascii")
    html = html.replace('"icon.svg"', '"data:image/svg+xml;base64,' + icon + '"')
    html = html.replace('href="./"', 'href="#"')
    css = re.compile(r'<link rel="stylesheet" href="([\w.-]+\.css)">')
    js = re.compile(r'<script defer src="([\w.-]+\.js)"></script>')
    scripts = []

    def read(name, element):
        code = (SITE / name).read_text()
        if ("</" + element) in code.lower():
            raise ValueError(f"{name} contains an HTML end tag")
        return f"<{element}>\n{code}\n</{element}>"

    html = css.sub(lambda m: read(m[1], "style"), html)
    for name in js.findall(html):
        scripts.append(read(name, "script"))
    html = re.sub(r'(?m)^[ \t]*' + js.pattern + r'[ \t]*\n?', "", html)
    if not scripts or "<script " in html or html.count("</body>") != 1:
        raise ValueError("Unrecognized website entry point")
    return html.replace("</body>", "\n".join(scripts) + "\n</body>")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    content = make().encode("utf-8")
    if args.check:
        if not OUTPUT.exists() or OUTPUT.read_bytes() != content:
            raise SystemExit("Offline calculator has changed. Run python3 calculator/offline.py.")
    else:
        OUTPUT.write_bytes(content)
    print(OUTPUT.name, len(content), "bytes")
