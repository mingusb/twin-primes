"""Check the source fingerprints for a local reproduction of the Brun proof.

This can be run without a Lean installation. The hash checks cover the inputs
and generated Lean sources, while the replay commands check the proofs.
"""
from hashlib import sha256
import json
from pathlib import Path
import argparse

ROOT = Path(__file__).resolve().parents[1]


def digest(f):
    return sha256(f.read_bytes()).hexdigest()


def check(src, blocks):
    rec = json.loads((ROOT/'evidence'/'brun_replay.json').read_text())
    static = [ROOT/'BrunKernel.lean', ROOT/'brun/BrunResult.lean', ROOT/'brun/UpperResult.lean']
    for path in static + [src/'Table19.lean', src/'TableCredit.lean']:
        if digest(path) != rec['sha256'][path.name]:
            raise ValueError('source mismatch for ' + path.name)
    if digest(blocks) != rec['sha256']['blocks.xz']:
        raise ValueError("data checksum mismatch")
    files = sorted(src.glob('TallyS*.lean')) + [src/'Table19.lean']
    if len(files) != rec['generated_modules']:
        raise ValueError("packet module count mismatch")
    manifest = ''.join(digest(f)+'  '+f.name+'\n' for f in files)
    if sha256(manifest.encode()).hexdigest() != rec['sources_sha256']:
        raise ValueError("packet source mismatch")
    fine = json.loads((ROOT/'evidence'/'brun_refined.json').read_text())
    for name, expected in fine['sha256'].items():
        if digest(ROOT/'brun'/name) != expected:
            raise ValueError('refinement mismatch for ' + name)
        if (src/name).exists() and digest(src/name) != expected:
            raise ValueError('rebuilt refinement mismatch for ' + name)
    return rec['sources_sha256']


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('packets', type=Path)
    p.add_argument('blocks', type=Path)
    a=p.parse_args()
    print("Publication sources match", check(a.packets,a.blocks))
