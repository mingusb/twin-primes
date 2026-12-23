"""Reproducibility and boundary tests for the fact engine. No downloads."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase, main
from math import isqrt
from contextlib import redirect_stdout
import io
from collections import Counter

import facts
from fact_bridge import emit
from fact_basis import complete,root,basis_audit, direct_test
from fact_data import panel, ROOT, label, evaluate, rule_versions
from fact_registry import registry
from point_audit import report
from prime_sources import sieve
from separate import split
import measurements

RULES = (ROOT/"facts.toml").read_text()


class Tests(TestCase):
    def test_profile_and_rules(self):
        fs=registry(RULES)
        self.assertEqual(len(fs),256)
        for x in [1,2,3,4,5,9,19,27,49,80,500,1003,15000,120000]:
            rows,truth=panel(x)
            full,info=complete(fs,x)
            b=root(x)
            self.assertTrue((b-1)**400 < (2*x+2)**101 <= b**400)
            self.assertEqual(info[1],sieve(b))
            columns=[bytes(0 if t is None else 1 if t else 2 for t in
                (getattr(measurements,"test_"+f.test)(r,*f.args) for r in rows)) for f in full]
            audit,flags,kinds=basis_audit(x,rows,truth,columns,info)
            self.assertEqual(kinds,truth)
            self.assertEqual(flags,bytes(direct_test(r,info[1]) for r in rows))
            stats=report(full,columns,truth)
            bulk=list(split(rows,truth,full))[1:]
            for online,normal in zip(bulk,stats["separation"][2:],strict=True):
                self.assertEqual((online[3],online[4]),(normal[2],normal[3]))
            self.assertEqual(sum(w[-1] for w in audit["basis_steps"][1:])+sum(flags),len(rows))

    def test_caught_and_abstaining(self):
        x=20_000_000
        _,info=complete([],x)
        n=38_439_523
        self.assertEqual(6043*6361,n)
        row=measurements.Observation(n,True)
        self.assertTrue(measurements.test_fermat(row,2))
        self.assertFalse(measurements.test_fermat(row,3))
        self.assertFalse(direct_test(row,info[1]))
        self.assertIsNone(measurements.test_fermat(measurements.Observation(5,True),5))
        self.assertTrue(direct_test(measurements.Observation(5,True),info[1]))
        self.assertFalse(direct_test(measurements.Observation(9,True),info[1]))

    def test_cli(self):
        with TemporaryDirectory() as d, redirect_stdout(io.StringIO()):
            d=Path(d)
            args=["--x","5000","--cache",str(d/"cache"),"--out",str(d/"report"),
                  "--registry",str(d/"facts.toml"),"--rows"]
            (d/"facts.toml").write_text(RULES)
            first=facts.run(facts.cli().parse_args(args))
            second=facts.run(facts.cli().parse_args(["add","another","fermat","103","--no","composite=1",*args]))
            self.assertEqual(first["proof"],second["proof"])
            self.assertEqual(len(second["effects"]),len(first["effects"])+1)
            self.assertIn("proven_type",(d/"report"/"candidates.csv").read_text().splitlines()[0])
            with self.assertRaises(ValueError):
                registry(RULES+'\n[repeatbase]\ntest="fermat"\nargs=[2]\nno={composite=1}\n')

    def test_bridge(self):
        self.assertEqual(emit([10**7,2*10**7,4*10**7],RULES),(ROOT/"FactExamples.lean").read_text())


if __name__=="__main__":
    main()
