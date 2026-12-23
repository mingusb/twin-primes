"""Import numeric sources as parameters or challenges. Never import executable code.

The target window and the measurement code never get the challenge table.
A local sieve independently checks the parameter file. It also lets the exact
test run without network access and beyond the finite online list.
"""
import argparse
from bisect import bisect_right
from collections import Counter
from dataclasses import dataclass
import csv
from functools import cache
from hashlib import sha256
import io
from math import isqrt
from pathlib import Path
from urllib.request import Request, urlopen

from fact_data import DEFAULT_CACHE, ROOT, atomic_file
from cutoff_scan import primes_up_to


@dataclass(frozen=True)
class Source:
    slug: str
    url: str
    digest: str
    limit: int
    role: str


PRIMES = Source("prime10k", "https://t5k.org/lists/small/10000.txt",
    "8846d43675c892a84927271235704dfc850003686180891602ff69a668c324eb",
    100_000, "prime-base parameters only")
CHALLENGE = Source("psps", "https://oeis.org/A001567/b001567.txt",
    "c190db43de620d035cdc7c771772ba295b7222f615434bde43829f39d09c667c",
    3_000_000, "independent composite challenges only")


def source_bytes(source, refresh=False, directory=DEFAULT_CACHE/"web"):
    path = directory/source.slug
    if refresh or not path.exists():
        request = Request(source.url,headers={"User-Agent":"TwinPrimeCheck/0.1 academic data verification"})
        with urlopen(request,timeout=25) as f:
            if not f.geturl().startswith("https://"):
                raise ValueError("unexpected insecure data redirect")
            data = f.read(source.limit+1)
    else:
        with path.open("rb") as f:
            data = f.read(source.limit+1)
    if len(data)>source.limit or sha256(data).hexdigest()!=source.digest:
        raise ValueError(f"{source.slug} changed or incomplete. Review before repinning the input.")
    if refresh or not path.exists():
        atomic_file(path,data)
    return data


@cache
def sieve(end):
    if end<2:
        return ()
    return tuple(p for p,v in enumerate(primes_up_to(end)) if v)


def parse_primes(raw):
    lines = raw.decode("ascii").strip().splitlines()
    numbers = tuple(int(v) for row in lines if row and row.split()
                    and all(s.isdecimal() for s in row.split()) for v in row.split())
    if len(numbers)!=10000 or numbers!=sieve(104729):
        raise ValueError("prime table does not agree with an independent sieve")
    return numbers


@cache
def imported_primes():
    return parse_primes(source_bytes(PRIMES))


def bases_through(end):
    """Source is explicit. Never infer primality from absence in a prefix."""
    if end<0:
        raise ValueError("negative base cutoff")
    if (DEFAULT_CACHE/"web"/PRIMES.slug).is_file():
        source = imported_primes()
        if end <= source[-1]:
            return source[:bisect_right(source,end)],"primepages"
        return source+tuple(p for p in sieve(end) if p>source[-1]),"primepages+sieve"
    return sieve(end),"offline_sieve"


def parse_challenges(raw):
    out=[]
    for row in raw.decode("ascii").splitlines():
        if not row.strip() or row.startswith("#"):
            continue
        i,n=map(int,row.split())
        if i!=len(out)+1 or n<3 or (out and n<=out[-1]) or pow(2,n-1,n)!=1:
            raise ValueError(f"invalid challenge at {i}")
        out.append(n)
    if len(out)!=101629:
        raise ValueError("unexpected number of challenges")
    return out


def csv_file(path,records):
    buffer=io.StringIO(newline="")
    csv.writer(buffer,lineterminator="\n").writerows(records)
    atomic_file(path,buffer.getvalue().encode())


def audit(refresh=False,out=ROOT/"corpus_results"):
    bases=parse_primes(source_bytes(PRIMES,refresh))
    examples=parse_challenges(source_bytes(CHALLENGE,refresh))
    caught=Counter()
    remainder=[]
    for n in examples:
        # Every n is checked independently as a base-2 passer. A nonzero
        # failing residue for a different base proves it is composite.
        if isqrt(n)**2==n:
            caught["square"]+=1
            continue
        for a in bases:
            if a%n and pow(a,n-1,n)!=1:
                caught[a]+=1
                break
        else:
            remainder.append(n)
    csv_file(out/"sources.csv",[
        ("source","role","count","min","max","sha256"),
        (PRIMES.url,PRIMES.role,len(bases),bases[0],bases[-1],PRIMES.digest),
        (CHALLENGE.url,CHALLENGE.role,len(examples),examples[0],examples[-1],CHALLENGE.digest)])
    rows=[("rule","newly_caught","remaining")]
    left=len(examples)
    for a in ["square",*bases]:
        if a not in (2,"square") and not caught[a]:
            continue
        left-=caught[a]
        rows.append((a,caught[a],left))
    if left!=len(remainder):
        raise ArithmeticError("inconsistent challenge count")
    csv_file(out/"witnesses.csv",rows)
    print(f"{len(bases):,} prime parameters checked against a sieve")
    print(f"{len(examples):,} independent base-2 passers, {left:,} without a composite witness")
    print(f"After checking squares, base 3 newly rejected {caught[3]:,}.")
    print(f"Largest first witnessing base was {max(k for k in caught if type(k) is int)}.")
    return left


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refresh",action="store_true",help="fetch again and enforce all pinned digests")
    parser.add_argument("--out",type=Path,default=ROOT/"corpus_results")
    opt=parser.parse_args()
    audit(opt.refresh,opt.out)
