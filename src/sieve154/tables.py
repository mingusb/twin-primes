"""Read Song and Yue's printed tables from the original, hash-pinned PDF.

Requires Poppler's pdftotext. The publication is an input, not redistributed.
The bare integer pivot checks are independent of any floating-point code.
"""
from fractions import Fraction as Q
from pathlib import Path
from decimal import Decimal
from hashlib import sha256
import math
import re
import subprocess
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))

SOURCE = "https://hexagonmath.org/pdf/2612.03065"
SHA = "3b63319e1be55cb39dedd54f00bed8d746ea7407eb48270a195aec107638fcd8"
DEN = 10**14

def read(path):
    data = Path(path).read_bytes()
    if sha256(data).hexdigest() != SHA:
        raise ValueError("Expected the December 14 PDF stamped 2612.03065v2")
    return subprocess.run(["pdftotext","-layout","-","-"],input=data,
                          check=True,stdout=subprocess.PIPE).stdout.decode("utf8")

def matrix(text, tag, n, sign):
    arr = [[None]*n for _ in range(n)]
    if sign == -1:
        for i in range(n):
            arr[i][i] = 0
    for m in re.finditer('^ *'+tag+r' +(\d+) +(\d+) +([- 0-9]+) *$',text,re.M):
        i,j,ns = m.groups()
        i,j = int(i)-1,int(j)-1
        for k,x in enumerate(ns.split(),j):
            assert i<=k<n and arr[i][k] is None
            arr[i][k],arr[k][i] = int(x),sign*int(x)
    assert all(x is not None for r in arr for x in r)
    return arr

def matrices(text):
    m = matrix(text,'M',98,1)
    s = matrix(text,'S',48,-1)
    p = [r[:] for r in m]
    for i in range(48):
        for j in range(48):
            p[i][48+j] -= s[i][j]
            p[48+j][i] -= s[i][j]
    for i,j,sign in [(0,96,-1),(48,97,1)]:
        p[i][i] += sign*DEN
        p[j][j] += sign*DEN
        p[i][j] -= sign*DEN
        p[j][i] -= sign*DEN
    return m,p

def pivots(arr):
    """Fraction-free symmetric elimination. Check exact divisibility."""
    n = len(arr)
    a = [r[:] for r in arr]
    d = 1
    for k in range(n):
        p = a[k][k]
        assert p>0
        for i in range(k+1,n):
            for j in range(i,n):
                t,rem = divmod(a[i][j]*p-a[k][i]*a[k][j],d)
                assert not rem
                a[i][j] = t
        d = p
    return n

def controls(text):
    """Extract all 13 rows of both full profiles and all 48 list probes."""
    c = [[None]*4 for _ in range(13)]
    v = [[None]*106 for _ in range(13)]
    u = [[None]*95 for _ in range(13)]
    p = text[text.index('Table A.3: Coordinate polynomials'):text.index('Table A.7: Upper triangle')]
    for row in p.splitlines():
        r = row.split()
        if len(r)<3 or r[0] not in ('C','V','U') or not r[1].isdigit():
            continue
        i = int(r[1])-1
        a = {'V':v,'U':u,'C':c}[r[0]]
        start,cs = (0,r[2:]) if a is c else (int(r[2]),r[3:])
        for j,x in enumerate(cs,start):
            assert a[i][j] is None
            a[i][j] = int(x)
    assert all(x is not None for a in (c,v,u) for r in a for x in r)
    b = [(int(x),int(y)) for _,x,y in re.findall(r'\bB +([0-6]) +(\d+) +(\d+)',p)]
    gm = [int(x) for _,x in re.findall(r'\bGm +([0-5]) +(\d+)',p)]
    ls = {}
    for k,e,m,a in re.findall(r'\bL +(\d+) +(\d+) +(\d+)([ 0-9]*)',p):
        a = tuple(map(int,a.split()))
        assert len(a)==int(m) and max(a,default=0)<=6
        ls[int(k)] = a,int(e)
    assert len(b)==7 and len(gm)==6 and len(ls)==48
    return c,v,u,b,gm,[ls[i] for i in range(1,49)]

def last_place(s):
    return Q(10)**Decimal(s).as_tuple().exponent

def errors(text):
    """Round each A.20 entry up by one printed unit. Use the coarser
    endpoints in the proof of Lemma 3.1079 for the final accounting."""
    limits = [['953429.466','17.740','.859','.2725'],['1530.669','12.865','.123','.2071']]
    out = []
    for g in [1,2]:
        rows = {}
        for p,t,s in re.findall('^ *X'+str(g)+r' +(\d+) +([ab]) +([-+e0-9. ]+) *$',text,re.M):
            assert (int(p),t) not in rows
            rows[int(p),t] = [Q(x)+last_place(x) for x in s.split()]
        assert len(rows)==252
        sums = [sum(v) for tag in ('a','b') for v in zip(*(rows[p,tag] for p in range(126)),strict=True)]
        assert len(sums)==5
        assert sums[4]*Q('8e-13') <= Q(limits[g-1][3])*Q('1e-6')
        assert all(a*10**6<Q(b) for a,b in zip(sums[:4],limits[g-1],strict=True))
        out.append(sums[:4])
    return out

def audit(text):
    import gap_margin as gm
    m,p = matrices(text)
    assert pivots(m)==pivots(p)==98
    assert all(m[i][j]==0 for i in range(96) if i not in (0,48) for j in (96,97))
    def cost(i,j):
        return Q(m[96+i][96+j]+m[i*48][96+j]+m[j*48][96+i],DEN)
    b = cost(0,1)
    assert (cost(0,0)+b,-b,cost(1,1)+b)==tuple(map(Q,
        ('47.41397767397687','63.92829712585109','48.67273075863209')))
    controls(text)
    pn = text[text.index('Table A.17: Nonzero'):text.index('Table A.19: Sums')]
    prices = {int(i):Q(int(j),10**20) for i,j in re.findall(r'\bA +(\d{4}) +(\d+)\b',pn)}
    assert prices.keys()==set(range(2588,3478))-{3190}
    assert max(a*(gm.X-(i-1)*gm.d) for i,a in prices.items() if i<3190)*34 <= gm.A
    assert max((a-1)*(gm.Y-(i-1)*gm.d) for i,a in prices.items() if i>3190)*34 <= gm.G
    endpoint = {int(i):(int(a),int(b)) for i,a,b in re.findall(
        r'\bE +([1-6]) +(\d{24,}) +(\d{24,})',text)}
    assert len(endpoint)==6 and Q(endpoint[2][0]-endpoint[4][1],10**25)==gm.mixed
    assert [int(n) for _,n in re.findall(r'\d{4}--\d{4} +(in(?:ner)|out(?:er)) +(\d{40,})',
        text)]==gm.charges
    r4 = re.findall(r'\bR +[1-5] +([\d.]+e-\d+) +([\d.]+e-\d+) +([\d.]+e-\d+) +([\d.]+e-\d+)',text)
    assert [list(map(Q,r)) for r in r4]==[list(map(Q,s.split())) for s in gm.raw.splitlines()]
    errors(text)
    print("Two 98-row pivot tests, profiles, correction, 889 prices, masses, charges, 252 error rows passed.")

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    audit(read(sys.argv[1]))
