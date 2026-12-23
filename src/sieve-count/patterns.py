"""All closed factor bands that can meet the unit simplex."""
from itertools import combinations_with_replacement
from math import comb

grid=100000
shape=(12313,16300,20000,24589,27500,grid)

def term(code):
    a,b,c,d=(code.count(i) for i in range(4))
    return (4+int(a==0),-a-b-c-d,-a-b,-a-b-c,comb(a+b,2),a*c,
            max(0,a-1),b if a else 0)

def loss(code):
    return max(0,-sum(term(code)))

def gen(bounds=shape):
    assert sorted(set(bounds))==list(bounds) and bounds[-1]==grid
    for k in range(2,grid//bounds[0]+1):
        for idx in combinations_with_replacement(range(5),k):
            if sum(bounds[i] for i in idx)<=grid<=sum(bounds[i+1] for i in idx):
                yield idx

def name(idx):
    return ''.join('ABCDE'[i] for i in idx)

if __name__=='__main__':
    for idx in gen():
        if loss(idx):
            print(name(idx),loss(idx))
