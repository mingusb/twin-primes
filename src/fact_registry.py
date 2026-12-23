"""TOML rule declarations, range expansion, and integer point schedules."""
import inspect
from itertools import product
import re
import tomllib
from typing import NamedTuple

import measurements
from fact_data import GROUPS, TYPES, rule_versions

ZERO = (0,)*len(TYPES)


class Fact(NamedTuple):
    name: str
    test: str
    args: tuple
    awards: tuple
    excludes: tuple


def vector(mapping):
    if not isinstance(mapping,dict):
        raise ValueError("point assignments must be a table")
    weights = {}
    for key,value in mapping.items():
        if type(value) is not int:
            raise ValueError(f"{key}: points must be integers")
        for target in GROUPS.get(key,(key,)):
            if target not in TYPES:
                raise ValueError(f"unknown type {target}")
            if target in weights:
                raise ValueError(f"overlapping point assignments for {target}")
            weights[target]=value
    return tuple(weights.get(t,0) for t in TYPES)


def excluded(labels):
    if not isinstance(labels,list) or any(type(k) is not str for k in labels):
        raise ValueError("exclusions must be a list of type names")
    if len(set(labels)) != len(labels):
        raise ValueError("duplicate type exclusion")
    return frozenset(i for i,flag in enumerate(vector({t:1 for t in labels})) if flag)


def dimension(arg):
    if type(arg) is int:
        return (arg,)
    if isinstance(arg,str) and arg.startswith("primepages:"):
        from prime_sources import imported_primes
        interval=dimension(arg[11:])
        if not isinstance(interval,range):
            raise ValueError("expected primepages:LO..HI")
        data=imported_primes()
        if interval.stop-1>data[-1]:
            raise ValueError("query exceeds the imported table")
        out=[p for p in data if p in interval]
        if not out:
            raise ValueError("empty prime parameter interval")
        return out
    if isinstance(arg,str) and arg.startswith("primes:"):
        from math import isqrt
        values = [p for p in dimension(arg[7:]) if p >= 2 and
                  all(p % d for d in range(2,isqrt(p)+1))]
        if not values:
            raise ValueError("no primes in range")
        return values
    if isinstance(arg,str) and re.fullmatch(r"-?\d+\.\.-?\d+", arg):
        lo,hi = map(int,arg.split(".."))
        if lo <= hi:
            return range(lo,hi+1)
    raise ValueError(f"expected an integer or an inclusive range, got {arg!r}")


def registry(raw):
    rows = tomllib.loads(raw)
    known = rule_versions()
    out,seen,names = [],{},set()
    for name,record in rows.items():
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_-]*",name) or not isinstance(record,dict):
            raise ValueError(f"invalid fact name {name!r}")
        unknown = record.keys() - {"test","args","yes","no","exclude_yes","exclude_no"}
        if unknown:
            raise ValueError(f"{name}: unsupported keys {sorted(unknown)}")
        test = record.get("test")
        if not isinstance(test,str) or test not in known:
            raise ValueError(f"{name}: unknown measurement {test!r}")
        params = record.get("args",[])
        if not isinstance(params,list):
            raise ValueError(f"{name}: args must be a list")
        choices = [dimension(a) for a in params]
        awards = (ZERO, vector(record.get("yes",{})), vector(record.get("no",{})))
        disallow = (frozenset(), excluded(record.get("exclude_yes",[])), excluded(record.get("exclude_no",[])))
        if awards[1:] == (ZERO,ZERO) and not any(disallow):
            raise ValueError(f"{name}: no points specified")
        for args in product(*choices):
            tag = name
            if any(type(a) is str for a in params):
                tag += "[" + ",".join(map(str,args)) + "]"
            where = (test,args)
            if where in seen:
                raise ValueError(f"{tag}: duplicate measurement of {seen[where]}")
            if tag in names:
                raise ValueError(f"{tag}: duplicate name")
            fn = getattr(measurements,"test_"+test)
            try:
                inspect.signature(fn).bind(None,*args)
            except TypeError as exc:
                raise ValueError(f"{tag}: {exc}") from exc
            seen[where]=tag
            names.add(tag)
            out.append(Fact(tag,test,args,awards,disallow))
    if not out:
        raise ValueError("the fact registry is empty")
    return out


def text_assignment(text):
    parsed = {}
    if text:
        for item in text.split(","):
            key,eq,val = item.partition("=")
            if not eq or key in parsed or not re.fullmatch(r"[a-z]+",key):
                raise ValueError(f"bad or repeated point assignment {item!r}")
            parsed[key]=int(val)
    vector(parsed)
    return "{ " + ", ".join(f"{t} = {v}" for t,v in parsed.items()) + " }"


def append_rule(raw,name,test,args,yes,no,exclude_yes=None,exclude_no=None):
    for label in (name,test):
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_-]*",label):
            raise ValueError(f"invalid name {label!r}")
    def render(param):
        if re.fullmatch(r"-?\d+",param):
            return str(int(param))
        dimension(param)
        return f'"{param}"'
    params = ", ".join(render(p) for p in args)
    block = [f"[{name}]",f'test = "{test}"',f"args = [{params}]"]
    if yes:
        block.append("yes = "+text_assignment(yes))
    if no:
        block.append("no = "+text_assignment(no))
    for key,labels in (("exclude_yes",exclude_yes),("exclude_no",exclude_no)):
        if labels:
            parts=labels.split(",")
            excluded(parts)
            block.append(key+" = ["+", ".join(f'"{t}"' for t in parts)+"]")
    return raw.rstrip()+"\n\n"+"\n".join(block)+"\n"
