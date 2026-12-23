"""Count cross-type collisions from signatures. No pairwise loop over candidates."""
from collections import Counter, defaultdict
from fact_data import TYPES, digest

T = range(len(TYPES))
OUTCOME = ("skip","yes","no")


def scores(facts, marks):
    total = [0]*len(TYPES)
    for fact, mark in zip(facts,marks,strict=True):
        for i,points in enumerate(fact.awards[mark]):
            total[i] += points
    return tuple(total)


def barred(facts,marks):
    return frozenset().union(*(f.excludes[z] for f,z in zip(facts,marks,strict=True)))


def winner(values,excluded=()):
    allowed=[i for i in T if i not in excluded]
    if not allowed:
        return "conflict"
    best=max(values[i] for i in allowed)
    leaders=[i for i in allowed if values[i]==best]
    return TYPES[leaders[0]] if len(leaders)==1 else "tie"


def collisions(counts):
    n = sum(counts)
    return (n*n - sum(v*v for v in counts))//2, counts[0]*(n-counts[0])


def totals(rows):
    cross = prime = 0
    for v in rows:
        a,b=collisions(v)
        cross += a
        prime += b
    return cross,prime


def split_profiles(columns, truth):
    hist = defaultdict(lambda: [0]*len(TYPES))
    for signature, frequency in Counter(zip(*columns,truth,strict=True)).items():
        hist[signature[:-1]][signature[-1]] += frequency
    return hist


def distribution(groups,base):
    # Positive mass in a bucket is counted once. Balanced overlap is the
    # exact integer numerator in the Lean overlap theorem with weights N,P.
    p=base[0]
    n=sum(base)-p
    raw=weighted=five=0
    for counts in groups:
        a=counts[0]
        b=sum(counts)-a
        raw+=min(a,b)
        weighted+=min(n*a,p*b)
        five+=a+b-max(counts)
    return raw,weighted,five


def separation_table(facts,stats,base):
    mass=base[0]*(sum(base)-base[0])
    table=[("prefix","added","best_binary_errors","weighted_overlap","mass_product",
            "tv_numerator","tv_distance","weighted_overlap_removed","best_five_way_errors")]
    prev=stats[0]
    for j,(name,s) in enumerate(zip(["none",*(f.name for f in facts)],stats,strict=True)):
        if any(v>a for v,a in zip(s,prev,strict=True)):
            raise ArithmeticError("adding a reading increased profile overlap")
        raw,weighted,five=s
        distance="" if not mass else f"{(mass-weighted)/mass:.12f}"
        table.append((j,name,raw,weighted,mass,mass-weighted if mass else "",distance,prev[1]-weighted,five))
        prev=s
    return table


def report(facts,columns,truth):
    if len(facts)!=len(columns):
        raise ValueError("column count mismatch")
    hist = split_profiles(columns,truth)
    base = [truth.count(i) for i in T]
    start, start_p = collisions(base)
    # Strip the last observation repeatedly to recover the marginal effect of
    # each prefix, operating on distinct signatures rather than individual rows.
    prefixes = [None]*(len(facts)+1)
    distributions = [None]*(len(facts)+1)
    distributions[0] = distribution([base],base)
    groups = hist
    for j in range(len(facts),0,-1):
        prefixes[j] = totals(groups.values())
        distributions[j] = distribution(groups.values(),base)
        reduced = defaultdict(lambda: [0]*len(TYPES))
        for signature,counts in groups.items():
            target = reduced[signature[:-1]]
            for i in T:
                target[i] += counts[i]
        groups = reduced
    prefixes[0] = start,start_p
    votes = [Counter() for _ in T]
    raw_votes = [Counter() for _ in T]
    excluded_true = [0]*len(TYPES)
    sums = [[0]*len(TYPES) for _ in T]
    score_groups = defaultdict(lambda: [0]*len(TYPES))
    for signature,counts in hist.items():
        values = scores(facts,signature)
        denied = barred(facts,signature)
        pick = winner(values,denied)
        unrestricted = winner(values)
        for i,c in enumerate(counts):
            score_groups[values][i] += c
            votes[i][pick] += c
            raw_votes[i][unrestricted] += c
            if i in denied:
                excluded_true[i] += c
            for k in T:
                sums[i][k] += c*values[k]
    pushed = []
    breakdown = []
    seen = {}
    for j,fact in enumerate(facts):
        sub = [[0]*len(TYPES) for _ in OUTCOME]
        for sig,counts in hist.items():
            v = sub[sig[j]]
            for i in T:
                v[i] += counts[i]
        for i in T:
            points = [sum(sub[z][i]*fact.awards[z][k] for z in range(3)) for k in T]
            veto_errors=sum(sub[z][i] for z in range(3) if i in fact.excludes[z])
            breakdown.append((fact.name,TYPES[i],sub[1][i],sub[2][i],sub[0][i],veto_errors,*points))
        before,before_p = prefixes[j]
        after,after_p = prefixes[j+1]
        alone,alone_p=totals(sub)
        key = digest(columns[j])
        pushed.append((fact.name,sum(sub[1]),sum(sub[2]),sum(sub[0]),
                       start-alone,before-after,after,start_p-alone_p,
                       before_p-after_p,after_p,seen.get(key,"")))
        seen.setdefault(key,fact.name)
    summary = []
    for i,name in enumerate(TYPES):
        summary.append((name,base[i],votes[i][name],votes[i]["tie"],
                        base[i]-votes[i][name]-votes[i]["tie"]-votes[i]["conflict"],
                        votes[i]["conflict"],excluded_true[i],raw_votes[i][name],
                        raw_votes[i]["tie"],*sums[i]))
    matrix = [(t,*(votes[i][k] for k in (*TYPES,"tie","conflict"))) for i,t in enumerate(TYPES)]
    return {
        "separation":separation_table(facts,distributions,base),
        "summary": [("actual","count","correct","tie","wrong","conflicts","true_type_excluded","raw_correct","raw_ties",*("points_"+t for t in TYPES)),*summary],
        "confusion": [("actual",*("voted_"+t for t in TYPES),"tie","conflict"),*matrix],
        "effects": [("fact","yes","no","skip","distinct_alone","newly_distinct","unresolved",
                     "prime_distinct_alone","newly_distinct_prime","unresolved_prime","same_outcomes_as"),*pushed],
        "breakdown": [("fact","actual","yes","no","skip","true_type_excluded",*("points_"+t for t in TYPES)),*breakdown],
        "overlap": [("method","mixed_pairs","prime_other_pairs"),
                    ("no_facts",start,start_p),("observations",*prefixes[-1]),
                    ("point_totals",*totals(score_groups.values()))]
    }


def individual(rows,truth,columns,facts,exact=None,types=None):
    yield ("n","p","actual","strict","baseline_points","raw_vote","prediction","excluded","proven_prime","proven_type",
           *("points_"+t for t in TYPES),*(f.name for f in facts))
    for i,(row,cat,marks) in enumerate(zip(rows,truth,zip(*columns,strict=True),strict=True)):
        values=scores(facts,marks)
        denied=barred(facts,marks)
        yield (row.n,row.n-2,TYPES[cat],int(row.strict),19 if row.strict else -1,
               winner(values),winner(values,denied)," ".join(TYPES[i] for i in sorted(denied)),exact[i] if exact is not None else "",
               TYPES[types[i]] if types is not None else "",*values,*(OUTCOME[z] for z in marks))
