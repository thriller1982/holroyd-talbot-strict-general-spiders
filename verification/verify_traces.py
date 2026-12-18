"""Small independent checks of the shifts, trace counts and conditional bounds."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb


def require(cond, context):
    if not cond:
        raise ArithmeticError(context)


def shift(family, v, u):
    result = set()
    for a in family:
        alt = (a - {v}) | {u}
        if v in a and u not in a and alt not in family:
            result.add(alt)
        else:
            result.add(a)
    require(len(result) == len(family), "shift changed the count")
    return result


@lru_cache(None)
def path_product(lengths, rank):
    if rank < 0 or any(n < -1 for n in lengths):
        return 0
    if not lengths:
        return int(rank == 0)
    n = max(0, lengths[0])
    return sum(comb(n+1-k, k)*path_product(lengths[1:], rank-k)
               for k in range(min(rank, (n+1)//2)+1))


def check(lengths, distinguished=None):
    r = 3
    n = sum(lengths)
    # Label the hub 0 and order each leg from the leaf inwards.
    legs = []
    pos = 1
    edges = []
    for length in lengths:
        a = list(range(pos, pos+length))
        legs.append(a)
        edges.extend(zip(a, a[1:]+[0]))
        pos += length
    family = {frozenset(c) for c in combinations(range(n+1), r)
              if not any(i in c and j in c for i, j in edges)}
    selected = [frozenset(a[::2]) for a in legs]
    B = sorted(frozenset.union(*selected))
    for a in legs:
        for i in range(1, len(a), 2):
            family = shift(family, a[i], a[i-1])
    before = family
    if distinguished is not None:
        family = shift(family, 0, legs[distinguished][-1])
    if lengths[:2] == (3, 3) and distinguished == 0:
        def counts(f, omit_hub):
            return tuple(sum(i in a and (not omit_hub or 0 not in a) for a in f)
                         for i in legs[1][::2])
        old, new = counts(before, True), counts(family, True)
        require((old, new) == ((84, 84), (85, 84)), (old, new))
        require(counts(before, False) == counts(family, False), "marginals")
        print("Second leg, hub absent:", old, "->", new,
              "| total marginals unchanged:", counts(family, False))
    weights = Counter(a.intersection(B) for a in family)
    if distinguished is None:
        joint = Counter(a.intersection(B+[0]) for a in family)
        for t in joint:
            if 0 in t:
                for i in B:
                    if i not in t:
                        require(joint[t] <= joint[(t-{0})|{i}], "even shift")

    @lru_cache(None)
    def actual(hit, miss):
        free = all_B - hit - miss
        if not free:
            return weights[hit]
        pivot = {min(free)}
        return actual(hit|pivot, miss) + actual(hit, miss|pivot)

    all_B = frozenset(B)
    M5 = max(2*n+7*r, 5*n-10*r, 5*len(B)+2*r)
    totals = rates = 0
    for status in product((0, 1, 2), repeat=len(B)):
        hit = frozenset(i for i, j in zip(B, status) if j == 1)
        if len(hit) > r:
            continue
        miss = frozenset(i for i, j in zip(B, status) if j == 2)
        s = r-len(hit)
        L = tuple(len(a)-2*len(hit & b)-len(miss & b)
                  for a, b in zip(legs, selected))
        K = []
        allowed = True
        for j, a in enumerate(legs):
            restricted = len(a) % 2 == 1 and j != distinguished
            if restricted and a[-1] in hit:
                allowed = False
            K.append(L[j] - int(not (restricted and a[-1] in miss)))
        predicted = path_product(L, s)
        if allowed:
            predicted += path_product(tuple(K), s-1)
        total = actual(hit, miss)
        require(total == predicted, (lengths, hit, miss, total, predicted))
        totals += 1
        if s and total:
            for i in all_B - hit - miss:
                num = actual(hit | {i}, miss)
                require(num*(M5-5*(len(hit)+len(miss))) <= 5*s*total,
                        (lengths, hit, miss, i))
                rates += 1
    print("Legs", lengths, "| distinguished index", distinguished,
          "| counts", totals, "| rates", rates)


if __name__ == "__main__":
    check((3, 3, 2, 2, 2, 2, 2), 0)
    check((2,)*7)
    check((1,)+(2,)*6, 0)
    check((19,), 0)
