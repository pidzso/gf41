"""pseudo_check_second.py: the separate checker of the further pseudo-examples of Section 8: performs the moves
of a crossing-time function and verifies that every move reverses consecutive increasing blocks, one of
length >= 3 and none of length n, and that the sequence ends at the reverse order.  Its functions are run by
pseudo_examples_check.py."""
import sys, math
from itertools import combinations

def simulate(n, N, t):
    perm = list(range(n)); ok = True; rich = True
    for c in range(N):
        E = {frozenset(p) for p, v in t.items() if v == c}
        par = list(range(n))
        def find(a):
            while par[a] != a:
                a = par[a]
            return a
        for e in E:
            x, y = tuple(e); par[find(x)] = find(y)
        cls = {}
        for p in range(n):
            cls.setdefault(find(p), []).append(p)
        cls = [sorted(v) for v in cls.values() if len(v) > 1]
        if not cls:
            ok = False
        pos = {p: i for i, p in enumerate(perm)}
        for cl in cls:
            if any(frozenset(e) not in E for e in combinations(cl, 2)):
                ok = False
            ps = sorted(pos[p] for p in cl)
            if ps != list(range(ps[0], ps[-1] + 1)):
                ok = False
            seg = perm[ps[0]:ps[-1] + 1]
            if seg != sorted(seg):   # every pair still in original order
                ok = False
            perm[ps[0]:ps[-1] + 1] = seg[::-1]
        mx = max((len(c) for c in cls), default=0)
        if mx < 3 or mx == n:
            rich = False
    return ok and perm == list(range(n))[::-1], rich

def parse(line):
    a = line.split(); n, N = int(a[0]), int(a[1]); t = {}
    for tok in a[2:]:
        p, v = tok.split(':'); x, y = map(int, p.split(','))
        t[(x, y)] = int(v)
    assert len(t) == n * (n - 1) // 2
    return n, N, t

