"""pseudo_check_first.py: checker for pseudo-examples given as crossing times, lines "n N p,q:t p,q:t ...":
rebuilds the allowable sequence from the identity; at column c the pairs with time c must split into classes
that are complete, consecutive in the current order and increasing; each class is reversed; every column
must have a class of size >= 3, none of size n, and the final order must be the reverse.  Loaded by
psi_first.py; prints OK or FAIL per line when run on a file.
Usage: python pseudo_check_first.py file"""
import sys, itertools

def check(n, N, T):
    perm = list(range(n))
    for c in range(N):
        pairs = [k for k, v in T.items() if v == c]
        par = list(range(n))
        def f(x):
            while par[x] != x: par[x] = par[par[x]]; x = par[x]
            return x
        for p, q in pairs: par[f(p)] = f(q)
        cls = {}
        for p, q in pairs:
            for x in (p, q): cls.setdefault(f(x), set()).add(x)
        rich = False
        pos = {x: i for i, x in enumerate(perm)}
        for S in cls.values():
            S = sorted(S)
            for a, b in itertools.combinations(S, 2):
                if T[a, b] != c: return f"column {c}: class {S} not complete"
            ps = sorted(pos[x] for x in S)
            if ps[-1] - ps[0] != len(S) - 1: return f"column {c}: class {S} not consecutive"
            seg = perm[ps[0]:ps[-1] + 1]
            if seg != sorted(seg): return f"column {c}: class {S} not increasing (pair reversed twice)"
            if len(S) == n: return f"column {c}: full reversal"
            if len(S) >= 3: rich = True
            perm[ps[0]:ps[-1] + 1] = seg[::-1]
        if not rich: return f"column {c}: no block of length >= 3"
    if perm != list(range(n))[::-1]: return "end is not the reversal"
    return "OK"

if __name__ == "__main__":
    for line in open(sys.argv[1]):
        w = line.split()
        if not w: continue
        n, N = int(w[0]), int(w[1]); T = {}
        for x in w[2:]:
            a, b = x.split(":"); p, q = map(int, a.split(",")); T[p, q] = int(b)
        assert len(T) == n * (n - 1) // 2
        print(n, N, check(n, N, T))
