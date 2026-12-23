"""psi_second.py: the second program for Psi_m (Theorem F(a), Section 8), written from the construction: the
allowable sequence is obtained by direct simulation from the start order of R_eps and checked for validity,
2m moves, exactly one 3-block in every move, the stated blocks, dihedral invariance and monotonicity of
the rounding along the circle.
Usage: python psi_second.py m1 m2 ..."""
import sys, math
from itertools import combinations

def build(m):
    """points: 'O' and ('u',t) t in Z_2m. Returns pts list, f dict pair->column in Z_2m."""
    M = 2 * m
    pts = ['O'] + [('u', t) for t in range(M)]
    f = {}
    side = {}
    for x, y in combinations(pts, 2):
        if x == 'O':
            c = (2 * y[1]) % M; s = False
        else:
            t, u = x[1], y[1]
            c = (t + u + m) % M
            s = ((u - t) % M in (1, M - 1))
            if s:
                lo = t if (u - t) % M == 1 else u   # side u_lo u_lo+1
                if lo % 2 == 0:
                    c = (c + 1) % M      # positive offset -> next odd column up
                else:
                    c = (c - 1) % M
        f[(x, y)] = c
        side[(x, y)] = s
    return pts, f, side

def coords(m, eps):
    M = 2 * m
    P = {'O': (0.0, 0.0)}
    for t in range(M):
        r = 1.0 if t % 2 == 0 else 1.0 - eps    # even t = v_k, odd t = w_k (t = 2k+m)
        P[('u', t)] = (r * math.cos(math.pi * t / m), r * math.sin(math.pi * t / m))
    return P

def unit_dir(P, x, y):
    dx = P[y][0] - P[x][0]; dy = P[y][1] - P[x][1]
    a = math.atan2(dy, dx) % math.pi
    return a / (math.pi / (2 * m_glob))  # in units, [0, 2m)

def check(m, eps):
    global m_glob
    m_glob = m
    M = 2 * m
    pts, f, side = build(m)
    P = coords(m, eps)
    pairs = list(f)
    # real directions in units
    d = {pr: unit_dir(P, *pr) for pr in pairs}
    # offset of each pair from nearest R0 column (non-sides) and check sizes
    h = (m - 1) // 2
    nonside_off = max(abs(((d[pr] - f[pr] + m) % M) - m) for pr in pairs if not side[pr])
    side_off = [((d[pr] - (f[pr]) + m) % M) - m for pr in pairs if side[pr]]
    # sides: distance from their R0 (even) column = 1 - |offset to odd column|
    delta = min(1 - abs(o) for o in side_off)
    beta = (nonside_off + delta) / 2
    # monotonicity of f along the circle read from beta
    order = sorted(pairs, key=lambda pr: (d[pr] - beta) % M)
    fr = [(f[pr] - 1) % M for pr in order]  # columns read from beta: 1..2m-1,0 -> 0..2m-1
    mono = all(fr[i] <= fr[i + 1] for i in range(len(fr) - 1))
    # initial order: projection on normal of direction beta
    ang = beta * math.pi / M
    nx, ny = -math.sin(ang), math.cos(ang)
    perm = sorted(pts, key=lambda p: P[p][0] * nx + P[p][1] * ny)
    init = list(perm)
    pos0 = {p: i for i, p in enumerate(init)}
    crossed = set()
    ok = True; rich = True; blocksizes = []
    blocks_by_col = {}
    for step in range(M):
        col = (step + 1) % M
        E = [pr for pr in pairs if f[pr] == col]
        # union-find classes
        par = {p: p for p in pts}
        def find(a):
            while par[a] != a:
                par[a] = par[par[a]]; a = par[a]
            return a
        for x, y in E:
            par[find(x)] = find(y)
        cls = {}
        for p in pts:
            cls.setdefault(find(p), []).append(p)
        cls = [c for c in cls.values() if len(c) > 1]
        # each class must be a clique in E
        Es = set(frozenset(e) for e in E)
        for c in cls:
            for x, y in combinations(c, 2):
                if frozenset((x, y)) not in Es:
                    ok = False
        pos = {p: i for i, p in enumerate(perm)}
        for c in cls:
            ps = sorted(pos[p] for p in c)
            if ps != list(range(ps[0], ps[0] + len(ps))):
                ok = False
            seg = perm[ps[0]:ps[-1] + 1]
            for x, y in combinations(seg, 2):
                if frozenset((x, y)) in crossed:
                    ok = False
                crossed.add(frozenset((x, y)))
            perm[ps[0]:ps[-1] + 1] = seg[::-1]
        sizes = sorted(len(c) for c in cls)
        blocksizes.append(sizes)
        if not sizes or sizes[-1] < 3:
            rich = False
        if sizes and sizes[-1] == len(pts):
            rich = False
        blocks_by_col[col] = [frozenset(c) for c in cls]
    ok = ok and perm == init[::-1] and len(crossed) == len(pairs)
    # stated blocks
    stated = True
    for k in range(m):
        col = (4 * k) % M
        blk = frozenset(['O', ('u', (2 * k) % M), ('u', (2 * k + m) % M)])
        if blk not in blocks_by_col[col]:
            stated = False
    for t in range(1, M, 2):
        col = (2 * t + m) % M
        blk = frozenset([('u', (t - 1) % M), ('u', t), ('u', (t + 1) % M)])
        if blk not in blocks_by_col[col]:
            stated = False
    other3 = [(c, sorted(len(b) for b in bl)) for c, bl in blocks_by_col.items() if sum(len(b) >= 3 for b in bl) != 1 or max(len(b) for b in bl) > 3]
    # dihedral invariance: rotation u_t -> u_{t+2} adds 4 to every column; reflection u_t -> u_{-t} negates
    def img(p, g):
        if p == 'O':
            return 'O'
        t = p[1]
        return ('u', (t + 2) % M) if g == 'rot' else ('u', (-t) % M)
    key = {frozenset(pr): v for pr, v in f.items()}
    inv = True
    for pr, v in f.items():
        a, b = img(pr[0], 'rot'), img(pr[1], 'rot')
        if key[frozenset((a, b))] != (v + 4) % M:
            inv = False
        a, b = img(pr[0], 'ref'), img(pr[1], 'ref')
        if key[frozenset((a, b))] != (-v) % M:
            inv = False
    return dict(m=m, n=len(pts), moves=M, valid=ok, rich=rich, monotone=mono, stated_blocks=stated,
                extra_rich=other3, dihedral=inv, max_nonside_off=round(nonside_off, 4),
                delta=round(delta, 4), block_sizes_col1=blocksizes[0])

if __name__ == '__main__':
    for m in map(int, sys.argv[1:]):
        eps = 0.01 / m ** 2
        print(check(m, eps), flush=True)
