"""types_small.py: the first enumeration for n <= 10 (Section 9.1, Theorem A): all allowable sequences on n
elements in which every move reverses disjoint increasing blocks, at least one of length >= 3, and no move
reverses all n elements (Lemma 2.3); their types (direction classes of blocks) up to isomorphism.
Prints the numbers of sequences, labelled configurations and types, and writes the types (pickle) for
realize_small.py.
Usage: python types_small.py N [dumpfile]"""
import sys, itertools, pickle, time
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher

n = int(sys.argv[1]); out = sys.argv[2] if len(sys.argv) > 2 else None
t0 = time.time()

def moves(p):
    res = []
    def rec(i, cur):
        if i >= n:
            if any(L >= 3 for s, L in cur) and not (len(cur) == 1 and cur[0][1] == n): res.append(tuple(cur))
            return
        rec(i + 1, cur)
        L = 2
        while i + L <= n and p[i + L - 1] > p[i + L - 2]:
            rec(i + L, cur + [(i, L)]); L += 1
    rec(0, [])
    return res

def apply(p, m):
    q = list(p)
    for s, L in m: q[s:s + L] = p[s:s + L][::-1]
    return tuple(q)

start = tuple(range(n)); target = tuple(range(n - 1, -1, -1))
succ = {}
stack = [start]; succ[start] = None
order = []
while stack:
    p = stack.pop()
    if succ.get(p) is not None: continue
    lst = []
    for m in moves(p):
        q = apply(p, m); lst.append((m, q))
        if q not in succ: succ[q] = None; stack.append(q)
    succ[p] = lst
print("states", len(succ), "%.1fs" % (time.time() - t0))
# states that reach target (DAG: inversion count increases)
inv = lambda p: sum(1 for i in range(n) for j in range(i + 1, n) if p[i] > p[j])
good = {target}
for p in sorted(succ, key=inv, reverse=True):
    if p != target and any(q in good for m, q in succ[p]): good.add(p)
print("states on some full path", len(good))
# count paths
cnt = {target: 1}
for p in sorted(good, key=inv, reverse=True):
    if p != target: cnt[p] = sum(cnt[q] for m, q in succ[p] if q in good)
print("full sequences", cnt[start])

# enumerate configurations (set of direction classes, each a frozenset of blocks as frozensets of labels)
configs = set()
def dfs(p, acc):
    if p == target: configs.add(frozenset(acc)); return
    for m, q in succ[p]:
        if q in good:
            cls = frozenset(frozenset(p[s:s + L]) for s, L in m)
            dfs(q, acc + [cls])
if cnt[start] <= 3_000_000:
    dfs(start, [])
else:
    print("too many sequences to enumerate"); sys.exit()
print("distinct labelled configurations", len(configs), "%.1fs" % (time.time() - t0))

def graph(cfg):
    G = nx.Graph()
    for i in range(n): G.add_node(("p", i), t=0)
    for k, cls in enumerate(sorted(cfg, key=lambda c: sorted(sorted(b) for b in c))):
        G.add_node(("d", k), t=1)
        for j, b in enumerate(cls):
            G.add_node(("l", k, j), t=2 + 0 * len(b)); G.add_edge(("d", k), ("l", k, j))
            for i in b: G.add_edge(("l", k, j), ("p", i))
    return G
reps = {}
for cfg in configs:
    G = graph(cfg); h = nx.weisfeiler_lehman_graph_hash(G, node_attr="t")
    lst = reps.setdefault(h, [])
    if not any(GraphMatcher(G, H, node_match=lambda a, b: a["t"] == b["t"]).is_isomorphic() for c, H in lst):
        lst.append((cfg, G))
types = [c for v in reps.values() for c, G in v]
print("types up to isomorphism", len(types), "%.1fs" % (time.time() - t0))
from collections import Counter
def sig(cfg):
    nd = len(cfg); rich = sum(1 for cls in cfg for b in cls if len(b) >= 3)
    sizes = Counter(len(b) for cls in cfg for b in cls if len(b) >= 3)
    return (nd, rich, tuple(sorted(sizes.items())))
print("signatures (directions, rich lines, rich line sizes):", Counter(sig(c) for c in types))
if out:
    with open(out, "wb") as f: pickle.dump([[sorted(tuple(sorted(b)) for b in cls) for cls in c] for c in types], f)
    print("saved", out)
