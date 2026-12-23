"""tight4_table_check.py: all designs on four indices (any number of signed lines), their classes modulo
relabelling and the exchange of a and b, each decided EMPTY or non-empty (Theorem C, Section 4.4: the
restriction to four indices).  Writes designs/tight4-second.json.
Usage: python tight4_table_check.py"""
import itertools, json, time, sys
sys.path.insert(0, '.')
import importlib
alg = importlib.import_module('tight_check_algebra')
m = 4
t0 = time.time()
cand = []
for k in range(3, m + 1):
    for idx in itertools.combinations(range(m), k):
        for signs in itertools.product((0, 1), repeat=k):
            cand.append(tuple(zip(idx, signs)))
n = len(cand)
comp = [[len(set(cand[a]) & set(cand[b])) <= 1 for b in range(n)] for a in range(n)]
designs = []
def rec(start, cur):
    designs.append([cand[c] for c in cur])
    for c in range(start, n):
        if all(comp[c][d] for d in cur):
            rec(c + 1, cur + [c])
rec(0, [])
classes = {}
for d in designs:
    classes.setdefault(alg.canon(d, m), 0)
    classes[alg.canon(d, m)] += 1
print(f"candidate lines {n}; labelled designs {len(designs)}; classes {len(classes)}", flush=True)
table = {}
ne = 0
for key in classes:
    e = alg.decide(list(key), m)
    table[repr(key)] = e
    ne += e
print(f"EMPTY classes {ne} of {len(classes)}; {time.time()-t0:.1f}s", flush=True)
json.dump(table, open('designs/tight4-second.json', 'w'))
