"""pseudo_examples_check.py: checks every line of pseudo/examples.txt (written by pseudo_examples.py) with the
functions of pseudo_check_second.py: the crossing times take all values 0..N-1, the sequence is valid and every
move is rich; as a control that must fail, the same with two crossing times swapped.
Usage: python pseudo_examples_check.py"""
import sys
src = open('pseudo_check_second.py').read()
defs = src
ns = {}
exec(defs, ns)
simulate, parse = ns['simulate'], ns['parse']
for ln in open('pseudo/examples.txt').read().split('\n'):
    if not ln.strip() or not ln[0].isdigit():
        continue
    n, N, t = parse(ln)
    vals = set(t.values())
    print(n, N, 'values in 0..N-1:', vals == set(range(N)), 'valid,rich =', simulate(n, N, t))
    t2 = dict(t); k = list(t2); t2[k[0]], t2[k[5]] = t2[k[5]], t2[k[0]]
    print('  control (two times swapped):', simulate(n, N, t2))
