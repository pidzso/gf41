"""design_rank.py: the gcd of the nonzero 6 x 6 minors of the coefficient matrix of design_excess.py, which shows
that its rank is 6 for every mu != 0 (Section 4.2).
Usage: python design_rank.py"""
exec(open('design_excess.py').read().split("print('generic rank'")[0])
import itertools, random
random.seed(1)
g = 0
rows = list(range(10)); cols = list(range(10))
cnt = 0
for R in itertools.combinations(rows, 6):
    for C in itertools.combinations(cols, 6):
        d = sp.factor(M.extract(list(R), list(C)).det())
        if d != 0:
            g = sp.gcd(g, d); cnt += 1
            if cnt % 50 == 0: print(cnt, g, flush=True)
            if g != 0 and sp.Poly(g, mu).degree() == 0: break
    if g != 0 and (sp.Poly(g, mu).degree() == 0 or all(f == mu for f, _ in sp.factor_list(g)[1])): break
print('gcd of nonzero 6x6 minors', sp.factor(g), 'after', cnt)
