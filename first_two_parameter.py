"""first_two_parameter.py: the first computation at n = 11 (Section 9.1, Theorem A): decides the 49 types
that realize_first prints as HARD (every frame needs two parameters) with the construction of
realize_small.py over Q(s0, s1) and Groebner bases and a computer-algebra solver (sympy solve).
Prints one verdict per type; the type with a one-dimensional realization space is the type of F(1/3).
Usage: python first_two_parameter.py TYPESFILE REALOUTPUT [REALOUTPUT ...]"""
import sys, os, re, importlib.util, time
H = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("realizesmall", os.path.join(H, "realize_small.py")); R = importlib.util.module_from_spec(spec); spec.loader.exec_module(R)


def to_a3(line):
    fs = line.split(); n = int(fs[0]); ids = list(map(int, fs[1].split(",")))
    c = {}; t = 0
    for a in range(n):
        for b in range(a + 1, n):
            c[(a, b)] = c[(b, a)] = ids[t]; t += 1
    nc = 1 + max(ids); classes = []
    for k in range(nc):
        seen = set(); blocks = []
        for i in range(n):
            if i in seen: continue
            b = [i] + [j for j in range(i + 1, n) if c[(i, j)] == k]
            seen.update(b)
            if len(b) >= 2: blocks.append(tuple(b))
        classes.append(blocks)
    return n, classes


def main():
    tf = sys.argv[1]
    want = set()
    for rf in sys.argv[2:]:
        for line in open(rf):
            m = re.match(r"type (\d+) HARD", line)
            if m: want.add(int(m.group(1)))
    print("HARD types:", len(want)); sys.stdout.flush()
    t0 = time.time()
    with open(tf) as f:
        for k, line in enumerate(f):
            if k not in want: continue
            n, classes = to_a3(line)
            try:
                res = R.realize(classes, n)
            except Exception as ex:
                res = ("error", repr(ex)[:200])
            print("type", k, "->", res[0], str(res[1])[:400], "%.1fs" % (time.time() - t0)); sys.stdout.flush()


if __name__ == "__main__":
    main()
