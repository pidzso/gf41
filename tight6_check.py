"""tight6_check.py: the second decision of the 3462 classes of minimal tight designs with k = 6 (Theorem C,
Section 4.4), on the class list designs/tight6-first.txt (written by tight6_first).
mode 'filter4': every class is looked up through its 15 restrictions to four indices in
   designs/tight4-second.json; writes the survivors to designs/tight6-second-surv4.txt.
mode 'filter5 T': the survivors' restrictions to five indices are decided (cap T seconds each); writes
   designs/tight6-second-surv5.txt and the decided restrictions to designs/tight6-second-restrictions5.json.
mode 'full idx T': full Groebner basis for class idx (0-based line of designs/tight6-first.txt).
Usage: python tight6_check.py filter4 | filter5 T | full idx T"""
import sys, json, itertools, time, random, multiprocessing as mpc
sys.path.insert(0, '.')
import importlib
alg = importlib.import_module('tight_check_algebra')
m = 6
A = alg.read_masks('designs/tight6-first.txt', m)


def table4():
    return {k: v for k, v in json.load(open('designs/tight4-second.json')).items()}


def kill4(d, T4):
    for I in itertools.combinations(range(m), 4):
        r = alg.restrict(d, I)
        if T4[repr(alg.canon(r, 4))]:
            return I
    return None


def _worker(design, k, conn):
    conn.send(alg.decide(design, k)); conn.close()


def decide_capped(design, k, T):
    a, b = mpc.Pipe(False)
    p = mpc.Process(target=_worker, args=(design, k, b)); p.start()
    p.join(T)
    if p.is_alive():
        p.kill(); p.join(); return None
    return a.recv()


if __name__ == '__main__':
    mode = sys.argv[1]
    t0 = time.time()
    if mode == 'filter4':
        T4 = table4()
        surv = [ci for ci, d in enumerate(A) if kill4(d, T4) is None]
        print(f"classes {len(A)}; killed by a 4-index restriction {len(A)-len(surv)}; survivors {len(surv)}; {time.time()-t0:.1f}s")
        open('designs/tight6-second-surv4.txt', 'w').write(' '.join(map(str, surv)) + '\n')
    elif mode == 'filter5':
        T = float(sys.argv[2])
        surv = list(map(int, open('designs/tight6-second-surv4.txt').read().split()))
        try: cache = json.load(open('designs/tight6-second-restrictions5.json'))
        except FileNotFoundError: cache = {}
        left = []; nt = 0
        for ci in surv:
            killed = False
            for I in itertools.combinations(range(m), 5):
                key = repr(alg.canon(alg.restrict(A[ci], I), 5))
                if key not in cache:
                    ts = time.time()
                    r = decide_capped([list(L) for L in eval(key)], 5, T)
                    cache[key] = r
                    json.dump(cache, open('designs/tight6-second-restrictions5.json', 'w'))
                    print(f"  5-restriction {len(cache)}: {'EMPTY' if r else ('timeout' if r is None else 'non-empty')} {time.time()-ts:.1f}s", flush=True)
                if cache[key]:
                    killed = True; break
            if not killed: left.append(ci)
            print(f"class {ci}: {'killed by 5-restriction' if killed else 'survives'} ({time.time()-t0:.0f}s)", flush=True)
        nt = sum(1 for v in cache.values() if v is None)
        print(f"survivors of 4-filter {len(surv)}; killed by 5-restriction {len(surv)-len(left)}; left {left}; timeouts {nt}; {time.time()-t0:.1f}s")
        open('designs/tight6-second-surv5.txt', 'w').write(' '.join(map(str, left)) + '\n')
    elif mode == 'full':
        ci = int(sys.argv[2]); T = float(sys.argv[3])
        r = decide_capped(A[ci], 6, T)
        print(f"class {ci} [{alg.desc(A[ci])}]: {'EMPTY' if r else ('timeout' if r is None else 'NON-EMPTY')} {time.time()-t0:.1f}s", flush=True)
