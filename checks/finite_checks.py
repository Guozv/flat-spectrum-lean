"""Small exact-size enumerations for the normalizations in the manuscript.

This elementary floating-point check is separate from the Lean verification.
Use python3 -B checks/finite_checks.py from the project root.
"""
from cmath import exp, pi
from itertools import combinations
from math import comb, isclose, sqrt


def require(ok, label):
    if not ok:
        raise ValueError(label)


def equal(a, b):
    return isclose(a, b, rel_tol=2e-10, abs_tol=2e-10)


def check_sets(p):
    roots = [exp(2j * pi * j / p) for j in range(p)]
    pairs = range(1, (p+1)//2)
    rows = []
    for k in range(2, p, 2):
        best = float("inf")
        count = 0
        bound = sqrt(k*(p-k)/(p-1))
        for chosen in combinations(pairs, k//2):
            count += 1
            s = list(chosen) + [p-i for i in chosen]
            require(len(set(s)) == k and 0 not in s, "size or origin")
            coeff = [sum(roots[(a*x) % p] for x in s) for a in range(p)]
            require(max(abs(c.imag) for c in coeff) < 2e-10, "nonreal coefficient")
            require(equal(sum(abs(c)**2 for c in coeff[1:]), k*(p-k)), "Parseval")
            peak = max(map(abs, coeff[1:]))
            require(peak >= bound-2e-10, "RMS lower bound")
            require(equal(peak, bound) == (k == p-1), "parity obstruction")
            best = min(best, peak)
            for a in (1, 2):
                verify = sum(roots[(a*x) % p] * roots[x].conjugate() for x in s)/k
                require(abs(verify-coeff[a-1]/k) < 2e-10, "Gram normalization")
            for j in (1, p-1):
                for odd in (False, True):
                    xs = s + ([0] if odd else [])
                    v = sum(roots[x]**j for x in xs)
                    require(abs(v-coeff[j]-int(odd)) < 2e-10, "power conversion")
        require(count == comb((p-1)//2, k//2), "enumeration count")
        rows.append((p,k,count,best,bound))
    return rows


def main():
    rows = [r for p in (3,5,7,11,13,17,19,23) for r in check_sets(p)]
    require(equal(next(r[3] for r in rows if r[:2] == (5,2)), (1+sqrt(5))/2), "order 5")
    require(equal(next(r[3] for r in rows if r[:2] == (7,2)), 2*abs(roots_cos(7,3))), "order 7")
    print("p,k,sets,best_peak,trace_scale,ratio")
    for p,k,n,peak,scale in rows:
        print(f"{p},{k},{n},{peak:.10f},{scale:.10f},{peak/scale:.10f}")


def roots_cos(p, a):
    return exp(2j*pi*a/p).real


if __name__ == "__main__":
    main()
