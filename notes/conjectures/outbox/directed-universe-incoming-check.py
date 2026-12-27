"""Finite check of the incoming-arrow construction in the representability note.

D is the chain 0 < 1 < 2 < 3. Each base arrow has a single lifted
1-arrow with automorphism group Z/2. Both compositions of 2-cells add.
We enumerate every normalized compositor and all compatible markings.
This exercises paths of arrows, not just existence of the arrows.
"""
from itertools import combinations, product


def assignments(keys):
    return (dict(zip(keys, values)) for values in product((0, 1), repeat=len(keys)))


def check():
    chain = range(4)
    triples = list(combinations(chain, 3))
    laws = objects = comparisons = 0
    for compositor in assignments(triples):
        def mu(i, j, k):
            return compositor.get((i, j, k), 0)

        if any(mu(i, j, k) ^ mu(i, k, l) ^ mu(j, k, l) ^ mu(i, j, l)
               for i, j, k, l in combinations(chain, 4)):
            continue
        laws += 1
        markings = {}
        for d in chain:
            # theta[i,j] compares u_(j->d) b_(i->j) with u_(i->d).
            markings[d] = [
                t for t in assignments(list(combinations(range(d + 1), 2)))
                if all(t[j, k] ^ t[i, j] == mu(i, j, k) ^ t[i, k]
                       for i, j, k in combinations(range(d + 1), 3))
            ]
            assert {key: mu(*key, d) for key in combinations(range(d + 1), 2)} in markings[d]
            objects += len(markings[d])
        for d in chain:
            for e in range(d, len(chain)):
                for u, v in product(markings[d], markings[e]):
                    # Normalize gamma_id by the unique 2-cell of g doing so.
                    solutions = [
                        gamma for gamma in product((0, 1), repeat=d + 1)
                        if gamma[d] == 0 and all(
                            u[i, j] ^ gamma[i] == gamma[j] ^ v[i, j]
                            for i, j in combinations(range(d + 1), 2))
                    ]
                    formula = tuple(u[i, d] ^ v[i, d] for i in range(d)) + (0,)
                    assert solutions == [formula]
                    # Without normalization both solutions are isomorphic.
                    assert all(u[i, j] ^ (formula[i] ^ 1) == (formula[j] ^ 1) ^ v[i, j]
                               for i, j in combinations(range(d + 1), 2))
                    comparisons += 1
    print(f"{laws} compositors, {objects} marked objects, {comparisons} arrow tests")


if __name__ == "__main__":
    check()
