"""Check the ordinal formulas in directed-universe-oriented.md §3, up to [4].

This tests indexing only. It does not model weak categories or prove coherence.
"""
from collections import defaultdict
from itertools import combinations_with_replacement


def suffix(alpha, i, j):
    """The map of ordinals underlying rho, written in Delta."""
    return (0,) + tuple(v - i + 1 for v in alpha[j:])


def compose(alpha, beta):
    return tuple(alpha[v] for v in beta)


def blocks(alpha, edges):
    """Use words as edge labels so that order and empty blocks are visible."""
    return tuple("".join(edges[a:b]) for a, b in zip(alpha, alpha[1:]))


def check(bound=4):
    outgoing = defaultdict(list)
    for n in range(bound + 1):
        vertices = tuple(range(n + 1))
        for m in range(bound + 1):
            for alpha in combinations_with_replacement(vertices, m + 1):
                for j, v in enumerate(alpha):
                    for i in range(v + 1):
                        r = suffix(alpha, i, j)
                        assert len(r) == m - j + 2
                        assert all(0 <= a <= b <= n - i + 1
                                   for a, b in zip(r, r[1:]))
                        assert (r[:2] == (0, 1)) == (i == v)
                        if i == j == 0:  # naturality of dropping the head
                            assert r[1:] == tuple(a + 1 for a in alpha)
                        if alpha == vertices:
                            if i == j:
                                assert r == tuple(range(n - i + 2))
                            if j == i + 1:
                                assert r == (0,) + tuple(range(2, n - i + 2))
                        outgoing[n, i].append((m, j, alpha, r))

    pairs = 0
    for (n, i), arrows in outgoing.items():
        edges = ("H",) + tuple(str(k) for k in range(i + 1, n + 1))
        for m, j, alpha, r in arrows:
            for _, k, beta, s in outgoing[m, j]:
                combined = suffix(compose(alpha, beta), i, k)
                assert compose(r, s) == combined
                assert blocks(s, blocks(r, edges)) == blocks(combined, edges)
                pairs += 1
    print(f"Through [{bound}] checked {sum(map(len, outgoing.values()))} "
          f"marked arrows and {pairs} composable pairs.")


if __name__ == "__main__":
    check()
