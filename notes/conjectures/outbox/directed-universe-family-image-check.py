"""Finite support check for relative diagram images, including duplicate inputs."""
from itertools import product


def subsets(n):
    return [frozenset(i for i in range(n) if m >> i & 1)
            for m in range(1 << n)]


def check():
    sets = subsets(3)
    universe = sets[-1]
    # Multiple presentations of each value, including the empty family.
    families = [xs for n in range(4) for xs in product(universe, repeat=n)]
    restrictions = comparisons = extra = 0
    for rows in product(sets, repeat=3):
        def image(labels, allowed=universe):
            return frozenset(y for x in labels if x in allowed for y in rows[x])

        outputs = {z: image(z) for z in families}
        for a in families:
            for b in families:
                left = image(a, b)
                assert left <= outputs[b]
                if set(b) <= set(a):
                    assert outputs[b] == left
                restrictions += 1
        for seed in sets:
            # One additional ordinary binary production (0,1) -> 2.
            def close(graph):
                current = seed
                while True:
                    step = current.union(*(graph[x] for x in current))
                    if {0, 1} <= current:
                        step = step | {2}
                    if step == current:
                        return current
                    current = step

            candidates = [z for z in sets if seed <= z and image(z) <= z
                          and (not {0, 1} <= z or 2 in z)]
            least = close(rows)
            assert least == universe.intersection(*candidates)
            comparisons += len(candidates)
            larger = (rows[0] | {2}, *rows[1:])
            assert least <= close(larger)
            extra += least < close(larger)
    assert extra
    print(restrictions, "ordered pairs of presentations across graphs")
    print(comparisons, "comparisons with eligible supports")
    print(extra, "strict increases after enlarging one row")


if __name__ == "__main__":
    check()
