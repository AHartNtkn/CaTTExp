"""Check the three Gray prism identities used in the adjunction proof.

Run with Python 3.10 or newer and assertions enabled. In the free shape

    w --l--> x --g,h,i--> y --r--> z,   a: g => h, b: h => i,

compare the image of the universal prism under each composite globe map
with the paste of its individual prisms. Use all rows of Steiner tableaux.
This checks the shape calculations, not the higher-categorical theorems.
"""

from collections import Counter

# Signed boundary of the base, with the negative face first.
faces = dict(l="wx", g="xy", h="xy", i="xy", r="yz", a="gh", b="hi")
degree = {**dict.fromkeys("wxyz", 0), **dict.fromkeys("lghir", 1), "a": 2, "b": 2}


def boundary(chain):
    result = Counter()
    for (x, t), m in chain.items():
        if x in faces:
            lo, hi = faces[x]
            result[hi, t] += m
            result[lo, t] -= m
        if t == "e":
            sign = (-1) ** degree[x]
            result[x, "1"] += sign * m
            result[x, "0"] -= sign * m
    return result


def atom(x, t="e"):
    lo = hi = Counter({(x, t): 1})
    rows = [(lo, hi)]
    for _ in range(degree[x] + (t == "e")):
        lo, hi = -boundary(lo), +boundary(hi)
        rows.append((lo, hi))
    return tuple(reversed(rows))


def paste(k, first, second):
    """First then second at cut k, padding the shorter tableau by units."""
    empty = (Counter(), Counter())
    n = max(len(first), len(second))
    first += (empty,) * (n - len(first))
    second += (empty,) * (n - len(second))
    assert first[:k] == second[:k] and first[k][1] == second[k][0]
    rows = first[:k] + ((first[k][0], second[k][1]),)
    for j in range(k + 1, n):
        rows += (tuple(a + b for a, b in zip(first[j], second[j])),)
    return rows


def prism(**images):
    """Apply a chain map tensored with the identity to the generic a prism."""
    def image(chain):
        result = Counter()
        for (x, t), m in chain.items():
            for y in images.get(x, x):
                result[y, t] += m
        return result

    rows = tuple((image(lo), image(hi)) for lo, hi in atom("a"))
    for j in range(1, len(rows)):
        lo, hi = rows[j - 1]
        for chain in rows[j]:
            diff = hi.copy()
            diff.subtract(lo)
            assert boundary(chain) == diff
    return rows


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions for the prism checks")
    a, b = atom("a"), atom("b")
    # A prism starts with the source square, then the copy at 0.
    # It ends with the copy at 1 followed by the target square.
    start = paste(1, atom("g"), paste(0, atom("a", "0"), atom("y")))
    end = paste(1, paste(0, atom("x"), atom("a", "1")), atom("h"))
    assert a[:2] == start[:2] == end[:2]
    assert a[2] == (start[2][0], end[2][0])

    first = paste(1, a, paste(0, atom("b", "0"), atom("y")))
    second = paste(1, paste(0, atom("x"), atom("a", "1")), b)
    assert prism(a="ab", h="i") == paste(2, first, second)

    prefix = paste(1, paste(0, atom("l"), atom("g", "1")),
                   paste(0, atom("l", "0"), a))
    assert prism(x="w", g="lg", h="lh") == prefix
    suffix = paste(1, paste(0, a, atom("r", "1")),
                   paste(0, atom("h", "0"), atom("r")))
    assert prism(y="z", g="gr", h="hr") == suffix
    print("Prism boundaries, vertical composition and both whiskerings agree.")


if __name__ == "__main__":
    check()
