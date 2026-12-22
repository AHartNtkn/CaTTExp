"""Check the two square counts in the ordinary walking 2-cell.

Only a check of the finite example. The abstract collapse is a separate proof.
"""

from itertools import product

# Arrows of D^2 with their endpoints. The crossing hom has order r < s.
ends = {"i": (0, 0), "j": (1, 1), "r": (0, 1), "s": (0, 1)}


def compose(after, before):
    assert ends[before][1] == ends[after][0]
    if before in ("i", "j"):
        return after
    assert after in ("i", "j")
    return before


def has_filler(source, target):
    assert ends[source] == ends[target]
    return source == target or (source, target) == ("r", "s")


def squares():
    """Use the convention bottom.left => right.top."""
    for top, bottom, left, right in product(ends, repeat=4):
        if ends[left] != (ends[top][0], ends[bottom][0]):
            continue
        if ends[right] != (ends[top][1], ends[bottom][1]):
            continue
        source = compose(bottom, left)
        target = compose(right, top)
        if has_filler(source, target):
            yield (top, bottom, left, right), has_filler(target, source)


def main():
    # No nonidentity equivalences in D^2, so distinct squares give distinct
    # components. The same list describes the two pole-identified data sets.
    lax = dict(squares())
    pseudo = {square for square, invertible in lax.items() if invertible}
    extra = set(lax) - pseudo
    assert (len(lax), len(pseudo)) == (14, 10)
    witness = ("s", "r", "i", "j")
    assert witness in extra
    assert {sq for sq in lax if sq[:2] == witness[:2]} == {witness}
    assert not any(sq[:2] == witness[:2] for sq in pseudo)
    print(f"All lax squares {len(lax)}, pseudo squares {len(pseudo)}")
    print(f"Extra squares (top, bottom, left, right) {sorted(extra)}")


if __name__ == "__main__":
    main()
