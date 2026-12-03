"""Check the native schedules and the map labels of the marked join prefix."""

from itertools import product


def execute(word):
    # a and b are the two left slots, c is the changing right slot.
    slots, layer = list("cba"), 0
    for step in word:
        if step in ("1", "2"):
            assert int(step) == layer + 1
            layer += 1
        else:
            start = slots.index(step[0])
            assert slots[start:start + 2] == list(step)
            slots[start:start + 2] = reversed(step)
    assert slots == list("abc") and layer == 2


def check_routes():
    # The outer C crosses the changing slot with both left slots.
    advances = ["1", "2"]
    before, after = ["cb", "ca"], ["ca", "cb"]
    source = advances + before + ["ba"]
    route = ["ba"] + advances + after
    execute(source)
    execute(route)
    # Both updates occur on c, which is still spatially left of the ba crossing.
    for j, update in enumerate(advances):
        assert route[j:j + 2] == ["ba", update] and route[-2:] == after
        route[j:j + 2] = [update, "ba"]
        execute(route)
    # Independently apply the padded left naturality after both advances.
    assert source[len(advances):] == before + ["ba"]
    assert route == advances + ["ba"] + after


def down(k, n):
    return max(n - k, 0)


def right_naturality(length, mass, n):
    return 0 if length and mass else n


def check_labels():
    values = range(4)
    for a, b, c, d, n in product(values, repeat=5):
        # (7), both inner splits, and the join with its whole correction.
        assert (a + b) * c == a * c + b * c
        assert a * (c + d) == a * c + a * d
        assert down((a + b) * c, n) == down(b * c, down(a * c, n))
        assert down(a * (c + d), n) == down(a * c, down(a * d, n))
        assert down(a * b, n + a * b) == n
        # Both subdivisions of t, and (16) including its nonidentity cases.
        assert right_naturality(a, b + c, n) == right_naturality(
            a, b, right_naturality(a, c, n))
        assert right_naturality(a + b, c, n) == right_naturality(
            a, c, right_naturality(b, c, n))
        assert right_naturality(a, b, down(a * b * c, n)) == right_naturality(a, b, n)
    # Exhaust the support test for (14) at every outer cut, including units.
    for left, cut, right in product(range(4), repeat=3):
        if left <= cut <= right:
            y_on_left = left <= 2 < cut
            second_on_right = cut <= 1 < right
            assert not (y_on_left and second_on_right)
    for n in range(10):
        assert down(1, n + 1) == n
        assert down(0, n) == n
    assert down(1, 0) + 1 != 0


if __name__ == "__main__":
    check_routes()
    check_labels()
    print("Both corrections type on the three slots. All subdivision and factorization checks pass.")
