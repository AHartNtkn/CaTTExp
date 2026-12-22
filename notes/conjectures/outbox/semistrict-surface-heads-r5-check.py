"""Finite sanity checks for R5. Run with python3, without optimization."""
from itertools import product


# Bound leaves and constructors cannot be supplied by an ambient substitution.
# Here D is the fixed-in-X pattern of section 2. Retain a hole for its source
# and holes for unrestricted entries. This is a syntax test, not type inference.
X = "$bound_point"
Y = "$bound_sort"
S = "$bound_s"
TOP = "terminal"
D = ("tel", TOP, Y, Y, Y, S, S, "marked", "marked")
M = ("mu", D, Y)


def rec(d=D, point=X, carrier=M, operation="?u", cell="?v"):
    return ("leg", d, Y, carrier, point, operation, cell)


def identity(t):
    return ("id", t)


def body(t):
    return identity(("comp", X, t))


def substitute(t, env):
    if isinstance(t, tuple):
        return tuple(substitute(k, env) for k in t)
    return env.get(t, t)


def member(t):
    match t:
        case ("id", ("comp", "$bound_point",
                     ("leg", ("tel", _, "$bound_sort", "$bound_sort",
                              "$bound_sort", "$bound_s", "$bound_s",
                              "marked", "marked"), "$bound_sort",
                      _, "$bound_point", _, _))):
            return True
    return False


def patterns():
    c = body(rec())
    assert member(c) and not member(("vcomp", c, c))
    choices = [TOP, "identity", M, identity(M), "?other",
               ("leg", D, Y, M, "closed", "f", "r")]
    cases = ["?a", identity("?a"), body("?a"), body(rec(point="?a")),
             body(rec(carrier="?a")), c, ("vcomp", c, c), identity(X),
             ("comp", X, rec()), ("id", ("comp", "?a", rec()))]
    for pos in range(1, len(D)):
        d = D[:pos] + ("?a",) + D[pos + 1:]
        cases.append(body(rec(d)))
    count = 0
    for values in product(choices, repeat=3):
        env = dict(zip(("?a", "?u", "?v"), values))
        for t in cases:
            s = substitute(t, env)
            assert member(t) == member(s)
            assert (t == identity(X)) == (s == identity(X))
            count += 1
    return count


def groupoid(n):
    # Write the cyclic group additively. Check the cone invariant for all
    # possible endpoint changes, even allowing a nontrivial common target.
    elements = range(n)
    squares = twists = cones = 0
    for u, v, new_u, new_v, src, tgt in product(elements, repeat=6):
        if (u + tgt - src - new_u) % n or (v + tgt - src - new_v) % n:
            continue
        assert (v - u) % n == (new_v - new_u) % n
        squares += 1
    assert squares == n**4

    def loop(e_z, e_m, h):
        return (-e_z - e_m + h + e_z) % n

    for a, b, c, d, e, f in product(elements, repeat=6):
        left, right = loop(a, b, c), loop(d, e, f)
        # The lifted label k satisfies k + b = b + 1.
        k = (b + 1 - b) % n
        altered = loop(a, b, c + k)
        assert (altered - left) % n == 1
        assert not (left == right == altered)
        assert loop(a, b, b) == 0
        twists += 1

    # In U(z,z), an arrow from (u,v) to (x,y) is a vertex change s
    # with u = s + x and v = s + y. Look for *any* common source in V.
    for delta, other in product(elements, repeat=2):
        found = False
        for u, v, s, t in product(elements, repeat=4):
            if u == s == t and v == (s + delta) % n == (t + other) % n:
                found = True
                cones += 1
        assert found == (delta == other)
    return squares, twists, cones


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    print(patterns(), "substitution cases")
    for size in (2, 3, 4, 5):
        sq, tw, co = groupoid(size)
        print(f"C{size}  {sq} squares, {tw} pairs of readings, {co} common-source cones")
