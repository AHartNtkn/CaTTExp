"""Generate raw kcheck tests of the cancellation lemma, including its recursion.

Run with Python 3.10+ and redirect stdout to a .ktt file. Argument = max
dimension of the cells being compared. Above 4 the native DES implementation
runs out of built-in compositions, so only the pure heads are tested there.
The generated file is self-contained.
"""
import sys


def call(name, *args):
    return f"{name}({', '.join(args)})"


def context(i, factors, parallel=False):
    """Paste globes at cut i. Return the declarations in pasting order."""
    decls = []
    ty = "*"
    for j in range(i):
        decls.append((f"s{j} t{j}", ty))
        ty = f"s{j} -> t{j}"
    decls.append(("b0", ty))
    for pos, (name, height) in enumerate(factors):
        decls.append((f"b{pos+1}", ty))
        inner = f"b{pos} -> b{pos+1}"
        for j in range(i+1, height):
            decls.append((f"{name}s{j} {name}t{j}", inner))
            inner = f"{name}s{j} -> {name}t{j}"
        decls.append(("x y" if name == "x" and parallel else name, inner))
    return decls


def head(name, decls, src, tgt, negative=False):
    ctx = " ".join(f"({names} : {ty})" for names, ty in decls)
    print(f"{'fail ' if negative else ''}coh {name} {ctx} : {src} -> {tgt}")


def whisk(i, n, side, x, v):
    # n is the larger dimension and v has dimension i+1.
    label = "R" if n == i+1 else side
    return call(f"W{label}_{i}_{n}", *((x, v) if side == "R" else (v, x)))


def factors(i, n, side, family):
    fixed = {"A": [("v", i+1), ("r", i+1)], "Q": [("q", i+2)],
             "U": [], "W": [("v", i+1)]}[family]
    row = [("x", n)] + fixed
    return row if side == "R" else row[::-1]


def orientation(i, m, family):
    # Which branch is the source? Only the outer prism alternates.
    return (m-1) % 2 if family == "Q" and i == 0 else 0


def comparison(i, m, side, family, x, args):
    if family == "Q" and m == i+1:
        return whisk(i, i+2, "L" if side == "R" else "R", args[0], x)
    values = [x, *args]
    return call(f"{family}{side}_{i}_{m}", *(values if side == "R" else values[::-1]))


def pads(i, n, side, family, branch, args):
    """From the innermost padding to the outermost, using proper faces only."""
    for j in range(i+1, n):
        right = branch == orientation(i, j, family)
        face = f"xt{j}" if right else f"xs{j}"
        yield j, "R" if right else "L", comparison(i, j, side, family, face, args)


def boundary(i, n, side, family, branch):
    def act(x, v):
        return whisk(i, n, side, x, v)

    if family == "A":
        args = ["v", "r"]
        cell = act("x", whisk(i, i+1, side, "v", "r")) if branch else act(act("x", "v"), "r")
    elif family == "Q":
        args = ["q"]
        cell = act("x", ("qs" if branch == 0 else "qt") + str(i+1))
    else:
        args = []
        cell = "x" if branch else act("x", call(f"I{i}", "b1" if side == "R" else "b0"))
    for j, direction, pad in pads(i, n, side, family, branch, args):
        cell = whisk(j, n, direction, cell, pad)
    return cell


def cancellation(i, n, side):
    decls = context(i, factors(i, n, side, "W"), parallel=True)
    ctx = []
    for names, ty in decls:
        if names == "v":
            ctx.append(f"(v : {ty})^inv")
        elif names != "x y":
            ctx.append(f"{{{names} : {ty}}}")
    x_ty = dict(decls)["x y"]
    ctx.append(f"(x y : {x_ty})")
    a, b = [whisk(i, n, side, z, "v") for z in ("x", "y")]
    ctx.append(f"(h : {a} -> {b})")
    r = call("inv_r" if side == "R" else "inv_l", "v")
    q = call("inv_rho" if side == "R" else "inv_lam", "v")
    h = whisk(i, n+1, side, "h", r)

    # The two cells being compared after removing each family of pads.
    def after(family, z):
        if family == "A":
            return whisk(i, n, side, z, whisk(i, i+1, side, "v", r))
        if family == "Q":
            return whisk(i, n, side, z, call(f"I{i}", "b1"))
        return z

    for family, args in [("A", ["v", r]), ("Q", [q]), ("U", [])]:
        for j, direction, pad in pads(i, n, side, family, 0, args):
            h = whisk(j, n+1, direction, h, pad)
        left, right = [comparison(i, n, side, family, z, args) for z in ("x", "y")]
        if orientation(i, n, family):
            right = call("inv_l", right)
        else:
            left = call("inv_l", left)
        h = whisk(n, n+1, "R", left, whisk(n, n+1, "R", h, right))
        a, b = after(family, "x"), after(family, "y")
        stack = []
        for j, direction, pad in pads(i, n, side, family, 1, args):
            stack.append((j, direction, pad, a, b))
            a, b = [whisk(j, n, direction, z, pad) for z in (a, b)]
        for j, direction, pad, a, b in reversed(stack):
            h = call(f"cancel{direction}_{j}_{n}", pad, a, b, h)
    print(f"let cancel{side}_{i}_{n} {' '.join(ctx)} : x -> y := {h}")


def generate(limit):
    for i in range(limit):
        decls = context(i, [])
        head(f"I{i}", decls, "b0", "b0")
    for n in range(1, limit+2):
        for i in range(n):
            for side in ("R", "L"):
                decls = context(i, factors(i, n, side, "W"))
                if n == i+1:
                    if side == "L":
                        continue
                    src, tgt = "b0", "b2"
                else:
                    src, tgt = [whisk(i, n-1, side, f"x{f}{n-1}", "v") for f in "st"]
                head(f"W{side}_{i}_{n}", decls, src, tgt)
    for n in range(1, limit+1):
        for i in reversed(range(n)):
            for side in ("R", "L") if i else ("R",):
                for family in ("A", "Q", "U"):
                    if family == "Q" and n == i+1:
                        continue
                    decls = context(i, factors(i, n, side, family))
                    a = orientation(i, n, family)
                    src, tgt = [boundary(i, n, side, family, b) for b in (a, 1-a)]
                    name = f"{family}{side}_{i}_{n}"
                    head(name, decls, src, tgt)
                    if family == "Q" and i == 0:
                        head("reverse" + name, decls, tgt, src, negative=True)
                if n <= 4:
                    cancellation(i, n, side)


if __name__ == "__main__":
    generate(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
