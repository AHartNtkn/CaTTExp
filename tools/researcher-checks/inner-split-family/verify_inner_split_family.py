#!/usr/bin/env python3
"""Exact checks for inner-split-family-resolution.md.

Requires Python 3.10 or later, with no third-party packages.

Run:
    python3 verify_inner_split_family.py

The JSON output checks the scalar seed identities symbolically and the
window/color calculations on a stated finite range. It does not implement
the entire globular syntax or replace the report's all-degree induction.
"""

from __future__ import annotations

import itertools
import json
from dataclasses import dataclass
from typing import Mapping


@dataclass(frozen=True)
class Poly:
    """An integer polynomial, with sorted tuples encoding monomials."""

    terms: tuple[tuple[tuple[str, ...], int], ...]

    @staticmethod
    def make(terms: Mapping[tuple[str, ...], int]) -> Poly:
        return Poly(tuple(sorted((m, c) for m, c in terms.items() if c)))

    @staticmethod
    def number(value: int) -> Poly:
        return Poly.make({(): value})

    @staticmethod
    def variable(name: str) -> Poly:
        return Poly.make({(name,): 1})

    @staticmethod
    def coerce(value: Poly | int) -> Poly:
        return value if isinstance(value, Poly) else Poly.number(value)

    def __add__(self, other: Poly | int) -> Poly:
        result = dict(self.terms)
        for monomial, coefficient in Poly.coerce(other).terms:
            result[monomial] = result.get(monomial, 0) + coefficient
        return Poly.make(result)

    def __radd__(self, other: Poly | int) -> Poly:
        return self + other

    def __neg__(self) -> Poly:
        return Poly.make({m: -c for m, c in self.terms})

    def __sub__(self, other: Poly | int) -> Poly:
        return self + (-Poly.coerce(other))

    def __rsub__(self, other: Poly | int) -> Poly:
        return Poly.coerce(other) - self

    def __mul__(self, other: Poly | int) -> Poly:
        result: dict[tuple[str, ...], int] = {}
        for first, c1 in self.terms:
            for second, c2 in Poly.coerce(other).terms:
                monomial = tuple(sorted(first + second))
                result[monomial] = result.get(monomial, 0) + c1 * c2
        return Poly.make(result)

    def __rmul__(self, other: Poly | int) -> Poly:
        return self * other

    def substitute(self, replacements: Mapping[str, Poly | int]) -> Poly:
        result = Poly.number(0)
        for monomial, coefficient in self.terms:
            product = Poly.number(coefficient)
            for variable in monomial:
                product *= replacements.get(variable, Poly.variable(variable))
            result += product
        return result

    def positive_on_positive_inputs(self) -> bool:
        return bool(self.terms) and all(c > 0 for _, c in self.terms)

    def __str__(self) -> str:
        if not self.terms:
            return "0"
        result = []
        for monomial, coefficient in sorted(
            self.terms, key=lambda term: (len(term[0]), term[0])
        ):
            factors = "*".join(monomial)
            absolute = abs(coefficient)
            body = (
                str(absolute)
                if not factors
                else factors if absolute == 1 else f"{absolute}*{factors}"
            )
            if not result:
                result.append(("-" if coefficient < 0 else "") + body)
            else:
                result.append((" - " if coefficient < 0 else " + ") + body)
        return "".join(result)


def exact_checks() -> dict:
    names = "a1 a2 b1 b2 A B X Y C F p q r n".split()
    values = {name: Poly.variable(name) for name in names}
    a1, a2, b1, b2, A, B, X, Y, C, F, p, q, r, n = (
        values[name] for name in names
    )
    zero = Poly.number(0)
    one = Poly.number(1)
    checks: list[dict[str, str]] = []

    def equal(name: str, left: Poly | int, right: Poly | int) -> None:
        left, right = Poly.coerce(left), Poly.coerce(right)
        residual = left - right
        if residual != zero:
            raise AssertionError(f"{name}: residual {residual}")
        checks.append({"name": name, "common_polynomial": str(left)})

    equal("left_split", (a1 + a2) * B, a1 * B + a2 * B)
    equal("right_split", A * (b1 + b2), A * b1 + A * b2)
    equal("repeated_loop_split", (n * A) * B, n * (A * B))
    equal("shifted_W", 1 + A * B + 1, (1 + A * B) + 1)

    u, v, z = X * F, C * Y, X * Y
    weights = {
        "a_y": q,
        "b_y": one,
        "c_y": v,
        "s": z,
        "W": one,
        "f_x": u,
        "H_L": p,
        "H_R": 1 + v,
        "f_y": q,
        "c_x": p,
        "b_x": one,
        "K": u,
        "J": 1 + u + v + z,
    }
    routes = {
        "P": ("a_y", "b_y", "c_y", "s", "W", "f_x", "H_L"),
        "P_prime": ("a_y", "b_y", "c_y", "W", "s", "f_x", "H_L"),
        "L": ("W", "H_R", "f_y", "s", "f_x", "H_L"),
        "R_prime": ("a_y", "b_y", "c_y", "s", "c_x", "b_x", "K"),
        "D": ("c_x", "b_x", "J", "f_y"),
    }

    def path(route: tuple[str, ...], table: Mapping[str, Poly]) -> Poly:
        return sum((table[head] for head in route), zero)

    equal(
        "E32",
        path(("W", "f_x", "H_L"), weights),
        path(("c_x", "b_x", "K"), weights),
    )
    equal(
        "E23",
        path(("a_y", "b_y", "c_y", "W"), weights),
        path(("W", "H_R", "f_y"), weights),
    )
    total = p + q + 2 + u + v + z
    for name, route in routes.items():
        equal("double_seed_" + name, path(route, weights), total)

    equal("E33_top", r + 1 + 1, 1 + (1 + r))
    equal("E33_consecutive_rank_correction", X * Y + 1 + 1, 1 + (1 + X * Y))
    equal("outer_J_actual_passive_charges", weights["J"], 1 + X * F + C * Y + X * Y)
    equal(
        "positive_cut_J",
        weights["J"].substitute({"C": 1, "F": 1}),
        (1 + X) * (1 + Y),
    )

    # Evaluate the declared unit words, not the proper formulas at zero.
    unit_x = dict(weights)
    for head in ("s", "f_x", "H_L", "c_x", "b_x"):
        unit_x[head] = zero
    unit_x["K"] = one
    unit_x["J"] = unit_x["W"] + unit_x["H_R"]
    for name, route in routes.items():
        equal("unit_x_" + name, path(route, unit_x), q + 2 + v)
    equal("unit_x_E33_top", 0 + 1 + 0, 0 + 1)

    unit_y = dict(weights)
    for head in ("s", "a_y", "b_y", "c_y", "H_R", "f_y"):
        unit_y[head] = zero
    unit_y["J"] = unit_y["K"]
    for name, route in routes.items():
        equal("unit_y_" + name, path(route, unit_y), p + 1 + u)
    equal("unit_y_E33_top", 0 + 0 + 1, 1 + 0)

    both_units = {head: zero for head in weights}
    for head in ("W", "K", "J"):
        both_units[head] = one
    for name, route in routes.items():
        equal("both_units_" + name, path(route, both_units), one)
    equal("both_units_E33_top", 0, 0)

    positive = {
        "square": A * B,
        "shifted_h": 1 + A * B,
        "K": u,
        "H_R": 1 + v,
        "J": 1 + u + v + z,
        "double_H": 1 + r,
        "outer_unary": A * B,
        "outer_H_L": A * B,
        "other_proper_head": one,
    }
    for name, polynomial in positive.items():
        if not polynomial.positive_on_positive_inputs():
            raise AssertionError(f"Positivity failed for {name}")

    old_H_residual = (r + 1 + 1) - (1 + 2)
    naive_J_residual = weights["J"] - (1 + X) * (1 + Y)
    unit_J_residual = unit_x["J"] - weights["J"].substitute({"X": 0})
    unit_K_residual = unit_x["K"] - weights["K"].substitute({"X": 0})
    expected_nonzero = {
        "old_double_H_charge": (old_H_residual, r - 1),
        "outer_J_with_passive_charges_one": (naive_J_residual, X * (F - 1) + Y * (C - 1)),
        "J_proper_formula_at_unit_x": (unit_J_residual, one),
        "K_proper_formula_at_unit_x": (unit_K_residual, one),
    }
    for name, (actual, expected) in expected_nonzero.items():
        if actual != expected or actual == zero:
            raise AssertionError(f"Expected obstruction not detected: {name}: {actual}")

    return {
        "symbolic_identity_count": len(checks),
        "symbolic_identities": checks,
        "proper_charge_positivity": {name: str(p) for name, p in positive.items()},
        "detected_naive_errors": {
            name: str(actual) for name, (actual, _) in expected_nonzero.items()
        },
    }


def color(interval: tuple[int, int], twice_cut: int) -> str | None:
    start, end = interval
    if not start < end:
        raise AssertionError("Only positive windows may receive a color")
    if 2 * end <= twice_cut:
        return "E"
    if 2 * start >= twice_cut:
        return "L"
    return None


def summary(word: tuple[str, ...]) -> tuple[bool, bool, bool]:
    seen_early = False
    early_before_late = False
    for letter in word:
        if letter == "E":
            seen_early = True
        elif letter == "L":
            early_before_late |= seen_early
        else:
            raise AssertionError(f"Invalid color {letter}")
    return "E" in word, "L" in word, early_before_late


def window_checks(bound: int = 8) -> dict:
    window_tests = 0
    separated_tests = 0
    overlap_tests = 0
    for a1, a2, b in itertools.product(range(bound + 1), repeat=3):
        total = a1 + a2 + b
        parents = [(0, total)] if a1 + a2 > 0 and b > 0 else []
        children = []
        if a1 > 0 and b > 0:
            children.append((0, a1 + b))
        if a2 > 0 and b > 0:
            children.append((a1, total))
        if a1 > 0 and a2 > 0 and b > 0:
            (s1, t1), (s2, t2) = children
            assert min(s1, s2) == 0 and max(t1, t2) == total
            assert min(t1, t2) - max(s1, s2) == b
            overlap_tests += 1

        for direction in ("left", "right"):
            # For a right split, a1,a2 denote the two right pieces and b
            # denotes the unsplit left input; child chronological order reverses.
            ordered = children if direction == "left" else list(reversed(children))
            for translation in (0, 3):
                translate = lambda window: (window[0] + translation, window[1] + translation)
                parent_windows = [translate(window) for window in parents]
                child_windows = [translate(window) for window in ordered]
                for twice_local_cut in range(-1, 2 * total + 2):
                    twice_cut = twice_local_cut + 2 * translation
                    parent_colors = tuple(color(window, twice_cut) for window in parent_windows)
                    child_colors = tuple(color(window, twice_cut) for window in child_windows)
                    parent_separated = None not in parent_colors
                    child_separated = None not in child_colors
                    assert parent_separated == child_separated, (
                        direction, a1, a2, b, translation, twice_cut,
                        parent_colors, child_colors,
                    )
                    if parent_separated:
                        assert summary(parent_colors) == summary(child_colors)
                        separated_tests += 1
                    window_tests += 1

    words = tuple(
        word
        for length in range(5)
        for word in itertools.product(("E", "L"), repeat=length)
    )
    context_tests = 0
    replacements = (((), ()), (("E",), ("E", "E")), (("L",), ("L", "L")))
    for before, after in itertools.product(words, repeat=2):
        for original, expanded in replacements:
            assert summary(before + original + after) == summary(before + expanded + after)
            context_tests += 1

    return {
        "input_masses": {"minimum": 0, "maximum": bound},
        "cut_positions": "all integers and half-integers from -1/2 to total+1/2",
        "translations": [0, 3],
        "directions": ["left", "right"],
        "window_comparisons": window_tests,
        "separated_window_comparisons": separated_tests,
        "positive_overlap_checks": overlap_tests,
        "surrounding_color_words_maximum_length": 4,
        "context_comparisons": context_tests,
    }


def main() -> None:
    result = {
        "status": "passed",
        "scope": {
            "symbolic": "exact identities in polynomial rings over the integers",
            "windows": "finite exhaustive check; universal argument is in the report",
            "excluded": "complete implementation or formal proof of the globular term theory",
        },
        "polynomials": exact_checks(),
        "windows": window_checks(),
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
