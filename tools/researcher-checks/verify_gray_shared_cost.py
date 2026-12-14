#!/usr/bin/env python3
"""Exact finite checks for the shared Gray side-condition construction.

Standard-library-only; run with Python 3.10 or later.  This is a finite check of
the identities used in q3-marginals-proof.md, not a replacement for its proofs.
It checks an interval-labelled ordered arithmetic-circuit DAG engine with exact
substitution and sparse/scalar/matrix evaluation, all generated cube atoms
through dimension 6, all cells in the
composition closure of cube atoms through dimension 3, mixed-dimensional globe
tensors, and total-cell selectors and deterministic operation checks with
non-atomic factor composites.  The proof is in
gray-side-condition-shared-cost-resolution.md.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict, deque
from dataclasses import dataclass
from itertools import combinations, permutations, product
from math import comb
import json
from pathlib import Path


Word = tuple[int, ...]
Chain = tuple[tuple[Word, int], ...]
Row = tuple[Chain, Chain]
EMPTY: Chain = ()


def chain(terms: dict[Word, int] | Counter[Word]) -> Chain:
    return tuple(sorted((word, coefficient) for word, coefficient in terms.items()
                        if coefficient))


def singleton(word: Word) -> Chain:
    return ((word, 1),)


def add(a: Chain, b: Chain) -> Chain:
    result = Counter(dict(a))
    result.update(dict(b))
    return chain(result)


def subtract(a: Chain, b: Chain) -> Chain:
    result = Counter(dict(a))
    for word, coefficient in b:
        result[word] -= coefficient
    return chain(result)


def tensor_chain(a: Chain, b: Chain) -> Chain:
    result: Counter[Word] = Counter()
    for left, left_coefficient in a:
        for right, right_coefficient in b:
            result[left + right] += left_coefficient * right_coefficient
    return chain(result)


@dataclass(frozen=True)
class Factor:
    degrees: tuple[int, ...]
    sources: tuple[int | None, ...]
    targets: tuple[int | None, ...]

    @staticmethod
    def globular_ordinal(degrees: tuple[int, ...]) -> Factor:
        assert degrees and degrees[0] == degrees[-1] == 0
        assert all(abs(a - b) == 1 for a, b in zip(degrees, degrees[1:]))
        sources: list[int | None] = []
        targets: list[int | None] = []
        for index, degree in enumerate(degrees):
            if degree == 0:
                sources.append(None)
                targets.append(None)
            else:
                sources.append(max(j for j in range(index)
                                   if degrees[j] == degree - 1))
                targets.append(min(j for j in range(index + 1, len(degrees))
                                   if degrees[j] == degree - 1))
        return Factor(degrees, tuple(sources), tuple(targets))

    @staticmethod
    def globe(dimension: int) -> Factor:
        assert dimension >= 0
        return Factor.globular_ordinal(tuple(range(dimension + 1))
                                       + tuple(range(dimension - 1, -1, -1)))


@dataclass(frozen=True)
class Cell:
    rows: tuple[Row, ...]

    @staticmethod
    def canonical(rows: list[Row] | tuple[Row, ...]) -> Cell:
        values = list(rows)
        while len(values) > 1 and values[-1] == (EMPTY, EMPTY):
            values.pop()
        assert values
        return Cell(tuple(values))

    @property
    def dimension(self) -> int:
        return len(self.rows) - 1

    def row(self, degree: int, sign: int) -> Chain:
        return self.rows[degree][sign] if degree < len(self.rows) else EMPTY

    def face(self, degree: int, sign: int) -> Cell:
        if degree >= self.dimension:
            return self
        top = self.row(degree, sign)
        return Cell.canonical(self.rows[:degree] + ((top, top),))


def atom_factor(factor: Factor, basis: int) -> Cell:
    dimension = factor.degrees[basis]
    rows: list[Row] = [(EMPTY, EMPTY)] * (dimension + 1)
    negative = positive = basis
    rows[dimension] = (singleton((basis,)), singleton((basis,)))
    for degree in range(dimension - 1, -1, -1):
        source = factor.sources[negative]
        target = factor.targets[positive]
        assert source is not None and target is not None
        negative, positive = source, target
        rows[degree] = (singleton((negative,)), singleton((positive,)))
    return Cell.canonical(rows)


def unit_cell() -> Cell:
    return Cell(((singleton(()), singleton(())),))


def tensor_cell(left: Cell, right: Cell) -> Cell:
    rows: list[Row] = []
    for degree in range(left.dimension + right.dimension + 1):
        signs: list[Chain] = []
        for sign in (0, 1):
            value = EMPTY
            for left_degree in range(degree + 1):
                right_degree = degree - left_degree
                right_sign = sign ^ (left_degree & 1)
                value = add(value, tensor_chain(left.row(left_degree, sign),
                                               right.row(right_degree, right_sign)))
            signs.append(value)
        rows.append((signs[0], signs[1]))
    return Cell.canonical(rows)


def tensor_cells(cells: list[Cell] | tuple[Cell, ...]) -> Cell:
    result = unit_cell()
    for current in cells:
        result = tensor_cell(result, current)
    return result


def atom_tensor(factors: tuple[Factor, ...], word: Word) -> Cell:
    return tensor_cells([atom_factor(factor, basis)
                         for factor, basis in zip(factors, word)])


def boundary(factors: tuple[Factor, ...], value: Chain) -> Chain:
    result: Counter[Word] = Counter()
    for word, coefficient in value:
        parity = 0
        for position, (factor, basis) in enumerate(zip(factors, word)):
            degree = factor.degrees[basis]
            if degree:
                source, target = factor.sources[basis], factor.targets[basis]
                assert source is not None and target is not None
                sign = -1 if parity & 1 else 1
                result[word[:position] + (target,) + word[position + 1:]] += sign * coefficient
                result[word[:position] + (source,) + word[position + 1:]] -= sign * coefficient
            parity += degree
    return chain(result)


def validate(factors: tuple[Factor, ...], cell: Cell) -> None:
    for degree, row in enumerate(cell.rows):
        for value in row:
            assert all(coefficient == 1 for _, coefficient in value)
            for word, _ in value:
                assert len(word) == len(factors)
                assert sum(factor.degrees[basis]
                           for factor, basis in zip(factors, word)) == degree
            if degree:
                assert boundary(factors, value) == subtract(cell.row(degree - 1, 1),
                                                            cell.row(degree - 1, 0))
    assert cell.rows[-1][0] == cell.rows[-1][1]
    assert sum(coefficient for _, coefficient in cell.row(0, 0)) == 1
    assert sum(coefficient for _, coefficient in cell.row(0, 1)) == 1


def project_chain(factors: tuple[Factor, ...], retained: tuple[int, ...], value: Chain) -> Chain:
    keep = set(retained)
    result: Counter[Word] = Counter()
    for word, coefficient in value:
        if any(position not in keep and factor.degrees[basis] > 0
               for position, (factor, basis) in enumerate(zip(factors, word))):
            continue
        result[tuple(word[position] for position in retained)] += coefficient
    return chain(result)


def project_cell(factors: tuple[Factor, ...], retained: tuple[int, ...], cell: Cell) -> Cell:
    return Cell.canonical([(project_chain(factors, retained, minus),
                            project_chain(factors, retained, plus))
                           for minus, plus in cell.rows])


def compose(left: Cell, right: Cell, level: int) -> Cell | None:
    if left.face(level, 1) != right.face(level, 0):
        return None
    rows: list[Row] = []
    for degree in range(max(left.dimension, right.dimension) + 1):
        if degree < level:
            assert left.row(degree, 0) == right.row(degree, 0)
            assert left.row(degree, 1) == right.row(degree, 1)
            rows.append((left.row(degree, 0), left.row(degree, 1)))
        elif degree == level:
            rows.append((left.row(degree, 0), right.row(degree, 1)))
        else:
            rows.append((add(left.row(degree, 0), right.row(degree, 0)),
                         add(left.row(degree, 1), right.row(degree, 1))))
    return Cell.canonical(rows)


def closure(factors: tuple[Factor, ...]) -> set[Cell]:
    height = sum(max(factor.degrees) for factor in factors)
    seeds = [atom_tensor(factors, word)
             for word in product(*(range(len(factor.degrees)) for factor in factors))]
    all_cells = set(seeds)
    pending = deque(seeds)
    source_index = [defaultdict(set) for _ in range(height)]
    target_index = [defaultdict(set) for _ in range(height)]
    while pending:
        current = pending.popleft()
        validate(factors, current)
        for level in range(height):
            source = current.face(level, 0)
            target = current.face(level, 1)
            partners_right = tuple(source_index[level][target])
            partners_left = tuple(target_index[level][source])
            source_index[level][source].add(current)
            target_index[level][target].add(current)
            for left, right in [(current, other) for other in partners_right] + [
                    (other, current) for other in partners_left]:
                if max(left.dimension, right.dimension) <= level:
                    continue
                result = compose(left, right, level)
                assert result is not None
                if result not in all_cells:
                    all_cells.add(result)
                    pending.append(result)
    return all_cells


def retained_sets(count: int, maximum: int):
    for size in range(min(count, maximum) + 1):
        yield from combinations(range(count), size)


def recover_row(factors: tuple[Factor, ...], projections: dict[tuple[int, ...], Cell],
                degree: int, sign: int) -> Chain:
    result: Counter[Word] = Counter()
    for retained in retained_sets(len(factors), degree):
        marginal = projections[retained].row(degree, sign)
        for positive_word, coefficient in marginal:
            if any(factors[position].degrees[basis] == 0
                   for position, basis in zip(retained, positive_word)):
                continue
            assert coefficient == 1
            full_word: list[int | None] = [None] * len(factors)
            for position, basis in zip(retained, positive_word):
                full_word[position] = basis
            for position in range(len(factors)):
                if position in retained:
                    continue
                extended = tuple(sorted(retained + (position,)))
                lookup = {value: offset for offset, value in enumerate(extended)}
                candidates = []
                for word, extra_coefficient in projections[extended].row(degree, sign):
                    if factors[position].degrees[word[lookup[position]]] != 0:
                        continue
                    if all(word[lookup[j]] == full_word[j] for j in retained):
                        assert extra_coefficient == 1
                        candidates.append(word[lookup[position]])
                assert len(candidates) == 1
                full_word[position] = candidates[0]
            assert all(entry is not None for entry in full_word)
            result[tuple(int(entry) for entry in full_word)] += 1
    return chain(result)


def verify_cell(factors: tuple[Factor, ...], cell: Cell, counts: Counter[str]) -> None:
    validate(factors, cell)
    projections = {retained: project_cell(factors, retained, cell)
                   for retained in retained_sets(len(factors), cell.dimension + 1)}
    for retained, projected in projections.items():
        validate(tuple(factors[position] for position in retained), projected)
        counts['projection_tables'] += 1
    positive_generators = sum(sum(degree > 0 for degree in factor.degrees)
                              for factor in factors)
    for degree in range(cell.dimension + 1):
        bound = sum(comb(positive_generators, size)
                    for size in range(min(degree, positive_generators) + 1))
        for sign in (0, 1):
            assert recover_row(factors, projections, degree, sign) == cell.row(degree, sign)
            assert len(cell.row(degree, sign)) <= bound
            counts['reconstructed_rows'] += 1
    counts['validated_cells'] += 1


def total_separator(factors: tuple[Factor, ...], factor_cells: tuple[Cell, ...]) -> tuple[Word, int]:
    total = tensor_cells(factor_cells)
    assert total.dimension > 0
    selected = next(index for index, cell in enumerate(factor_cells) if cell.dimension > 0)
    selected_cell = factor_cells[selected]
    difference = subtract(selected_cell.row(selected_cell.dimension - 1, 1),
                          selected_cell.row(selected_cell.dimension - 1, 0))
    assert difference
    selected_word, selected_coefficient = difference[0]
    basis_word = []
    for index, cell in enumerate(factor_cells):
        local_word = selected_word if index == selected else cell.rows[-1][0][0][0]
        assert len(local_word) == 1
        basis_word.append(local_word[0])
    parity = sum(cell.dimension for cell in factor_cells[:selected])
    expected = selected_coefficient * (-1 if parity & 1 else 1)
    actual = dict(subtract(total.row(total.dimension - 1, 1),
                           total.row(total.dimension - 1, 0))).get(tuple(basis_word), 0)
    assert actual == expected and abs(actual) == 1
    return tuple(basis_word), expected


def map_tensor_chain(value: Chain, columns: list[dict[int, Chain]]) -> Chain:
    result = EMPTY
    for source_word, coefficient in value:
        image = singleton(())
        for basis, factor_columns in zip(source_word, columns):
            image = tensor_chain(image, factor_columns[basis])
        scaled = tuple((word, coefficient * entry) for word, entry in image)
        result = add(result, scaled)
    return result


def map_tensor_cell(cell: Cell, columns: list[dict[int, Chain]]) -> Cell:
    return Cell.canonical([(map_tensor_chain(minus, columns),
                            map_tensor_chain(plus, columns))
                           for minus, plus in cell.rows])


def weak_compositions(total: int, length: int):
    if length == 1:
        yield (total,)
    else:
        for first in range(total + 1):
            for rest in weak_compositions(total - first, length - 1):
                yield (first,) + rest


def verify_substitution_projections(interval: Factor, counts: Counter[str]) -> None:
    for source_count in range(1, 4):
        source_factors = (interval,) * source_count
        source_cells = closure(source_factors)
        for target_count in range(5):
            target_factors = (interval,) * target_count
            for lengths in weak_compositions(target_count, source_count):
                intervals = []
                columns = []
                start = 0
                for length in lengths:
                    positions = tuple(range(start, start + length))
                    intervals.append(positions)
                    start += length
                    states = [0] * length
                    edges = EMPTY
                    for position in range(length):
                        states[position] = 1
                        edges = add(edges, singleton(tuple(states)))
                        states[position] = 2
                    columns.append({0: singleton((0,) * length),
                                    1: edges,
                                    2: singleton((2,) * length)})
                for source_cell in source_cells:
                    image = map_tensor_cell(source_cell, columns)
                    validate(target_factors, image)
                    for retained in retained_sets(target_count, target_count):
                        keep = set(retained)
                        used_source = tuple(index for index, positions in enumerate(intervals)
                                            if any(position in keep for position in positions))
                        reduced_columns = []
                        for index in used_source:
                            positions = intervals[index]
                            local_retained = tuple(offset for offset, position in enumerate(positions)
                                                   if position in keep)
                            reduced_columns.append({basis: project_chain(
                                (interval,) * len(positions), local_retained, value)
                                for basis, value in columns[index].items()})
                        left = project_cell(target_factors, retained, image)
                        projected_source = project_cell(source_factors, used_source, source_cell)
                        right = map_tensor_cell(projected_source, reduced_columns)
                        assert left == right
                        counts['substitution_projection_equalities'] += 1


def matrix_multiply(left: tuple[int, int, int, int], right: tuple[int, int, int, int]):
    return (left[0] * right[0] + left[1] * right[2],
            left[0] * right[1] + left[1] * right[3],
            left[2] * right[0] + left[3] * right[2],
            left[2] * right[1] + left[3] * right[3])


def verify_operation_matrices(factors: tuple[Factor, ...], factor_cells: tuple[Cell, ...],
                              counts: Counter[str]) -> None:
    total = tensor_cells(factor_cells)
    candidates = [total] + [atom_tensor(factors, word) for word in product(
        *(range(len(factor.degrees)) for factor in factors))]
    for candidate in candidates:
        for degree, candidate_row in enumerate(candidate.rows):
            for candidate_chain in candidate_row:
                for sign in (0, 1):
                    result = [0, 0, 0, 0]
                    for word, coefficient in candidate_chain:
                        matrix = (1, 0, 0, 1)
                        for factor, factor_cell, basis in zip(factors, factor_cells, word):
                            local_degree = factor.degrees[basis]
                            variable = [0, 0, 0, 0]
                            for parity in (0, 1):
                                destination = parity ^ (local_degree & 1)
                                present = (basis,) in dict(factor_cell.row(local_degree, sign ^ parity))
                                variable[2 * parity + destination] = int(present)
                            matrix = matrix_multiply(matrix, tuple(variable))
                        for entry in range(4):
                            result[entry] += coefficient * matrix[entry]
                    inner = result[degree & 1]
                    reference = total.row(degree, sign)
                    candidate_support = set(dict(candidate_chain))
                    reference_support = set(dict(reference))
                    assert inner == len(candidate_support & reference_support)
                    difference_count = len(candidate_chain) + len(reference) - 2 * inner
                    assert difference_count == len(candidate_support ^ reference_support)
                    assert (difference_count == 0) == (candidate_chain == reference)
                    counts['operation_matrix_equalities'] += 1


@dataclass(frozen=True)
class Gate:
    operation: str
    interval: tuple[int, int]
    degree: int
    data: tuple[int, ...]


class CircuitPool:
    """Hash-consed positive ordered circuits, including typed zero polynomials.

    Gate references are integer indices.  Every nonzero monomial at a gate
    chooses one basis index from each factor in its half-open interval.  The
    degree is the sum of homological basis degrees, not the number of factors.
    """

    def __init__(self, factors: tuple[Factor, ...]):
        self.factors = factors
        self.gates: list[Gate] = []
        self.interned: dict[Gate, int] = {}

    def emit(self, gate: Gate) -> int:
        if gate in self.interned:
            return self.interned[gate]
        index = len(self.gates)
        self.gates.append(gate)
        self.interned[gate] = index
        return index

    def zero(self, interval: tuple[int, int], degree: int) -> int:
        assert 0 <= interval[0] <= interval[1] <= len(self.factors) and degree >= 0
        return self.emit(Gate('constant', interval, degree, (0,)))

    def one(self, position: int) -> int:
        assert 0 <= position <= len(self.factors)
        return self.emit(Gate('constant', (position, position), 0, (1,)))

    def variable(self, position: int, basis: int) -> int:
        factor = self.factors[position]
        assert 0 <= basis < len(factor.degrees)
        return self.emit(Gate('variable', (position, position + 1),
                              factor.degrees[basis], (position, basis)))

    def plus(self, left: int, right: int) -> int:
        a, b = self.gates[left], self.gates[right]
        assert a.interval == b.interval and a.degree == b.degree
        return self.emit(Gate('plus', a.interval, a.degree, (left, right)))

    def times(self, left: int, right: int) -> int:
        a, b = self.gates[left], self.gates[right]
        assert a.interval[1] == b.interval[0]
        return self.emit(Gate('times', (a.interval[0], b.interval[1]),
                              a.degree + b.degree, (left, right)))

    def polynomial(self, value: Chain, interval: tuple[int, int], degree: int) -> int:
        start, end = interval
        result = self.zero(interval, degree)
        for word, coefficient in value:
            assert coefficient >= 0 and len(word) == end - start
            assert sum(self.factors[position].degrees[basis]
                       for position, basis in zip(range(start, end), word)) == degree
            term = self.one(start)
            for position, basis in zip(range(start, end), word):
                term = self.times(term, self.variable(position, basis))
            for _ in range(coefficient):
                result = self.plus(result, term)
        return result

    def zero_flags(self) -> list[bool]:
        flags = []
        for index, gate in enumerate(self.gates):
            if gate.operation == 'constant':
                flags.append(gate.data[0] == 0)
            elif gate.operation == 'variable':
                flags.append(False)
            else:
                left, right = gate.data
                assert left < index and right < index
                flags.append((flags[left] and flags[right]) if gate.operation == 'plus'
                             else (flags[left] or flags[right]))
        return flags

    def live_gates(self, roots: list[int] | tuple[int, ...]) -> tuple[set[int], list[bool]]:
        flags = self.zero_flags()
        live = set()
        pending = list(roots)
        while pending:
            index = pending.pop()
            if index in live or flags[index]:
                continue
            live.add(index)
            gate = self.gates[index]
            if gate.operation in ('plus', 'times'):
                pending.extend(gate.data)
        return live, flags

    def evaluate(self, roots, variable_value, zero, one, addition, multiplication):
        live, flags = self.live_gates(roots)
        values = {}
        for index in sorted(live):
            gate = self.gates[index]
            if gate.operation == 'constant':
                assert gate.data == (1,)
                values[index] = one
            elif gate.operation == 'variable':
                values[index] = variable_value(*gate.data)
            else:
                left, right = gate.data
                a = zero if flags[left] else values[left]
                b = zero if flags[right] else values[right]
                values[index] = addition(a, b) if gate.operation == 'plus' else multiplication(a, b)
        return {root: zero if flags[root] else values[root] for root in roots}

    def sparse(self, roots):
        return self.evaluate(roots, lambda position, basis: singleton((basis,)),
                             EMPTY, singleton(()), add, tensor_chain)

    def scalar(self, roots, assignment=None):
        value = (lambda position, basis: 1) if assignment is None else assignment
        return self.evaluate(roots, value, 0, 1, lambda a, b: a + b, lambda a, b: a * b)

    def matrices(self, roots, assignments):
        return self.evaluate(roots, lambda position, basis: assignments[position, basis],
                             (0, 0, 0, 0), (1, 0, 0, 1),
                             lambda a, b: tuple(x + y for x, y in zip(a, b)), matrix_multiply)


def substitute_roots(source: CircuitPool, roots, target: CircuitPool,
                     boundaries: tuple[int, ...], replacements: dict[tuple[int, int], int]):
    """Clone source gates only; replacement gate DAGs are reused by reference."""
    assert len(boundaries) == len(source.factors) + 1
    assert all(0 <= value <= len(target.factors) for value in boundaries)
    assert all(a <= b for a, b in zip(boundaries, boundaries[1:]))
    source_size = len(source.gates)
    cone = set()
    pending = list(roots)
    while pending:
        index = pending.pop()
        assert index < source_size
        if index in cone:
            continue
        cone.add(index)
        gate = source.gates[index]
        if gate.operation in ('plus', 'times'):
            pending.extend(gate.data)
    before = len(target.gates)
    copies = {}
    for index in sorted(cone):
        gate = source.gates[index]
        interval = boundaries[gate.interval[0]], boundaries[gate.interval[1]]
        if gate.operation == 'variable':
            result = replacements[gate.data]
            replacement = target.gates[result]
            assert replacement.interval == interval and replacement.degree == gate.degree
        elif gate.operation == 'constant':
            result = target.zero(interval, gate.degree) if gate.data == (0,) else target.one(interval[0])
        else:
            left, right = (copies[child] for child in gate.data)
            result = target.plus(left, right) if gate.operation == 'plus' else target.times(left, right)
        assert target.gates[result].interval == interval
        assert target.gates[result].degree == gate.degree
        copies[index] = result
    assert len(target.gates) - before <= len(cone)
    return {root: copies[root] for root in roots}, len(cone)


def tensor_table_circuits(pool: CircuitPool, cells: tuple[Cell, ...]):
    assert len(cells) == len(pool.factors)
    prior = {(0, sign): pool.one(0) for sign in (0, 1)}
    prior_height = 0
    for position, cell in enumerate(cells):
        local = {(degree, sign): pool.polynomial(cell.row(degree, sign),
                                                 (position, position + 1), degree)
                 for degree in range(cell.dimension + 1) for sign in (0, 1)}
        current = {}
        height = prior_height + cell.dimension
        for degree in range(height + 1):
            for sign in (0, 1):
                result = pool.zero((0, position + 1), degree)
                for left_degree in range(prior_height + 1):
                    right_degree = degree - left_degree
                    if 0 <= right_degree <= cell.dimension:
                        term = pool.times(prior[left_degree, sign],
                                          local[right_degree, sign ^ (left_degree & 1)])
                        result = pool.plus(result, term)
                current[degree, sign] = result
        prior, prior_height = current, height
    return prior


def verify_circuit_substitution(interval: Factor, counts: Counter[str]) -> dict[str, int]:
    maximum_source_pool = maximum_target_pool = maximum_cone = 0
    for source_count in range(1, 4):
        factors = (interval,) * source_count
        source = CircuitPool(factors)
        cells = closure(factors)
        records = []
        for cell in cells:
            for degree, row in enumerate(cell.rows):
                for sign, value in enumerate(row):
                    root = source.polynomial(value, (0, source_count), degree)
                    records.append((cell, degree, sign, root))
        roots = tuple(sorted({record[3] for record in records}))
        maximum_source_pool = max(maximum_source_pool, len(source.gates))
        source_size = len(source.gates)
        for target_count in range(5):
            for lengths in weak_compositions(target_count, source_count):
                target = CircuitPool((interval,) * target_count)
                replacements = {}
                columns = []
                boundaries = [0]
                for position, length in enumerate(lengths):
                    start = boundaries[-1]
                    end = start + length
                    boundaries.append(end)
                    states = [0] * length
                    edges = EMPTY
                    for offset in range(length):
                        states[offset] = 1
                        edges = add(edges, singleton(tuple(states)))
                        states[offset] = 2
                    local_columns = {0: singleton((0,) * length), 1: edges,
                                     2: singleton((2,) * length)}
                    columns.append(local_columns)
                    for basis, value in local_columns.items():
                        replacements[position, basis] = target.polynomial(
                            value, (start, end), interval.degrees[basis])
                mapped, cone_size = substitute_roots(source, roots, target,
                                                     tuple(boundaries), replacements)
                assert len(source.gates) == source_size
                values = target.sparse(tuple(mapped.values()))
                images = {cell: map_tensor_cell(cell, columns) for cell in cells}
                for cell, degree, sign, root in records:
                    assert values[mapped[root]] == images[cell].row(degree, sign)
                    counts['ordered_circuit_substitution_rows'] += 1
                maximum_target_pool = max(maximum_target_pool, len(target.gates))
                maximum_cone = max(maximum_cone, cone_size)
                counts['ordered_circuit_substitution_batches'] += 1

    source = CircuitPool((interval,))
    root = source.variable(0, 1)
    for target_count in (2, 3, 4):
        target = CircuitPool((interval,) * target_count)
        previous_count = len(source.factors)
        lengths = (1,) * (previous_count - 1) + (target_count - previous_count + 1,)
        boundaries = [0]
        replacements = {}
        for position, length in enumerate(lengths):
            start, end = boundaries[-1], boundaries[-1] + length
            boundaries.append(end)
            states = [0] * length
            edges = EMPTY
            for offset in range(length):
                states[offset] = 1
                edges = add(edges, singleton(tuple(states)))
                states[offset] = 2
            for basis, value in {0: singleton((0,) * length), 1: edges,
                                 2: singleton((2,) * length)}.items():
                replacements[position, basis] = target.polynomial(value, (start, end),
                                                                  interval.degrees[basis])
        mapped, _ = substitute_roots(source, (root,), target, tuple(boundaries), replacements)
        if previous_count == 1:
            assert mapped[root] == replacements[0, 1]
            counts['replacement_roots_reused_by_identity'] += 1
        root = mapped[root]
        source = target
    expected = EMPTY
    state = [0] * 4
    for position in range(4):
        state[position] = 1
        expected = add(expected, singleton(tuple(state)))
        state[position] = 2
    assert source.sparse((root,))[root] == expected
    counts['composed_substitution_stacks'] += 1
    return {'maximum_source_gate_count': maximum_source_pool,
            'maximum_target_gate_count': maximum_target_pool,
            'maximum_cloned_source_cone': maximum_cone}


def verify_circuit_operations(factors: tuple[Factor, ...], factor_cells: tuple[Cell, ...],
                              counts: Counter[str]) -> dict[str, int]:
    pool = CircuitPool(factors)
    total = tensor_cells(factor_cells)
    references = tensor_table_circuits(pool, factor_cells)
    candidates = [total] + [atom_tensor(factors, word) for word in product(
        *(range(len(factor.degrees)) for factor in factors))]
    records = []
    for cell in candidates:
        for degree, row in enumerate(cell.rows):
            for value in row:
                records.append((degree, value, pool.polynomial(value, (0, len(factors)), degree)))
    roots = tuple(sorted({root for _, _, root in records} | set(references.values())))
    sparse = pool.sparse(roots)
    scalar = pool.scalar(roots)
    for (degree, sign), root in references.items():
        assert sparse[root] == total.row(degree, sign)
        counts['tensor_convolution_circuit_rows'] += 1
    for degree, value, root in records:
        assert sparse[root] == value and scalar[root] == len(value)
    for sign in (0, 1):
        assignments = {}
        for position, (factor, factor_cell) in enumerate(zip(factors, factor_cells)):
            for basis, degree in enumerate(factor.degrees):
                matrix = [0, 0, 0, 0]
                for parity in (0, 1):
                    destination = parity ^ (degree & 1)
                    present = (basis,) in dict(factor_cell.row(degree, sign ^ parity))
                    matrix[2 * parity + destination] = int(present)
                assignments[position, basis] = tuple(matrix)
        matrices = pool.matrices(roots, assignments)
        for degree, value, root in records:
            reference_root = references[degree, sign]
            inner = matrices[root][degree & 1]
            expected_inner = len(set(dict(value)) & set(dict(total.row(degree, sign))))
            assert inner == expected_inner
            distance = scalar[root] + scalar[reference_root] - 2 * inner
            expected_distance = len(set(dict(value)) ^ set(dict(total.row(degree, sign))))
            assert distance == expected_distance
            assert (distance == 0) == (value == total.row(degree, sign))
            counts['ordered_circuit_operation_comparisons'] += 1

    basis, expected = total_separator(factors, factor_cells)
    source_root = references[total.dimension - 1, 0]
    target_root = references[total.dimension - 1, 1]
    selectors = pool.scalar((source_root, target_root),
                            lambda position, value: int(value == basis[position]))
    assert selectors[target_root] - selectors[source_root] == expected
    counts['ordered_circuit_operation_selectors'] += 1

    for root in references.values():
        live, flags = pool.live_gates((root,))
        if flags[root]:
            continue
        all_values = pool.sparse(tuple(live))
        maximum = len(all_values[root])
        assert all(len(value) <= maximum for value in all_values.values())
        assert all(coefficient == 1 for value in all_values.values() for _, coefficient in value)
        counts['sparse_live_cone_bounds'] += 1

    last = len(factors)
    initial = pool.one(last)
    huge = pool.plus(initial, initial)
    huge_internal = {huge}
    for _ in range(32):
        huge = pool.times(huge, huge)
        huge_internal.add(huge)
    dead = pool.times(pool.zero((last, last), 0), huge)
    root = references[total.dimension, 0]
    guarded = pool.plus(root, pool.times(root, dead))
    live, _ = pool.live_gates((guarded,))
    assert not (live & huge_internal)
    assert pool.sparse((guarded,))[guarded] == sparse[root]
    assert pool.scalar((guarded,))[guarded] == scalar[root]
    counts['exponential_dead_subcircuits_pruned'] += 1
    return {'operation_check_gate_count': len(pool.gates),
            'dead_repeated_squaring_depth': 32}


def verify_equal_top_counterexample(factor: Factor, whiskered: Cell, counts: Counter[str]):
    bare = atom_factor(factor, 2)
    assert bare.dimension == whiskered.dimension == 2
    assert bare.row(2, 0) == whiskered.row(2, 0)
    assert bare != whiskered
    assert bare.row(0, 1) != whiskered.row(0, 1)
    pool = CircuitPool((factor,))
    bare_root = pool.polynomial(bare.row(2, 0), (0, 1), 2)
    whiskered_root = pool.polynomial(whiskered.row(2, 0), (0, 1), 2)
    assert pool.sparse((bare_root, whiskered_root))[bare_root] == bare.row(2, 0)
    assert bare_root == whiskered_root
    counts['equal_top_unequal_table_counterexamples'] += 1
    return {'equal_top_basis_index': 2,
            'bare_target_degree_zero_basis': bare.row(0, 1)[0][0][0],
            'whiskered_target_degree_zero_basis': whiskered.row(0, 1)[0][0][0],
            'parallel': False,
            'meaning': 'A common top row does not determine unknown lower boundaries.'}


def verify_fixed_template_stack(interval: Factor, counts: Counter[str]):
    template = CircuitPool((interval,))
    roots = {
        basis: template.plus(template.variable(0, basis),
                             template.zero((0, 1), degree))
        for basis, degree in enumerate(interval.degrees)
    }
    template_size = len(template.gates)
    target = CircuitPool((interval,))
    replacements = {(0, basis): target.variable(0, basis)
                    for basis in range(len(interval.degrees))}
    initial_size = len(target.gates)
    frames = 512
    maximum_added = 0
    for _ in range(frames):
        before = len(target.gates)
        mapped, cone_size = substitute_roots(
            template, tuple(roots.values()), target, (0, 1), replacements)
        replacements = {(0, basis): mapped[root] for basis, root in roots.items()}
        added = len(target.gates) - before
        assert added <= cone_size <= template_size
        maximum_added = max(maximum_added, added)
        assert len(template.gates) == template_size
    assert len(target.gates) - initial_size <= frames * template_size
    evaluated = target.sparse(tuple(replacements.values()))
    for (_, basis), root in replacements.items():
        assert evaluated[root] == singleton((basis,))
    counts['fixed_template_stack_frames'] += frames
    counts['fixed_template_stack_additive_bounds'] += 1
    return {
        'frames': frames,
        'immutable_template_gates': template_size,
        'final_target_gates': len(target.gates),
        'maximum_gates_added_per_frame': maximum_added
    }


def verify_parallel_operation_counterexample(counts: Counter[str]):
    factor = Factor.globular_ordinal((0, 1, 2, 3, 2, 1, 0, 1, 0))
    negative, positive = atom_factor(factor, 2), atom_factor(factor, 4)
    total = compose(atom_factor(factor, 3), atom_factor(factor, 7), 0)
    assert total is not None
    for value in (negative, positive, total):
        validate((factor,), value)
    for sign in (0, 1):
        assert negative.face(1, sign) == positive.face(1, sign)
    assert negative != positive
    pool = CircuitPool((factor,))
    mismatches = []
    for face_sign, candidate in enumerate((negative, positive)):
        reference = total.face(2, face_sign)
        assert candidate.row(2, 0) == reference.row(2, 0)
        assert candidate != reference
        for degree in range(3):
            for row_sign in (0, 1):
                selected_sign = face_sign if degree == 2 else row_sign
                assignments = {}
                for basis, basis_degree in enumerate(factor.degrees):
                    entries = [0, 0, 0, 0]
                    for parity in (0, 1):
                        present = (basis,) in dict(total.row(
                            basis_degree, selected_sign ^ parity))
                        destination = parity ^ (basis_degree & 1)
                        entries[2 * parity + destination] = int(present)
                    assignments[0, basis] = tuple(entries)
                row = candidate.row(degree, row_sign)
                root = pool.polynomial(row, (0, 1), degree)
                reference_row = reference.row(degree, row_sign)
                inner = pool.matrices((root,), assignments)[root][degree & 1]
                distance = pool.scalar((root,))[root] + len(reference_row) - 2 * inner
                assert distance == len(set(dict(row)) ^ set(dict(reference_row)))
                if distance:
                    mismatches.append([face_sign, degree, row_sign, distance])
                counts['parallel_query_operation_row_checks'] += 1
    assert mismatches and all(item[1] < 2 for item in mismatches)
    counts['parallel_query_top_only_false_positives'] += 1
    return {
        'candidate_endpoints_parallel': True,
        'candidate_endpoints_distinct': True,
        'both_operation_top_comparisons_match': True,
        'operation_clause': False,
        'coherence_clause': False,
        'lower_row_mismatches': mismatches,
        'context': 'Suspension of a 3-globe followed by a 1-cell.'
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-cube-dimension', type=int, default=6)
    parser.add_argument('--output', type=Path)
    arguments = parser.parse_args()
    assert 0 <= arguments.max_cube_dimension <= 8
    counts: Counter[str] = Counter()
    closure_sizes = {}
    interval = Factor.globe(1)

    for dimension in range(arguments.max_cube_dimension + 1):
        factors = (interval,) * dimension
        for word in product(range(3), repeat=dimension):
            verify_cell(factors, atom_tensor(factors, word), counts)
        if dimension <= 3:
            cells = closure(factors)
            closure_sizes[str(dimension)] = len(cells)
            for cell in cells:
                verify_cell(factors, cell, counts)
        if 2 <= dimension <= 6:
            for order in permutations(range(dimension)):
                states = [0] * dimension
                edges = EMPTY
                for position in order:
                    states[position] = 1
                    edges = add(edges, singleton(tuple(states)))
                    states[position] = 2
                path = Cell(((singleton((0,) * dimension), singleton((2,) * dimension)),
                             (edges, edges)))
                verify_cell(factors, path, counts)

    mixed = (Factor.globe(2), Factor.globe(1), Factor.globe(2))
    for word in product(*(range(len(factor.degrees)) for factor in mixed)):
        verify_cell(mixed, atom_tensor(mixed, word), counts)

    path_factor = Factor.globular_ordinal((0, 1, 0, 1, 0))
    path_cell = Cell(((singleton((0,)), singleton((4,))),
                     (add(singleton((1,)), singleton((3,))),
                      add(singleton((1,)), singleton((3,))))))
    whisker_factor = Factor.globular_ordinal((0, 1, 2, 1, 0, 1, 0))
    whisker_cell = Cell(((singleton((0,)), singleton((6,))),
                        (add(singleton((1,)), singleton((5,))),
                         add(singleton((3,)), singleton((5,)))),
                        (singleton((2,)), singleton((2,)))))
    point = Factor.globe(0)
    factors = (point, path_factor, whisker_factor, interval, point)
    factor_cells = (atom_factor(point, 0), path_cell, whisker_cell,
                    atom_factor(interval, 1), atom_factor(point, 0))
    for factor, cell in zip(factors, factor_cells):
        validate((factor,), cell)
    total = tensor_cells(factor_cells)
    verify_cell(factors, total, counts)
    for retained in retained_sets(len(factors), len(factors)):
        assert project_cell(factors, retained, total) == tensor_cells(
            tuple(factor_cells[index] for index in retained))
        counts['total_projection_identities'] += 1
    basis, expected = total_separator(factors, factor_cells)
    lower = total.dimension - 1
    source_value = dict(total.row(lower, 0)).get(basis, 0)
    target_value = dict(total.row(lower, 1)).get(basis, 0)
    assert source_value != target_value
    assert target_value - source_value == expected
    counts['operation_separators'] += 1
    verify_substitution_projections(interval, counts)
    verify_operation_matrices(factors, factor_cells, counts)
    circuit_statistics = verify_circuit_substitution(interval, counts)
    circuit_statistics.update(verify_circuit_operations(factors, factor_cells, counts))
    equal_top_counterexample = verify_equal_top_counterexample(whisker_factor, whisker_cell, counts)
    fixed_template_stack = verify_fixed_template_stack(interval, counts)
    parallel_query_counterexample = verify_parallel_operation_counterexample(counts)

    report = {
        'status': 'all exact assertions passed',
        'max_cube_dimension': arguments.max_cube_dimension,
        'cube_composition_closure_sizes': closure_sizes,
        'counts': dict(sorted(counts.items())),
        'ordered_circuit_statistics': circuit_statistics,
        'equal_top_counterexample': equal_top_counterexample,
        'fixed_template_stack': fixed_template_stack,
        'parallel_operation_query_counterexample': parallel_query_counterexample,
        'separator_basis': basis,
        'separator_target_minus_source': expected,
        'scope': 'Finite exact checks; mathematical proofs are in gray-side-condition-shared-cost-resolution.md.'
    }
    output = json.dumps(report, indent=2, sort_keys=True) + '\n'
    if arguments.output is not None:
        arguments.output.write_text(output, encoding='utf-8')
    print(output, end='')


if __name__ == '__main__':
    main()
