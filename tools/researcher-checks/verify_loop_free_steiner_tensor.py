#!/usr/bin/env python3
"""Exact verification of the minimum loop-free Steiner tensor counterexample.

Run with Python 3. The script uses only the Python standard library and prints
one JSON certificate. It implements free based augmented directed complexes,
their atoms, tensor differential, and loop-freeness relations directly.

The exhaustive 2-cell reachability calculation has a proved finite bound.
Every 1-cell is a directed path in the acyclic nine-vertex product graph.
Projecting a nonnegative 2-chain onto either factor shows that the sum of
coefficients of the copies of A in that coordinate is zero or one: its
boundary is a multiple of c+d-a-b, while the difference of two projected
paths has each coefficient between -1 and 1. Therefore there are four
choices in each coordinate: no A, or one A at one of three vertices.

Let r(x)=0, r(y)=1, r(z)=2. The linear cochain phi with
phi(e tensor v)=r(v) and phi(v tensor e)=0 has value zero on the boundary
of every A-copy and value -1 on the boundary of each square. Consequently
the sum of the square coefficients equals phi(source)-phi(target). A path
has at most two horizontal edges, and each vertical rank varies by at
most two, so at most four squares can occur. Enumerating multisets of
zero through four of the sixteen squares, and the sixteen choices of
A-copies, checks exactly 16*binomial(20,4)=77520 positive 2-chains. No
arbitrary search cutoff is used. Matching their boundaries against all
parallel paths decides exactly whether a 2-cell of nu(K tensor K) exists.

The script also checks odd-dual signs and globe tensors in dimensions
zero through four. These finite checks are not substitutes for the
universal closure and minimum-size proofs in the accompanying report.
"""

from collections import defaultdict, deque
from itertools import combinations_with_replacement, product
from math import comb
import json


def add_chains(*chains):
    result = defaultdict(int)
    for chain in chains:
        for basis, coefficient in chain.items():
            result[basis] += coefficient
    return {basis: value for basis, value in result.items() if value}


def negative(chain):
    return {basis: -value for basis, value in chain.items()}


def find_cycle(relation):
    visited = set()
    active = set()
    stack = []

    def visit(basis):
        if basis in active:
            return stack[stack.index(basis):] + [basis]
        if basis in visited:
            return None
        visited.add(basis)
        active.add(basis)
        stack.append(basis)
        for successor in relation[basis]:
            found = visit(successor)
            if found is not None:
                return found
        stack.pop()
        active.remove(basis)
        return None

    for basis in relation:
        found = visit(basis)
        if found is not None:
            return found
    return None


def topological_order(relation):
    incoming = {basis: 0 for basis in relation}
    for successors in relation.values():
        for successor in successors:
            incoming[successor] += 1
    ready = deque(basis for basis in relation if incoming[basis] == 0)
    answer = []
    while ready:
        basis = ready.popleft()
        answer.append(basis)
        for successor in relation[basis]:
            incoming[successor] -= 1
            if incoming[successor] == 0:
                ready.append(successor)
    assert len(answer) == len(relation)
    return answer


class Complex:
    """Finite based ADC; every basis vertex has augmentation one."""

    def __init__(self, dimensions, differential):
        self.dimensions = dict(dimensions)
        self.differential = {
            basis: dict(differential.get(basis, {}))
            for basis in self.dimensions
        }
        self.maximum_dimension = max(self.dimensions.values(), default=-1)
        for basis, dimension in self.dimensions.items():
            assert isinstance(dimension, int) and dimension >= 0
            for face, coefficient in self.differential[basis].items():
                assert isinstance(coefficient, int) and coefficient != 0
                assert self.dimensions[face] == dimension - 1
            if dimension == 0:
                assert not self.differential[basis]
            if dimension == 1:
                assert sum(self.differential[basis].values()) == 0
            assert self.boundary(self.differential[basis]) == {}

        self.atoms = {}
        for basis, dimension in self.dimensions.items():
            faces = [None] * (dimension + 1)
            minus = plus = {basis: 1}
            faces[dimension] = (minus, plus)
            for level in range(dimension - 1, -1, -1):
                minus_boundary = self.boundary(minus)
                plus_boundary = self.boundary(plus)
                assert minus_boundary == plus_boundary
                minus = {
                    face: -coefficient
                    for face, coefficient in minus_boundary.items()
                    if coefficient < 0
                }
                plus = {
                    face: coefficient
                    for face, coefficient in plus_boundary.items()
                    if coefficient > 0
                }
                assert not (minus.keys() & plus.keys())
                faces[level] = (minus, plus)
            self.atoms[basis] = faces

    def boundary(self, chain):
        result = defaultdict(int)
        for basis, coefficient in chain.items():
            for face, incidence in self.differential[basis].items():
                result[face] += coefficient * incidence
        return {basis: value for basis, value in result.items() if value}

    def face(self, basis, level, sign):
        if level > self.dimensions[basis]:
            return {}
        return self.atoms[basis][level][0 if sign == -1 else 1]

    def is_unital(self):
        return all(
            sum(face.values()) == 1
            for faces in self.atoms.values()
            for face in faces[0]
        )

    def loop_relation(self, level):
        labels = [
            basis for basis, dimension in self.dimensions.items()
            if dimension > level
        ]
        return {
            first: [
                second for second in labels
                if self.face(first, level, 1).keys()
                & self.face(second, level, -1).keys()
            ]
            for first in labels
        }

    def loop_cycles(self):
        answer = {}
        for level in range(self.maximum_dimension):
            cycle = find_cycle(self.loop_relation(level))
            if cycle is not None:
                answer[level] = cycle
        return answer

    def is_loop_free(self):
        return not self.loop_cycles()

    def strong_relation(self):
        relation = {basis: [] for basis in self.dimensions}
        for basis, differential in self.differential.items():
            for face, coefficient in differential.items():
                if coefficient > 0:
                    relation[basis].append(face)
                else:
                    relation[face].append(basis)
        return relation

    def is_strong(self):
        return find_cycle(self.strong_relation()) is None

    def tensor(self, other):
        dimensions = {
            (first, second): p + q
            for first, p in self.dimensions.items()
            for second, q in other.dimensions.items()
        }
        differential = {}
        for first, p in self.dimensions.items():
            for second in other.dimensions:
                horizontal = {
                    (face, second): coefficient
                    for face, coefficient in self.differential[first].items()
                }
                vertical = {
                    (first, face): (-1) ** p * coefficient
                    for face, coefficient in other.differential[second].items()
                }
                differential[(first, second)] = add_chains(horizontal, vertical)
        return Complex(dimensions, differential)

    def odd_dual(self):
        return Complex(self.dimensions, {
            basis: {
                face: (-1) ** self.dimensions[basis] * coefficient
                for face, coefficient in boundary.items()
            }
            for basis, boundary in self.differential.items()
        })

    def counts(self):
        return [
            sum(dimension == level for dimension in self.dimensions.values())
            for level in range(self.maximum_dimension + 1)
        ]


def globe(dimension):
    dimensions = {}
    differential = {}
    for level in range(dimension):
        for sign in ('-', '+'):
            basis = 'g{}{}'.format(level, sign)
            dimensions[basis] = level
            if level > 0:
                differential[basis] = {
                    'g{}+'.format(level - 1): 1,
                    'g{}-'.format(level - 1): -1,
                }
    top = 'g{}'.format(dimension)
    dimensions[top] = dimension
    if dimension > 0:
        differential[top] = {
            'g{}+'.format(dimension - 1): 1,
            'g{}-'.format(dimension - 1): -1,
        }
    return Complex(dimensions, differential)


def verify_tensor_atoms(first, second, tensor):
    for a, p in first.dimensions.items():
        for b, q in second.dimensions.items():
            for level in range(p + q + 1):
                for sign in (-1, 1):
                    result = defaultdict(int)
                    for i in range(level + 1):
                        for x, x_coefficient in first.face(a, i, sign).items():
                            for y, y_coefficient in second.face(
                                b, level - i, (-1) ** i * sign
                            ).items():
                                result[(x, y)] += x_coefficient * y_coefficient
                    assert dict(result) == tensor.face((a, b), level, sign)


def verify_odd_dual(complex_):
    dual = complex_.odd_dual()
    assert dual.odd_dual().differential == complex_.differential
    assert dual.is_unital() == complex_.is_unital()
    for basis, dimension in complex_.dimensions.items():
        for level in range(dimension):
            for sign in (-1, 1):
                assert dual.face(basis, level, sign) == complex_.face(
                    basis, level, (-1) ** (level + 1) * sign
                )
    for level in range(complex_.maximum_dimension):
        old_relation = complex_.loop_relation(level)
        new_relation = dual.loop_relation(level)
        old_pairs = {
            (a, b) for a, successors in old_relation.items() for b in successors
        }
        new_pairs = {
            (a, b) for a, successors in new_relation.items() for b in successors
        }
        expected = (
            old_pairs if (level + 1) % 2 == 0
            else {(b, a) for a, b in old_pairs}
        )
        assert new_pairs == expected
    assert dual.is_loop_free() == complex_.is_loop_free()
    return dual


def verify_dual_transposition(first, second, tensor):
    dual_tensor = tensor.odd_dual()
    reversed_tensor = second.odd_dual().tensor(first.odd_dual())
    for (a, b), dimension in dual_tensor.dimensions.items():
        assert reversed_tensor.dimensions[(b, a)] == dimension
        transposed_boundary = {
            (y, x): coefficient
            for (x, y), coefficient in dual_tensor.differential[(a, b)].items()
        }
        assert transposed_boundary == reversed_tensor.differential[(b, a)]


def chain_json(chain):
    return [
        {'basis': basis, 'coefficient': coefficient}
        for basis, coefficient in chain.items()
    ]


def certify_cycle(complex_, level, cycle):
    assert cycle[0] == cycle[-1]
    witnesses = []
    for first, second in zip(cycle, cycle[1:]):
        assert complex_.dimensions[first] > level
        assert complex_.dimensions[second] > level
        common = sorted(
            complex_.face(first, level, 1).keys()
            & complex_.face(second, level, -1).keys()
        )
        assert common
        witnesses.append({
            'from': first,
            'to': second,
            'common_basis_elements': common,
        })
    return {'level': level, 'cycle': cycle, 'witnesses': witnesses}


def exact_reachability(tensor, source_path, target_path, extra_chain):
    vertices = ('x', 'y', 'z')
    edges = ('a', 'b', 'c', 'd')
    ends = {
        'a': ('x', 'y'), 'c': ('x', 'y'),
        'b': ('y', 'z'), 'd': ('y', 'z'),
    }
    rank = {'x': 0, 'y': 1, 'z': 2}
    product_vertices = tuple(product(vertices, repeat=2))
    product_edges = (
        tuple((e, v) for e in edges for v in vertices)
        + tuple((v, e) for v in vertices for e in edges)
    )
    index = {edge: i for i, edge in enumerate(product_edges)}

    def endpoints(edge):
        a, b = edge
        if a in ends:
            return (ends[a][0], b), (ends[a][1], b)
        return (a, ends[b][0]), (a, ends[b][1])

    def vector(path):
        answer = [0] * len(product_edges)
        for edge in path:
            answer[index[edge]] += 1
        return tuple(answer)

    def difference(first, second):
        return tuple(a - b for a, b in zip(first, second))

    def plus(first, second):
        return tuple(a + b for a, b in zip(first, second))

    outgoing = defaultdict(list)
    for edge in product_edges:
        start, end = endpoints(edge)
        assert tensor.differential[edge] == {end: 1, start: -1}
        assert sum(rank[v] for v in end) == sum(rank[v] for v in start) + 1
        outgoing[start].append(edge)

    paths = defaultdict(list)

    def extend(start, here, path):
        paths[(start, here)].append(path)
        for edge in outgoing[here]:
            extend(start, endpoints(edge)[1], path + (edge,))

    for vertex in product_vertices:
        extend(vertex, vertex, ())

    # Independently stated strict Gray rules, then checked against the ADC.
    rules = []
    for vertex in vertices:
        rules.append((
            ('A', vertex), (('a', vertex), ('b', vertex)),
            (('c', vertex), ('d', vertex)),
        ))
        rules.append((
            (vertex, 'A'), ((vertex, 'a'), (vertex, 'b')),
            ((vertex, 'c'), (vertex, 'd')),
        ))
    for e, f in product(edges, repeat=2):
        se, te = ends[e]
        sf, tf = ends[f]
        rules.append(((e, f), ((se, f), (e, tf)), ((e, sf), (te, f))))

    boundaries = {}
    strict_weight_increases = {}

    def weight(edge):
        a, b = edge
        if a in ends:
            return int(a in ('c', 'd')) - rank[b]
        return int(b in ('c', 'd'))

    for name, left, right in rules:
        boundary_vector = difference(vector(right), vector(left))
        boundary_chain = {
            edge: coefficient
            for edge, coefficient in zip(product_edges, boundary_vector)
            if coefficient
        }
        assert boundary_chain == tensor.differential[name]
        assert dict.fromkeys(left, 1) == tensor.face(name, 1, -1)
        assert dict.fromkeys(right, 1) == tensor.face(name, 1, 1)
        boundaries[name] = boundary_vector
        increase = sum(weight(edge) * coefficient
                       for edge, coefficient in boundary_chain.items())
        assert increase == (2 if 'A' in name else 1)
        strict_weight_increases[name] = increase

    def one_steps(path):
        for name, left, right in rules:
            for i in range(len(path) - len(left) + 1):
                if path[i:i + len(left)] == left:
                    yield path[:i] + right + path[i + len(left):]

    strict_pairs = set()
    reachable_from_source = None
    for boundary, group in paths.items():
        group_set = set(group)
        for source in group:
            seen = {source}
            todo = deque([source])
            while todo:
                for target in one_steps(todo.popleft()):
                    assert target in group_set
                    if target not in seen:
                        seen.add(target)
                        todo.append(target)
            strict_pairs.update((boundary, source, target) for target in seen)
            if source == source_path:
                reachable_from_source = seen

    zero = (0,) * len(product_edges)
    horizontal = [zero] + [boundaries[('A', v)] for v in vertices]
    vertical = [zero] + [boundaries[(v, 'A')] for v in vertices]
    squares = [boundaries[(e, f)] for e, f in product(edges, repeat=2)]
    possible_boundaries = set()
    chains_checked = 0
    for number_of_squares in range(5):
        for multiset in combinations_with_replacement(range(16), number_of_squares):
            boundary = zero
            for square in multiset:
                boundary = plus(boundary, squares[square])
            for horizontal_a, vertical_a in product(horizontal, vertical):
                possible_boundaries.add(plus(plus(boundary, horizontal_a), vertical_a))
                chains_checked += 1
    assert chains_checked == 16 * comb(20, 4) == 77520

    chain_pairs = set()
    for boundary, group in paths.items():
        for source, target in product(group, repeat=2):
            if difference(vector(target), vector(source)) in possible_boundaries:
                chain_pairs.add((boundary, source, target))

    endpoint_pair = (('x', 'x'), ('z', 'z'))
    witness = (endpoint_pair, source_path, target_path)
    extra_pairs = chain_pairs - strict_pairs
    assert strict_pairs < chain_pairs
    assert extra_pairs == {witness}
    assert target_path not in reachable_from_source
    assert len(reachable_from_source) == 12
    assert len(paths[endpoint_pair]) == 96
    assert sum(map(len, paths.values())) == 281
    assert sum(len(group) ** 2 for group in paths.values()) == 11929
    assert len(strict_pairs) == 794
    assert len(chain_pairs) == 795
    assert sum(boundary == endpoint_pair for boundary, _, _ in strict_pairs) == 451
    assert sum(boundary == endpoint_pair for boundary, _, _ in chain_pairs) == 452

    expected_boundary = zero
    for basis, coefficient in extra_chain.items():
        assert coefficient == 1
        expected_boundary = plus(expected_boundary, boundaries[basis])
    assert expected_boundary == difference(vector(target_path), vector(source_path))

    return {
        'product_vertices': len(product_vertices),
        'generating_edges': len(product_edges),
        'paths_including_identities': sum(map(len, paths.values())),
        'parallel_path_pairs': sum(len(group) ** 2 for group in paths.values()),
        'generating_2_cells': len(rules),
        'complete_positive_2_chain_bound': {
            'horizontal_A_copies_at_most': 1,
            'vertical_A_copies_at_most': 1,
            'square_coefficient_sum_at_most': 4,
            'nonnegative_2_chains_checked': chains_checked,
        },
        'strict_2_reachability_pairs': len(strict_pairs),
        'chain_2_reachability_pairs': len(chain_pairs),
        'additional_chain_2_reachability_pairs': len(extra_pairs),
        'sole_additional_pair': {'source': source_path, 'target': target_path},
        'paths_from_xx_to_zz': len(paths[endpoint_pair]),
        'strict_pairs_from_xx_to_zz': 451,
        'chain_pairs_from_xx_to_zz': 452,
        'paths_reachable_from_witness_source': len(reachable_from_source),
        'witness_strictly_reachable': False,
        'witness_chain_reachable': True,
        'linear_1_cochain_increases': {
            'on_each_A_copy_boundary': 2,
            'on_each_square_boundary': 1,
        },
    }


def main():
    factor = Complex(
        {'x': 0, 'y': 0, 'z': 0, 'a': 1, 'b': 1, 'c': 1, 'd': 1, 'A': 2},
        {
            'a': {'y': 1, 'x': -1},
            'b': {'z': 1, 'y': -1},
            'c': {'y': 1, 'x': -1},
            'd': {'z': 1, 'y': -1},
            'A': {'c': 1, 'd': 1, 'a': -1, 'b': -1},
        },
    )
    assert factor.is_unital() and factor.is_loop_free()
    strong_cycle = ['y', 'b', 'A', 'c', 'y']
    strong_relation = factor.strong_relation()
    for first, second in zip(strong_cycle, strong_cycle[1:]):
        assert second in strong_relation[first]
    assert not factor.is_strong()

    tensor = factor.tensor(factor)
    assert tensor.is_unital()
    assert not tensor.is_loop_free()
    assert tensor.counts() == [9, 24, 22, 8, 1]
    verify_tensor_atoms(factor, factor, tensor)
    level_1 = [('y', 'A'), ('b', 'd'), ('A', 'y'), ('c', 'a'), ('y', 'A')]
    level_2 = [('b', 'A'), ('A', 'a'), ('A', 'd'), ('c', 'A'), ('b', 'A')]
    cycle_certificates = [
        certify_cycle(tensor, 1, level_1),
        certify_cycle(tensor, 2, level_2),
    ]
    assert all(tensor.dimensions[basis] == 2 for basis in level_1)

    source_path = (('x', 'a'), ('a', 'y'), ('y', 'b'), ('b', 'z'))
    target_path = (('c', 'x'), ('y', 'c'), ('d', 'y'), ('z', 'd'))
    source_chain = dict.fromkeys(source_path, 1)
    target_chain = dict.fromkeys(target_path, 1)
    extra_chain = {('y', 'A'): 1, ('b', 'd'): 1, ('A', 'y'): 1, ('c', 'a'): 1}
    assert tensor.boundary(extra_chain) == add_chains(target_chain, negative(source_chain))
    endpoint_boundary = {('z', 'z'): 1, ('x', 'x'): -1}
    assert tensor.boundary(source_chain) == endpoint_boundary
    assert tensor.boundary(target_chain) == endpoint_boundary
    assert all(coefficient > 0 for coefficient in extra_chain.values())

    verify_odd_dual(factor)
    verify_odd_dual(tensor)
    verify_dual_transposition(factor, factor, tensor)
    globe_checks = []
    for dimension in range(5):
        globe_complex = globe(dimension)
        assert globe_complex.is_unital() and globe_complex.is_strong()
        assert verify_odd_dual(globe_complex).is_strong()
        right_tensor = factor.tensor(globe_complex)
        left_tensor = globe_complex.tensor(factor)
        assert right_tensor.is_unital() and right_tensor.is_loop_free()
        assert left_tensor.is_unital() and left_tensor.is_loop_free()
        verify_tensor_atoms(factor, globe_complex, right_tensor)
        verify_tensor_atoms(globe_complex, factor, left_tensor)
        verify_dual_transposition(factor, globe_complex, right_tensor)
        verify_dual_transposition(globe_complex, factor, left_tensor)
        globe_checks.append({
            'dimension': dimension,
            'globe_basis_size': len(globe_complex.dimensions),
            'globe_and_odd_dual_strong': True,
            'right_tensor_unital_and_loop_free': True,
            'left_tensor_unital_and_loop_free': True,
            'both_tensor_atom_formulas_verified': True,
            'both_odd_dual_transpositions_verified': True,
        })

    reachability = exact_reachability(tensor, source_path, target_path, extra_chain)
    answer = {
        'all_assertions_passed': True,
        'arithmetic': 'exact integers; Python standard library only',
        'factor': {
            'basis_by_degree': [
                [basis for basis, degree in factor.dimensions.items() if degree == level]
                for level in range(3)
            ],
            'basis_counts': factor.counts(),
            'differentials': {
                basis: chain_json(boundary)
                for basis, boundary in factor.differential.items()
            },
            'vertex_augmentation': 1,
            'd_squared_zero_and_augmentation_axioms_verified': True,
            'unital': True,
            'loop_free': True,
            'loop_free_orders': {
                level: topological_order(factor.loop_relation(level))
                for level in range(factor.maximum_dimension)
            },
            'strongly_loop_free': False,
            'strong_incidence_cycle': strong_cycle,
        },
        'tensor': {
            'basis_counts': tensor.counts(),
            'basis_size': len(tensor.dimensions),
            'd_squared_zero_and_augmentation_axioms_verified': True,
            'unital': True,
            'loop_free': False,
            'tensor_atom_formula_verified': True,
            'cycles': cycle_certificates,
            'forest_T1_cycle': level_1,
        },
        'extra_2_cell_table': {
            'source_0': ('x', 'x'),
            'target_0': ('z', 'z'),
            'source_1_path': source_path,
            'target_1_path': target_path,
            'source_1_chain': chain_json(source_chain),
            'target_1_chain': chain_json(target_chain),
            'equal_source_and_target_2_chain': chain_json(extra_chain),
            'all_nu_table_equations_verified': True,
        },
        'exact_2_cell_reachability': reachability,
        'parity_checks': {
            'factor_and_square_odd_dual_atom_formulas_verified': True,
            'factor_and_square_odd_dual_loop_relations_verified': True,
            'odd_dual_is_an_involution': True,
            'square_odd_dual_transposition_verified': True,
            'globe_checks': globe_checks,
        },
        'minimum_size_proof': (
            'The universal proof that both factors need at least eight basis '
            'elements is in the accompanying report; it is not inferred '
            'from the finite sanity checks.'
        ),
    }
    print(json.dumps(answer, indent=2))


if __name__ == '__main__':
    main()
