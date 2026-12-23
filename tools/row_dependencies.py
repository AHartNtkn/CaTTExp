#!/usr/bin/env python3
"""What the derived rows of the literature list rest on.

The data below say, for each shared lemma and for each derived row of
notes/wanted-results-literature-compared.md, which rules and which shared
lemmas the written proof uses directly. This script closes them under "uses",
and writes the tables of notes/what-the-rows-rest-on.md between its markers.

    python3 tools/row_dependencies.py           # check, and print the ranking
    python3 tools/row_dependencies.py --write   # also rewrite the tables in the note
    python3 tools/row_dependencies.py --check   # fail if the tables in the note are out of date

The data are read off the proofs by hand. "Uses" is about the proof we have.
"""
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
NOTE = ROOT / 'notes/what-the-rows-rest-on.md'
LIST = ROOT / 'notes/wanted-results-literature-compared.md'

# Rules, in the order of the sheet: code -> (name shown, number of the assumption)
RULES = {
    'coh': ('(coh′)', 1), 'cohb': ('(coh-β)', 2), 'eqv': ('(eqv)', 3),
    'first': ('first', 4), 'arr0': ('arrow₀', 4), 'arr1': ('arrow₊', 4),
    'last': ('last', 5), 'nat': ('(nat)', 6), 'natb': ('(nat-β)', 7),
    'A1': ('prod₀', 8), 'C1': ('prod₂', 8), 'img': ('(img)', 9),
    # (cubes) is derived from (fill). Most rows use (fill) only through it.
    'fill': ('(fill)', 10), 'cubes': ('(cubes)', 10), 'D=': ('D≡', 11), 'D>': ('D→', 11),
}
ASSUMPTIONS = ['(coh′)', '(coh-β)', '(eqv)', 'First structures, with (arrow)', 'Last structures',
               '(nat)', '(nat-β)', '(prod)', '(img)', '(fill)', '(effective)']


def with_statement(rules):
    """Rules that are needed to state the given ones, or are part of them."""
    r = set(rules) | {'coh'}
    if r & {'D=', 'D>'}:
        r |= {'A1', 'first', 'last', 'arr0', 'eqv'}
    if r & {'img', 'fill', 'cubes', 'arr1', 'C1'}:
        r |= {'first', 'last', 'arr0', 'eqv'}
    if r & {'first', 'last', 'arr0'}:
        r |= {'nat', 'natb', 'cohb'}
    if 'eqv' in r:
        r |= {'cohb'}
    return r


# Shared lemmas: id -> (short name, place, rules used directly, lemmas used directly)
LEMMAS = {
    'ind': ('Induction along ≡', '`invertible-cells-by-coherence.md` §4', 'coh cohb', ''),
    'prop': ('Inverse data are a property', '`invertible-cells-by-coherence.md` §§3, 4, Lemmas E, E⁺', 'eqv', 'ind'),
    'induct': ('Induction on a first structure', '`standard-results-written-out.md` §6, Theorem 9', 'first last', ''),
    'limarr': ('Arrows into a limit, (lift→), and (tensor)', 'sheet §11', 'arr0 arr1 last', 'ind'),
    'mixed': ('A groupoid on the left has invertible mixed cells', '`groupoid-on-the-left.md`, Theorem C′, first part', 'last', 'ind'),
    'grpdL': ('For a groupoid K, K ⊗ W is K × W', '`groupoid-on-the-left.md`, Theorem C′, second part', 'C1', 'mixed'),
    'grpdR': ('A groupoid on the right does; lax cells into an n-category', '`groupoid-on-the-right.md`, Theorem C, Propositions D, D1', 'C1', 'coll desc grpdL'),
    'fib': ('Commas, free families, base changes and composites are fibrations', '`fibrations-from-cells.md` §3', 'last arr0', 'limarr'),
    'yon': ('Yoneda for families', '`fibrations-from-cells.md` §5', 'last', 'fib limarr'),
    'core': ('Core(Y) is a groupoid', '`signature-places.md` §3; sheet §11, (core-grpd)', 'last eqv D> arr1', 'fib prop mixed'),
    'univ': ('A family over a pushout is the pushout of its restrictions', '`universality-from-last-structures.md`', 'last first arr0', 'limarr fib'),
    'desc': ('Gluing families and their maps at ≡, over a groupoid or a coproduct', '`wanted-rows-by-the-single-rule.md` §§1, 2', 'D= A1', 'univ'),
    'descl': ('Gluing families and their maps at →, and at ≡ over any base', 'sheet §11, (DESC), (DESC-maps), (universal), (C2)', 'D>', 'desc fib limarr test lan'),
    'grpdcol': ('Colimits of groupoids at ≡, and ℕ, are groupoids', '`groupoids-without-directed-descent.md` §§1 to 4', 'last', 'desc fib'),
    'stage': ('A first structure in stages over ℕ', '`descent-and-what-it-gives.md` §3.1, Lemma S; `recursive-families-and-sequential-colimits.md` §1', 'first', 'induct desc'),
    'gen': ('Fully faithful, and every object lifts: an equivalence', '`wanted-results.md` §2, Proposition 1; `cubes-in-place-of-disks.md` §3, Proposition 2', 'cubes', 'core desc grpdL'),
    'pw': ('A transformation is invertible if its components are', '`wanted-results.md` §2, Proposition 2', '', 'gen'),
    'test': ('Equivalences of families, and full faithfulness, are tested on objects', '`equivalences-without-directed-descent.md` §§1, 2; `wanted-rows-derivations.md` §2', 'C1 img', 'gen fib limarr grpdL desc'),
    'fullimg': ('Full subcategories', '`full-by-image.md` §§3, 4', 'img', 'gen'),
    'adjpt': ('An adjoint from a universal arrow at each object', '`wanted-rows-derivations.md` §3', 'img', 'test fullimg'),
    'rep': ('A family representable at each object is represented by a functor', '`pointwise-kan-extension.md` §2, Theorem A', '', 'yon test gen descl'),
    'kan': ('Pointwise Kan extension', '`pointwise-kan-extension.md` §§3, 4', '', 'rep'),
    'adj': ('An adjunction is an equivalence of commas; uniqueness, composition', '`standard-results-written-out.md` §§1 to 3', 'last eqv', 'yon fib prop'),
    'mates': ('Mates', '`standard-results-written-out.md` §4', 'eqv last', 'prop'),
    'lim': ('Limits and colimits as functors, and that they commute', '`standard-results-written-out.md` §5', 'C1', 'adj adjpt'),
    'enc': ('Encode and decode', '`descent-and-what-it-gives.md` §2, Lemma 1', '', 'yon'),
    'path': ('Paths in a glued groupoid, and in a quotient', '`descent-and-what-it-gives.md` §§4.1, 4.2, 4.6, 4.10', '', 'enc desc univ stage grpdcol'),
    'glue': ('Homs of an object glued along arrows', '`descent-and-what-it-gives.md` §§3, 4.3 to 4.5, 4.8', '', 'enc desc descl stage'),
    'coll': ('An object over the arrow is a collage, (COLL′)', '`descent-and-what-it-gives.md` §6', '', 'glue gen fullimg'),
    'total': ('The total object of a family is a lax colimit', '`universality-new-kernel.md` §5', '', 'descl univ coll'),
    'lan': ('Left Kan extension and colimits of families', '`yoneda-kan-and-quotients.md` §3; `lost-results-still-wanted.md` §2.2', 'first', 'yon univ fib'),
    'loc': ('Localisation of a family, fibre by fibre', '`localisation-of-families.md` §1; `lost-results-still-wanted.md` §2.3', '', 'lan descl'),
    'cls': ('The category of the fibres of a given family', '`directed-classifier.md`, Theorems 1, 2', '', 'yon desc descl stage enc test fullimg'),
    'baut': ('The classifier of a family of groupoids', '`wanted-rows-derivations.md` §5, Theorem 4', '', 'path stage'),
    'kcore': ('The (∞,k)-core, k ≥ 2', '`k-core-by-classifier.md`', '', 'cls fullimg limarr mixed core gen'),
    'ncat': ('Limits of n-categories, and functors into one', '`wanted-results.md` §3.1, Lemmas 1, 2', 'last C1', 'limarr'),
    'nhom': ('An object is an n-category if its homs are', '`wanted-rows-derivations.md` §4, Theorem 3', '', 'test'),
    'init': ('Colimits of (∞,k)-categories are (∞,k)-categories', '`lost-results-still-wanted.md` §1, Proposition A', '', 'kcore grpdcol grpdL'),
    'opp': ('The opposite category', '`wanted-rows-second-batch.md` §4', 'C1', 'cls fullimg yon'),
    'delta': ('The category Δ', '`directed-classifier.md` §0', '', 'cls kcore'),
    'fin': ('Initial and final functors; Quillen\'s Theorem A', '`literature-rows-written-out.md` §5, Theorem 7 to Corollary 9', '', 'loc test yon'),
    'filt': ('Filtered colimits commute with finite limits', '`filtered-colimits-finality-lax-adjoints.md` §1, Theorem 1', '', 'fin loc desc'),
    'lpz': ('Into an (∞,1)-category, lax is pseudo', '`literature-rows-written-out.md` §6, Theorem 11', 'C1', 'grpdR test limarr ncat'),
    'mon': ('Coherent monads, their algebras, monadicity', '`monads-and-fractions.md` §§1 to 4', '', 'cls adjpt test fullimg yon'),
    'frac': ('Homs of a localisation; fractions', '`standard-results-written-out.md` §7; `monads-and-fractions.md` §5', '', 'yon desc descl loc'),
    'bm': ('A monoid as a category with one object', '`wanted-rows-second-batch.md` §1', '', 'cls fullimg gen'),
    'arr': ('A category from a groupoid of objects and sets of arrows', '`literature-rows-written-out.md` §4, Theorems 6, 6a', '', 'cls descl fullimg gen yon'),
    'homs': ('A sub-object with chosen arrows; the realisation of a Segal family of groupoids', '`objects-from-homs.md`, Theorems A, A′, A_k, B', 'cubes', 'cls desc descl stage loc enc fullimg'),
    'seg': ('An object from a Segal family, and the nerve', '`segal-families-by-modules.md`, Theorems C to F', '', 'homs cls coll test yon fullimg delta'),
    'sqr': ('An object from its squares', '`objects-from-their-squares.md`, Theorems 1 to 3', '', 'seg cls homs test yon loc'),
    'rehom': ('A category with reflected homs', '`remaining-literature-rows.md` §5, Propositions 5, 5a', 'cubes', 'cls fullimg opp yon'),
    'laxcls': ('The classifier of lax functors', '`literature-rows-written-out.md` §3, Theorem 5', 'first', 'ncat'),
    'walk': ('The free ω-equivalence', '`literature-rows-written-out.md` §1, Theorems 1 to 3d', 'first last', 'induct limarr stage'),
    'orient': ('Orientals as one family; lax functors for all n', '`joined-cells-and-orientals.md` §§2 to 4b', 'cubes', 'cls walk loc stage enc laxcls'),
    'conn': ('Connected and truncated maps', '`wanted-rows-second-batch.md` §3', 'first last eqv', 'limarr univ'),
    'trd': ('Families over a truncation; paths in a truncation', '`wanted-rows-second-batch.md` §§5.1, 5.1a', '', 'baut path conn'),
    'freu': ('The wedge lemma, Freudenthal, πₙ(Sⁿ)', '`wanted-rows-second-batch.md` §§5.2 to 5.4', 'C1', 'trd conn desc path univ'),
    'em': ('Eilenberg–Mac Lane objects', '`blakers-massey-and-pi4.md` §3, Lemma 2a', '', 'bm freu desc'),
    'deloop': ('Grouplike E_n-monoids are connected groupoids', '`filtered-colimits-finality-lax-adjoints.md` §4, Theorem 10', 'cubes', 'conn prop'),
}

# Rows: id -> (where the proof is, rules used directly, lemmas used directly)
S = '`sketched-rows-written-out.md` §'
L = '`literature-rows-written-out.md` §'
W = '`wanted-results.md` §3'
F = '`filtered-colimits-finality-lax-adjoints.md` §'
RL = '`remaining-literature-rows.md` §'
LL = '`last-literature-rows.md` §'
C = '`wanted-results-literature-compared.md` §3'
ROWS = {
    'A1': (W, '', 'yon'),
    'A2': ('`monads-and-fractions.md` §2', '', 'yon'),
    'A3': (W, 'first last', ''),
    'A4': ('`wanted-results-additions.md` §A', 'C1', 'adj'),
    'A5': (W, '', 'gen'),
    'A6': (RL + '1', '', 'fullimg fin adjpt'),
    'A7': (W, '', 'mon'),
    'A8': (W, '', 'mon'),
    'A9': (S + '1.5', '', 'kan yon adj'),
    'A10': ('`standard-results-written-out.md` §8', '', 'yon loc'),
    'A11': (S + '1.1', 'last C1', 'rep opp yon'),
    'A12': (S + '1.2', '', 'loc fin'),
    'A13': (C, 'last', 'cls fullimg yon'),
    'A14': (W, '', 'frac'),
    'A15': (S + '2.2', '', 'adjpt'),
    'A16': (S + '10.1', 'first last', 'induct adjpt'),
    'A17': (L + '5', '', 'fin'),
    'A18': (L + '5, Theorem 10', '', 'loc desc univ test grpdR adj grpdcol'),
    'A19': (C + ', §2.5', 'first last', 'arr'),
    'A20': (RL + '2', 'first last', 'arr induct'),
    'A21': (C + ', §3.2', '', 'arr'),
    'A22': (W, 'last', 'fib'),
    'A23': ('`directed-classifier.md` §0', '', 'delta opp'),
    'A24': (S + '19', 'last', 'arr delta opp induct'),
    'B1': (W, '', ''),
    'B2': ('sheet §11', '', 'yon'),
    'B3': (W, '', 'prop pw'),
    'B4': (W, '', 'adj'),
    'B5': (LL + '1', '', 'adj seg fullimg cls yon kcore orient'),
    'B6': (W, '', 'adjpt'),
    'B7': (W, 'last arr0', ''),
    'B8': (S + '11.1', 'first last C1', 'lpz glue'),
    'B9': (W, '', 'fib'),
    'B10': (W, '', 'yon'),
    'B11': ('`wanted-rows-derivations.md` §2', '', 'test'),
    'B12': (S + '1.3', '', 'yon opp'),
    'B13': (S + '1.4', '', 'yon opp loc fin'),
    'B14': (W, '', 'kan'),
    'B15': (L + '5', '', 'fin'),
    'B16': (S + '11.2', '', 'kan fin fib'),
    'B17': (S + '3.1', 'first last', 'lim'),
    'B18': (S + '12.2', '', 'lim rehom'),
    'B19': (S + '12.1', 'last', 'lim induct adjpt adj'),
    'B20': (S + '3.2', '', 'adjpt'),
    'B21': (W, '', 'mon'),
    'B22': (S + '2.1', '', 'adj adjpt fullimg mon yon'),
    'B26': (F + '1', '', 'filt'),
    'B27': (W, '', 'desc descl'),
    'B28': (S + '11.3', '', 'opp fib'),
    'B29': (W, '', 'opp core'),
    'B30': ('`extension-by-comma.md` §3', 'last', 'cls opp fullimg fin'),
    'B31': (C, '', 'descl'),
    'B32': (W, '', 'frac'),
    'B33': ('`k-theory-additivity.md`', '', 'homs cls fullimg fin adjpt filt loc frac desc univ'),
    'C1': (S + '6.1', '', 'mates adj'),
    'C2': (W, '', 'prop'),
    'C3': (W, '', ''),
    'C4': (W, '', 'gen'),
    'C5': (W, '', 'yon'),
    'C6': ('`strictification-without-a-universe.md` §2', 'first', 'glue arr'),
    'C7': ('`cocart-as-comma-algebras.md`', 'last', 'fib yon'),
    'C8': (W, '', 'total'),
    'C10': (S + '17.4', '', 'rep cls'),
    'C11': (S + '6.3', 'last', 'laxcls adjpt'),
    'C12': (S + '14.2', 'last', 'laxcls limarr'),
    'C13': (S + '14.1', '', 'adj mates'),
    'C14': (S + '6.2', 'first last', 'yon lan seg'),
    'C16': (S + '16.2', '', 'prop adj'),
    'C17': ('`strictification-without-a-universe.md` §3', 'first', 'glue arr'),
    'C20': (S + '17.3', '', 'sqr homs adj nhom'),
    'C21': ('`objects-from-homs.md` §2.3', '', 'homs'),
    'C22': ('`objects-from-homs.md` §2.2', '', 'homs'),
    'C23': (S + '16.1', '', 'arr rep'),
    'D1': (L + '3', '', 'laxcls'),
    'D2': (L + '3; ' + RL + '3', '', 'laxcls orient'),
    'D3': (L + '3; `joined-cells-and-orientals.md` §§4, 4a', '', 'laxcls orient'),
    'D4': (W, 'first last arr0', ''),
    'D5': (F + '2; ' + RL + '4', '', 'loc yon test cls'),
    'D6': (W, '', 'total loc'),
    'D7': ('`descent-four-variances.md`', 'last', 'fib'),
    'D8': (F + '3', 'cubes', 'mates induct limarr'),
    'D9': (F + '3.1 to 3.3', 'C1 cubes', 'mates homs seg grpdR loc'),
    'D10': (W, 'last', ''),
    'D11': (W, 'first last', ''),
    'D12': (LL + '4', 'first last cubes', 'orient limarr'),
    'D13': (S + '17.2', '', 'cls rep'),
    'D15': (W, '', 'yon'),
    'D16': (S + '17.1', 'last', 'limarr lpz opp'),
    'D17': (W, '', 'adjpt kan'),
    'D18': (C + ', §2.2', 'last', 'grpdR laxcls ncat'),
    'D20': (C, 'first', 'glue'),
    'D21': ('`joined-cells-and-orientals.md` §§2, 3', '', 'orient delta'),
    'D22': (L + '1', '', 'walk'),
    'D23': (S + '16.3', '', 'walk'),
    'D24': (L + '1; `joined-cells-and-orientals.md` §1', 'cubes', 'walk loc cls homs'),
    'D26': (W, 'first', 'core kcore'),
    'D27': (W, '', ''),
    'D28': ('sheet §11, (nat-c)', 'first last', ''),
    'D29': ('`opposites-and-stabilisation.md` §2', '', 'glue opp seg'),
    'D31': (RL + '5; ' + LL + '3', 'cubes', 'rehom cls fullimg yon opp induct'),
    'D32': ('`iterated-spans-and-morita.md` §§1 to 3, 5.1', 'last C1', 'seg kan core nhom'),
    'D33': ('`iterated-spans-and-morita.md` §§1, 2, 4, 5.2, 5.3', 'last C1', 'seg kan nhom mates lim loc fin'),
    'D34': ('`objects-from-their-squares.md`', '', 'sqr'),
    'E1': (S + '7', 'first', 'induct path'),
    'E2': (S + '14.3', '', 'mates adj'),
    'E3': (C, 'first last', ''),
    'E4': (S + '18.1', '', 'seg'),
    'E5': ('`opposites-and-stabilisation.md` §§3, 4; `blakers-massey-and-pi4.md` §5', '', 'homs seg deloop freu'),
    'E6': (RL + '6', 'C1', 'cls homs deloop'),
    'E7': (C, 'first last', ''),
    'E8': (S + '5', '', 'adj rep fullimg opp'),
    'E9': (S + '18.2', '', 'arr mates'),
    'E10': (C, 'first', ''),
    'E11': (F + '5', 'first last', 'grpdR mates adj'),
    'E12': (C + '; ' + RL + '7', 'first last', 'cls fullimg'),
    'E13': (C, 'first', ''),
    'E14': ('`en-algebras-and-additivity.md`', 'C1', 'seg homs sqr deloop cls'),
    'E15': (F + '4', '', 'deloop'),
    'E16': (RL + '7; ' + LL + '5', '', 'homs loc yon seg'),
    'E17': (S + '18.3', '', 'lan yon cls fullimg'),
    'E18': (RL + '7; ' + LL + '2', '', 'yon fullimg cls orient delta'),
    'E20': (S + '18.4', '', 'arr cls mon seg adjpt yon'),
    'E21': (S + '14.4', 'first last arr0', 'prop'),
    'E22': ('`tannaka-reconstruction.md`', 'first last', 'arr path gen'),
    'F1': (W, '', 'path'),
    'F2': (W, '', ''),
    'F3': (W, '', 'conn'),
    'F4': (S + '4', '', 'trd'),
    'F5': (S + '13.2', '', 'desc univ trd freu lim'),
    'F6': (W, '', 'freu'),
    'F7': (W, '', 'path'),
    'F8': ('`blakers-massey-and-pi4.md` §2', '', 'desc univ conn freu'),
    'F9': ('`blakers-massey-and-pi4.md` §4', '', 'em freu desc univ'),
    'F10': (S + '13.3', '', 'em trd conn'),
    'F11': ('`reviews/whitehead-by-coinduction-reading-2026-12-23.md` §3', 'fill', 'induct prop conn'),
    'F12': (S + '13.4', '', 'deloop baut conn univ'),
    'F13': (C, '', 'desc descl univ stage'),
    'F14': (S + '10.2', 'first last', 'induct rehom'),
    'F15': (W, '', 'path conn'),
    'F16': (S + '13.1', '', 'lim'),
    'F19': (L + '5, after Corollary 9', '', 'fin adj'),
    'F20': (S + '12.3', '', 'filt trd conn'),
    'G1': (W, '', 'induct'),
    'G2': (W, '', 'induct'),
    'G3': (W, '', 'induct'),
    'G4': (S + '8', 'last', 'core'),
    'G5': (W, 'last', ''),
    'G6': (S + '15.3', 'first last', ''),
    'G7': (C, 'first', ''),
    'G8': (C, 'first', ''),
    'G9': (S + '15.2', 'last', 'induct path'),
    'G10': (W, '', 'path'),
    'G11': (W, 'first', ''),
    'G12': (S + '15.6, 15.7', 'first last', 'induct path'),
    'G13': (S + '15.1', 'first last', 'ind'),
    'G14': (W, 'first arr0', ''),
    'G15': (C, 'first', ''),
    'G16': (C, 'last', ''),
    'H1': (S + '9', '', 'prop cls'),
    'H2': ('`segal-families-by-modules.md`', '', 'seg'),
    'H3': ('`opetopic-types-in-the-kernel.md`; `free-operads-and-slices.md`; `opetopic-types-without-truncation.md`', '', 'seg homs rep opp fullimg conn induct'),
    'H4': (C, 'first', 'stage'),
    'H5': (C, 'last', ''),
    'H6': (C, 'last', ''),
    'H7': (S + '15.5', '', 'cls yon fullimg'),
    'H9': (S + '15.4', 'last', ''),
    'H10': (S + '15.6', 'first last', 'arr path'),
}


def closure(lemmas, skip=()):
    """All shared lemmas that the given ones use, themselves included."""
    seen, todo = set(), list(lemmas)
    while todo:
        x = todo.pop()
        if x not in seen and x not in skip:
            seen.add(x)
            todo += LEMMAS[x][3].split()
    return seen


def rules_of(direct, lemmas):
    r = set(direct.split())
    for x in lemmas:
        r |= set(LEMMAS[x][2].split())
    return with_statement(r)


def check_acyclic():
    state = {}

    def visit(x, path):
        if state.get(x) == 1:
            sys.exit('circle: ' + ' -> '.join(path + [x]))
        if x in state:
            return
        state[x] = 1
        for y in LEMMAS[x][3].split():
            visit(y, path + [x])
        state[x] = 2
    for x in LEMMAS:
        visit(x, [])


def derived_rows():
    """The rows that the list counts as derived and read, from the table in its §0.1."""
    lines = [l for l in LIST.read_text().splitlines() if l.startswith('| **Derived, and read')]
    return [r for l in lines for r in re.findall(r'\b[A-H]\d+\b', l.split('|')[3])]


class Data:
    def __init__(self):
        check_acyclic()
        self.lem = {r: closure(d[2].split()) for r, d in ROWS.items()}
        self.rules = {r: rules_of(d[1], self.lem[r]) for r, d in ROWS.items()}
        # the same, without what comes only from "Core(Y) is a groupoid"
        self.own = {r: rules_of(d[1], closure(d[2].split(), skip=('core',))) for r, d in ROWS.items()}
        self.uses = {x: [r for r in ROWS if x in self.lem[r]] for x in LEMMAS}
        self.direct = {x: [r for r in ROWS if x in ROWS[r][2].split()] for x in LEMMAS}
        self.rank = sorted(LEMMAS, key=lambda x: (-len(self.uses[x]), -len(self.direct[x]), LEMMAS[x][0]))


SHOWN = ['arr1', 'C1', 'img', 'fill', 'cubes', 'D=', 'D>']


def show_rules(d, r):
    rules = d.rules[r]
    if rules == {'coh'}:
        return 'coherence only'
    out = [RULES[c][0] for c in ('eqv', 'first', 'last', 'arr0') if c in rules and not rules & set(SHOWN)]
    out += [RULES[c][0] + ('' if c in d.own[r] else '†') for c in SHOWN if c in rules]
    return ', '.join(out)


def key(r):
    return r[0], int(r[1:])


def table_rows(d):
    num = {x: i + 1 for i, x in enumerate(d.rank)}
    out = ['| Row | Proof | Rules | Lemmas used directly |', '|---|---|---|---|']
    for r in sorted(ROWS, key=key):
        place, _, lem = ROWS[r]
        names = ', '.join('L%d' % n for n in sorted(num[x] for x in lem.split())) or '–'
        out.append('| %s | %s | %s | %s |' % (r, place, show_rules(d, r), names))
    return out


def table_lemmas(d):
    num = {x: i + 1 for i, x in enumerate(d.rank)}
    out = ['| | Lemma | Proof | Rows, in all | Rows, directly | Lemmas it uses directly |', '|---|---|---|---|---|---|']
    for x in d.rank:
        name, place, _, lem = LEMMAS[x]
        names = ', '.join('L%d' % n for n in sorted(num[y] for y in lem.split())) or '–'
        out.append('| L%d | %s | %s | %d | %d | %s |' % (num[x], name, place, len(d.uses[x]), len(d.direct[x]), names))
    return out


def table_assumptions(d):
    out = ['| | Assumption | Rows whose proof uses it | Rows whose proof does not |', '|---|---|---|---|']
    for i, name in enumerate(ASSUMPTIONS, 1):
        codes = {c for c in RULES if RULES[c][1] == i}
        yes = sorted((r for r in ROWS if d.rules[r] & codes), key=key)
        no = sorted((r for r in ROWS if not d.rules[r] & codes), key=key)
        out.append('| %d | %s | %d | %s |' % (i, name, len(yes), short(no)))
    return out


def table_cases(d):
    out = ['| Case | Rows | Of these, only through "Core(Y) is a groupoid" |', '|---|---|---|']
    names = {'arr0': '(arrow) at j = 0', 'arr1': '(arrow) at j ≥ 1', 'A1': '(prod), no factors', 'C1': '(prod), two factors',
             'D=': '(effective) at ≡', 'D>': '(effective) at →'}
    for c, name in names.items():
        yes = [r for r in ROWS if c in d.rules[r]]
        core = sorted((r for r in yes if c not in d.own[r]), key=key)
        out.append('| %s | %d | %s |' % (name, len(yes), short(core)))
    return out


# An order in which the rules could be encoded: what each step adds.
STEPS = [
    ('§§2 to 4: (coh′), (coh-β), (eqv)', 'coh cohb eqv'),
    ('First and last structures, (nat), (nat-β), and (arrow) at j = 0', 'first last arr0 nat natb'),
    ('(arrow) at j ≥ 1', 'arr1'),
    ('(effective) at ≡, with (prod) for no factors', 'D= A1'),
    ('(prod) for two factors', 'C1'),
    ('(effective) at →, (img) and (fill)', 'D> img fill cubes'),
]


def table_steps(d):
    out = ['| Step | Rules added | Rows whose rules are all there | New rows |', '|---|---|---|---|']
    have, before = set(), set()
    for i, (name, codes) in enumerate(STEPS, 1):
        have |= set(codes.split())
        now = {r for r in ROWS if d.rules[r] <= have}
        out.append('| %d | %s | %d | %s |' % (i, name, len(now), short(sorted(now - before, key=key))))
        before = now
    return out


def short(rows):
    if not rows:
        return '–'
    return '%d: %s' % (len(rows), ', '.join(rows)) if len(rows) <= 60 else str(len(rows))


def main():
    d = Data()
    want = derived_rows()
    if set(want) != set(ROWS):
        sys.exit('rows without data: %s; data without a derived row: %s'
                 % (sorted(set(want) - set(ROWS)), sorted(set(ROWS) - set(want))))
    tables = {'rows': table_rows(d), 'lemmas': table_lemmas(d), 'assumptions': table_assumptions(d), 'cases': table_cases(d),
              'steps': table_steps(d)}
    if len(sys.argv) == 1:
        for name in ('lemmas', 'assumptions', 'cases', 'steps'):
            print('\n'.join(tables[name]), '\n')
        return
    old = new = NOTE.read_text()
    for name, lines in tables.items():
        a, b = '<!-- table: %s -->' % name, '<!-- end: %s -->' % name
        head, rest = new.split(a)
        new = head + a + '\n\n' + '\n'.join(lines) + '\n\n' + b + rest.split(b)[1]
    if sys.argv[1] == '--write':
        NOTE.write_text(new)
    elif new != old:
        sys.exit('the tables in %s are out of date: run with --write' % NOTE.relative_to(ROOT))


if __name__ == '__main__':
    main()
