"""Finite checks for semistrict-surface-heads-r7-analysis-2026-12-22.md, sections 2-4.

This is a projection of the syntax onto the two parameter heads and the
evidence constructors used in the proof. All 1-arrows here are endomorphisms
of a common object. It is not a model of BREP or of the full raw kernel.
"""
from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class Word:
    # Arrows f followed by a fixed number of explicit right unit factors.
    units: int

    def subst(self, replacement):
        return Word(replacement.units + self.units)


@dataclass(frozen=True)
class Loop:
    # Bound head w(h) -> w(h), with h mapped to arg.
    generic: Word
    arg: Word

    def subst(self, replacement):
        return Loop(self.generic, self.arg.subst(replacement))

    def face(self):
        return self.generic.subst(self.arg)

    def clause_ii(self):
        # Only the reflexive instance at w,w is needed.
        return Loop(Word(0), self.face())


@dataclass(frozen=True)
class Input:
    # A free marked slot or a generic proof or an introduction.
    kind: str
    payload: object
    transports: int = 0

    def subst(self, arrow, slots):
        if self.kind == "slot":
            supplied = slots[self.payload]
            return Input(supplied.kind, supplied.payload,
                         supplied.transports + self.transports)
        return Input(self.kind, self.payload.subst(arrow), self.transports)

    def bit(self, env):
        # Transport always passes the incoming bit through.
        if self.kind == "slot":
            return env[self.payload]
        if self.kind == "intro":
            return 0
        assert self.kind == "cohS"
        return int(self.payload.generic == Word(0))


@dataclass(frozen=True)
class Universal:
    direct: str
    zero: str
    one: str

    def project(self, parameter, env):
        return (self.zero, self.one)[parameter.bit(env)]


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    f = Word(0)
    d = Word(1)
    a0 = Loop(d, f)
    a1 = Loop(f, d)
    assert a0 != a1 and a0.face() == a1.face() == d
    assert a0.clause_ii() == a1
    left, right = (Input("cohS", a) for a in (a0, a1))
    family = Universal("top", "top", "empty")
    assert family.project(left, ()) == "top"
    assert family.project(right, ()) == "empty"
    assert family.project(Input("intro", a1), ()) == "top"

    # Arbitrary tuples, including repetitions, swaps, and two different
    # evidences on exactly the same cell. A transport wraps the evidence
    # and retains it, even when its output cell is no longer a coherence.
    words = list(map(Word, range(3)))
    loops = [Loop(w, a) for w, a in product(words, repeat=2)]
    args = [Input(k, a, n) for k in ("intro", "cohS")
            for a in loops for n in range(2)]
    args += [Input("slot", i, n) for i in range(2) for n in range(2)]
    count = 0
    for env, arrow, slots in product(product(range(2), repeat=2),
                                     words, product(args, repeat=2)):
        induced = tuple(q.bit(env) for q in slots)
        for term in args:
            translated = term.subst(arrow, slots)
            assert translated.bit(env) == term.bit(induced)
            assert (family.project(translated, env)
                    == family.project(term, induced))
            count += 1

    pairs = 0
    for w, a, b in product(words, repeat=3):
        t = Loop(w, a)
        assert t.subst(b).clause_ii() == t.clause_ii().subst(b)
        for s in (t, t.clause_ii()):
            assert s.subst(b).face() == s.face().subst(b)
        pairs += 1
    print(f"{count} evidence substitutions, {pairs} clause (ii) substitutions")
    print("raw projection values:", family.project(left, ()),
          family.project(right, ()))
    print("same parameter after clause (ii):", a0.clause_ii() == a1)


if __name__ == "__main__":
    main()
