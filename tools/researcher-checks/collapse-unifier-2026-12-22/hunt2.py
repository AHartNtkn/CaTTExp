# More dimension-2 contexts for the collapse-lemma hunt (Q2' of the outbox prompt
# unifiers-of-coherence-words-are-prunings.md). Q2' implies that no variable left unmoved by the
# mgu has a face sent to a unit word, which is the (N) check; Γ' pasting implies Q2'.
# Run with python3 -I hunt2.py <m2> [<m1>].
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from hunt import run

if __name__ == "__main__":
    m2 = int(sys.argv[1]) if len(sys.argv) > 1 else 24
    m1 = int(sys.argv[2]) if len(sys.argv) > 2 else 7
    v = lambda n: ('v', n)
    tot = 0
    tot += run("chain2+horiz", ['x', 'y', 'z'],
               [('f', 'x', 'y'), ('f2', 'x', 'y'), ('f3', 'x', 'y'), ('g', 'y', 'z'), ('g2', 'y', 'z')],
               [('al', v('f'), v('f2')), ('be', v('f2'), v('f3')), ('ga', v('g'), v('g2'))], m1, m2)
    tot += run("disk-1cell-disk", ['x', 'y', 'z', 'w'],
               [('f', 'x', 'y'), ('f2', 'x', 'y'), ('h', 'y', 'z'), ('g', 'z', 'w'), ('g2', 'z', 'w')],
               [('al', v('f'), v('f2')), ('be', v('g'), v('g2'))], m1, m2)
    tot += run("whiskered-chain2", ['w', 'x', 'y', 'z'],
               [('u', 'w', 'x'), ('f', 'x', 'y'), ('f2', 'x', 'y'), ('f3', 'x', 'y'), ('k', 'y', 'z')],
               [('al', v('f'), v('f2')), ('be', v('f2'), v('f3'))], m1, m2)
    print("TOTAL2", tot)
