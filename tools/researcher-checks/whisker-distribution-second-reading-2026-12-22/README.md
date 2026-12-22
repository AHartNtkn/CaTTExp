# Whisker distribution, second reading (2026-12-22)

Brute-force checks for `notes/reviews/whisker-distribution-second-reading-2026-12-22.md`.
`prefixes.py` and `loops.py` are copies from `../conservativity-prefixes-2026-12-22/`.

- `python3 -B exchange.py 5 8`: every A, U, D₀ step in both directions at every position
  (U includes 1_{a∗b} = 1_a ∗ 1_b), on contexts `loop`, `scalar2`, `whisk`, `scalar3`. Each atom
  occurrence carries a token; a word reached twice with different tokens on its top occurrences is
  a path-dependent occurrence map. Then the Eckmann–Hilton pairs, then the controls.

Output of `python3 -B exchange.py 5 8` (about 2 minutes):

```
loop / scalar2 / whisk / scalar3: path-dependent occurrence maps 0 (whisk 396 words, scalar3 855)
a *0 b ~ b *0 a : False (class of the left side within size 10: 139 words)
a *1 b ~ b *1 a : False (45 words)
a *0 b ~ a *1 b : False (139 words)
square, A/U/D0 only:  X ~ Y: False (1 words), path-dependent maps: 0
square, + interchange: X ~ Y: True (231 words), path-dependent maps: 0
scalar2, + false swap on a *1 a: path-dependent maps: 11
scalar2, A/U/D0 only on a *1 a:  path-dependent maps: 0
```

Controls. X = (a ∗₀ 1_h) ∗₁ (1_g ∗₀ b) and Y = (1_f ∗₀ b) ∗₁ (a ∗₀ 1_k) in the square context
a : f ⇒ g, b : h ⇒ k. They are unrelated by A, U, D₀ (also at bound 13: classes of 11 words each,
disjoint) and related once the interchange step is added. A deliberately false swap step
a ∗₁ b ↔ b ∗₁ a makes the occurrence test fire on a ∗₁ a. So the search can see exchange.

Limits. Typing is syntactic: 1_x ∗₀ 1_x is a different word from 1_x, so the scalar
Eckmann–Hilton argument cannot even be stated in these words (its unitor steps leave the typed
words). Mixed whiskers a ∗₀ h and padded a ∗₀ 1_h are different words with no step between them.
