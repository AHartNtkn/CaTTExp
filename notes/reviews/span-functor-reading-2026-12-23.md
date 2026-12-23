# Reading of K-1 (Span as a functor) in `k-theory-additivity-and-repairs-check-2026-12-23.md` §5

*2026-12-23, "Get the groupoid core by comprehension", at the coordinator's request. Additivity rests on this construction, and it had not been read. Read against today's sheet and `objects-from-homs.md` §§1.4, 2.2.*

## Verdict

**The construction holds.** It gives Span(F) : Span(C) → Span(D) for every pullback-preserving F, with Span(F ; G) ≡ Span(F) ; Span(G). Nothing needs correcting. One remark (R-1) and an answer on overlap (§3) follow.

## 1. The steps

**1. M has pullbacks.** M is the collage of F: an arrow d → x is an arrow d → F x, and there are no arrows from C to D.

| Cospan | Pullback | Check |
|---|---|---|
| x → z ← y in C | x ×_z y | maps from d: Hom_D(d, F(x ×_z y)) ≅ Hom(d, F x) ×_{Hom(d, F z)} Hom(d, F y), because F preserves pullbacks. Maps from C as in C ✓ |
| x → z ← d | F x ×_{F z} d in D | maps from d′ ✓. From c in C both sides are empty, since Hom_M(c, d) = ∅ ✓ |
| d → z ← d′, z in C | d ×_{F z} d′ in D | computed in D through F z ✓ |
| cospans inside D | in D | maps from C are empty on both sides ✓ |

**2. Span(M) exists,** by `objects-from-homs.md` §2.2: M is an (∞,1)-category with pullbacks. A span x ← u → d has u in D, so it is a span F x ← u → d of D. ✓

**3. Closure of the locus S under composition.** This is the step the author asked to be pressed on. I checked every composable pair. The apex of a composite is the pullback of the two apexes over the middle object, computed as in 1.

| First | Second | Apex of the composite | Kind |
|---|---|---|---|
| x → y, apex w in C | y → y′, apex w′ in C | w ×_y w′ in C | C to C, apex in C ✓ |
| x → y, apex w in C | y → d, apex u in D | F w ×_{F y} u in D | C to D ✓ |
| x → d, apex u in D | d → d′, apex v | u ×_d v in D | C to D ✓ |
| d → d′ | d′ → d″ | in D | D to D ✓ |

No pair ends in a span from D to C, because none starts there. The identity spans are in S. Over ⟦D¹⟧ the chosen spans lie over 1₀, 0 → 1 and 1₁, and the 2-cells come from L. So Theorem A applies to S in Fun(M, B) × ⟦D¹⟧. ✓

**4. N → ⟦D¹⟧ is covariant.** The fibres are Span(C) (spans of M between objects of C with apex in C, which are the spans of C) and Span(D). The lift at x is x ← F x → F x.
- Composing with it sends F x ← v → d to x ← v → d, where v → x is v → F x.
- Every span x ← u → d is of this form. Maps of spans correspond in the same way.
- So composition with the lift is an equivalence of the hom objects, including their non-invertible 2-cells. ✓

**5. The transport is Span(F).**
- s ; lift_y = (x ← w → y) ; (y ← F y → F y) has apex w ×_y F y = F w ×_{F y} F y = F w, by 1.
- So it is x ← F w → F y, which is lift_x ; (F x ← F w → F y).
- Hence Span(F) sends s to F x ← F w → F y. ✓

**Composites.** Over [2] = ⟦D¹ ∪ D¹⟧ the collage of F and G has pullbacks in the same way. (tr-comp) for N → [2] then gives Span(F) ; Span(G) ≡ Span(F ; G). ✓

**R-1.** Span(C) has maps of spans as non-invertible 2-cells. So N → ⟦D¹⟧ is a family whose fibres are (∞,2)-categories, and the cocartesian condition is about hom categories, not hom groupoids. The argument in 4 covers this case. It should say so in one clause, because K(C) := Ω|Span(C)| uses only the groupoid realisation and a reader may assume groupoid homs.

## 2. What additivity takes from it

Span(t), Span(s), Span(q), Span(⊕), the relations among them, and the passage from D to Ar C are all transports of such families or composites of them. Every functor used preserves pullbacks. ✓

## 3. Does `objects-from-homs.md` give this directly?

**No.**
- `objects-from-homs.md` builds Span(C) for one C at a time, as L_S with L = Fun(C, B_C).
- As the review says, a functor F does not induce Fun(C, B_C) → Fun(D, B_D), so the construction is not functorial in C as it stands.
- K-1 does not build spans a second way. It uses that construction, once on the collage M, and then once more Theorem A with a smaller class S.

So neither should go. They are two steps of one argument. The only change I suggest is where the text lives: §5 of the review belongs in `objects-from-homs.md` §2.2, as "Span is functorial in pullback-preserving functors", and `k-theory-additivity.md` should cite it there.

| Item | Owner |
|---|---|
| Move K-1 to `objects-from-homs.md` §2.2, with R-1, and cite it from `k-theory-additivity.md` | "Check the strict inner interchange proof" (owner of K-1), with the author of `objects-from-homs.md` |
