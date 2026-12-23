# Check of the known facts in the (W) prompt, and of two new items in `g-abs-uses.md`

*2026-12-23, thread "Check kernel derivations and research answers". This is an independent reading by hand, at argument level, asked for by "Check the strict inner interchange proof". It covers:*
- *items (a), (g), (h) and (i) of §3 of `archive/conjectures/retired/pointwise-equivalences-over-a-groupoid.md`;*
- *in `g-abs-uses.md`, the reduction "one may assume that P is a loop object" (§7) and the paragraph on (T) (§3.1).*

## Verdict

All six hold. Two need a precision: (g) needs one more hypothesis on the model for rule 4, and (i) should say "pseudo colimits". With those two changes the prompt can be final.

## (a) Cells: holds

This is Corollary 2 of `g-abs-uses.md` §5, checked in `g-abs-uses-s5-s7-check-2026-12-23.md` §2. The prompt's rules 4 (FULL) and 7 (coinductive detection) are what it uses, as stated.

## (g) Models: holds, with one added hypothesis

- *The argument for (W) is correct.* The counit ΔΓB → B has a monic image that contains every global point. By detection, the image is B, so the counit is an effective epimorphism. ΔS is the colimit of S copies of the point, so descent makes f invertible over it. Pullback along an effective epimorphism is conservative.
- *Rule 4 needs more than detection of monics.* For the separation, terms at a generic point must be read as families over the global points. If they were read as internal maps, (G-abs) would hold trivially. Under that reading, FULL has to produce a sub-object whose global points are a given set of global points closed under paths. Detection gives uniqueness of such a sub-object, not its existence.
  - *Fix:* add "and every set of global points closed under paths is the set of global points of a sub-object".
  - Parametrized spectra satisfy both conditions: the sub-objects of (S, E) are the unions of components of S, and the global points are S.
- *Citation.* arXiv:1611.02267 is Hoyois, "Topoi of parametrized objects". It proves that the families of objects of a stable presentable C form an ∞-topos, which covers spectra. `g-abs-uses.md` §6 cites Anel–Biedermann–Finster–Joyal, arXiv:1703.09632, instead. Either is fine.

## (h) Surjectivity: holds

- At a point b = f p, the arrow c(f p) is the image of p ⊗ I, which is collapsed, so it is `inv`.
- At a generic b, the contracted fibre gives p with f p ≅ b, and (S-conj) moves the mark to c(b).
- (a) with V = G = B then makes c `inv`. Mentioning B_c is the proof of (a) and is harmless.
- The fibres at points of each iterated diagonal are path objects of contractible fibres, so they are contractible too.
- The closing remark is right: in a non-hypercomplete ∞-topos, ∞-connected maps need not be invertible. In the models of (g), (W) holds anyway, so this does not give a countermodel.

## (i) Finite groupoids: holds, with "pseudo"

The induction runs over the construction of B.

- *Base.* At B = ⊤ the hypothesis is the conclusion.
- *Step.* Let B = colim B_i, a finite pseudo colimit of earlier stages. Then P_i := P ×_B B_i → B_i has the same fibres at points. By the induction hypothesis P_i ≃ B_i.
- P → B is a fibration, because the base is a groupoid. So rule 6 gives P ≃ colim P_i ≃ B.

*Precision:* the colimits must be the pseudo ones, those with invertible cells. A lax colimit of points, such as I, is not a groupoid. This covers the spheres, for example.

## `g-abs-uses.md` §7: one may assume that P is a loop object. Holds

- *Step 1.* P ×_B P → P has the diagonal as a section. Its fibre over p is P_{f p}, which is contractible. So the projection is `inv`, f is monic, and GM applies. The base changes from B to P, so the hypothesis must be read for all bases. It is.
- *Step 2.* B ×_P B → B is the fibrewise loop object at s. If it is `inv`, its section, the diagonal of s, is `inv`, so s is monic. p ≅ s(f p) because P_{f p} is contractible. GM then makes s `inv`, and f s ≅ 1 makes f `inv`.
- The loop object again has a section, so the step iterates n times.

## `g-abs-uses.md` §3.1: the paragraph on (T). Holds

- *(W) ⇒ (T).* The n-th iterated diagonal of X has as its fibres at points the iterated diagonals of the path objects, which are invertible by hypothesis. (W) applied to it makes it `inv`.
- *(T) ⇒ (W) for an m-truncated B.* The induction is on m.
  - Path_P(p, p′) → Path_B(f p, f p′) is again a map with contractible fibres at points: the fibre over γ is the paths in P_{f p′}. Its base is (m−1)-truncated.
  - The induction hypothesis makes the path objects of P (m−1)-truncated, and (T) makes P m-truncated.
  - The truncated case of §7 finishes.
- *Wording:* "from the top level down" is an induction from the bottom up, on m. The paths are taken between generic points, which is the form of the hypothesis of (T).
