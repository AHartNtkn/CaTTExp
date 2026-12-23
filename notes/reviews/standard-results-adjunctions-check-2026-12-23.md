# Check: `standard-results-written-out.md` §§1–4 (adjunctions and mates)

*2026-12-23, "Find what was smuggled into the kernel", at the coordinator's request. Read in full with the sources it cites for commas and for Yoneda. Argument level, by hand. Every formula was recomputed. f ; g and α · β are as in the note.*

## Verdict

**Right.** All statements hold up to one wording (A-1), and one input is missing from a table (A-2). Three small points follow.

| | Verdict |
|---|---|
| Lemma 0 | ✓ |
| Theorem 1 | ✓ as "one exists iff the other does". As an equivalence of data, see **A-1** |
| Proposition 2, with the remark | ✓ |
| Proposition 3 | ✓ |
| Lemma 4 | ✓. It uses (prod) or descent, see **A-2** |
| Proposition 5, both proofs | ✓ |
| Proposition 6, with both pastings | ✓ |

## The three questions of the coordinator

**1. Only rules of today's sheet?** Yes. Commas are fibrations by (lift) and (unit) at an arrow (`fibrations-from-cells.md` §3). Yoneda with a parameter needs only the data of a fibration. The cartesian case is by symmetry of the definitions, and does not use (effective⁻). The rest is (coh), (eqv) and last structures. The exception is A-2.

**2. Are the mates natural as claimed?** Yes. The claim is for **pseudo** cells.
- *σ and ρ.* The square of ε′ or of η′ is used, and never one of σ or ρ. So this half holds for lax cells.
- *τ and ρ.* The square of ρ at η_c and the square of τ at ε_d are used, and both have to be invertible.
- *Each of σ, ρ, τ is pseudo if one of the others is.* The formulas are composites with η, ε, η′, ε′, which are pseudo.
- *For lax cells the second half is false, and not only unproved.* The note says that it "fails", and has no example. Take D = ⊤, C = I and U = the end 1. So L ⊣ U says that 1 is terminal in I. Take D′ = C′, L′ = U′ = 1, and let g pick an object x of C′. A cell τ is one arrow f(1) → x. A lax cell ρ is two arrows f(0) → x and f(1) → x with a directed 2-cell between f(0) → x and the composite f(0) → f(1) → x. The passage ρ ↦ τ ↦ ρ replaces the first arrow by the composite. So it is not the identity unless the 2-cell is invertible.

**3. A groupoid where directed cells are allowed?** None. No step takes a core or assumes that an object is a groupoid. ≡ occurs in the laws (T1), (T2), which are defined with it, and in comparisons of cells. Lemma 0 is applied to cells L′ → L that may be lax, and Yoneda allows that, since C ↦ (1, L) is any map into the comma.

## Points

- **A-1 (Theorem 1, "to give … is to give").** The passage from adjunctions to equivalences is not an equivalence of data. Given Φ, so given η, the pair (ε, T1) is unique, since Ψ is the inverse of Φ. Then T2 is a second homotopy, and there can be several: it can be changed by an automorphism of 1_U. A swallowtail law between T1 and T2 would fix it. *Write:* "η is the unit of an adjunction iff Φ is invertible, and then (ε, T1) is unique". Every later use in §§2–4 needs only this. Proposition 2 speaks of a cell a with one equation, and its proof is right. The coherent form is in `monads-and-fractions.md`.
- **A-2 (Lemma 4).** "A pseudo cell of maps C → C is a map C × I → C" is Theorem 1 of `product-comparison.md`. That proof uses descent, (img) and (gen), and (prod) at two objects gives it directly. The table in §0 says "the same" for §2. Add (prod) there, and in the row of `wanted-results.md` if it lists Lemma 4. The input is needed: for Fun(J, C) defined with ×, a lax cell on C does not act.
- **A-3 (Theorem 1, step 3).** The factorisation of (u, L u) is right: first (1_c, L u), then (u, 1). Say that the first is a lift over D, and the second a cartesian lift over C, so that both dualities are visible.
- **A-4 (Proposition 5, without lift→).** That b is pseudo follows since U reflects invertible 2-cells. It is not needed, since b is a two-sided inverse of ε as a cell between maps.
- **A-5 (Proposition 6, last pasting).** L′ τ_d · ε′_{g d} ≡ σ_{U d} · g ε_d uses also the square of ε′ at g ε_d.
