# Reading of Lemma M (§4) and the new proof of Theorem 3 (§5) in `monads-and-fractions.md`

*Reader: thread "Get the groupoid core by comprehension", 2026-12-23. The text is as merged in PR 3477, the answer to M-1 to M-4 of `monads-and-fractions-4-6-check-2026-12-23.md`. I checked it against today's `spec/kernel-summary.md`. The cited inputs I took as read where their own readings say so: Theorem 1 of `equivalences-without-directed-descent.md` §2, Lemma 10 and Theorem 11 of `standard-results-written-out.md` §7, `fibrations-from-cells.md` §5, Proposition B′ with `localisation-of-families.md` §1.*

## Verdict

**Both hold.** M-1 to M-4 are answered. There are two corrections, one of them a citation and the other a statement that is false as written but whose proof works with a small change.

- **N-1 (Lemma M):** the step "D → D factors through M by (FULL-uni)" cites the wrong direction. The step itself holds by the initiality of Img.
- **N-2 (Theorem 3, step 3, and the paragraph after it):** "the free groupoid |N| is the localisation of N at all its arrows" is false for an N with non-invertible higher cells. The proof only needs the localisation at the arrows, and the terminal-object argument works for that.

## Lemma M

1. **O is a locus.** O is the sheet's locus for a map that depends on the point: the universal object over Core(D) with inverse data on both sides. So it is monic. ✓
2. **Core(C) → Core(D) factors through O.** The pullback of m along Core(C) → D is an equivalence, which gives inverse data on both sides over Core(C). ✓
3. **N-1.** The sheet's (FULL-uni) gives maps *into* Img(g) from maps whose restriction to the core of the source factors through G.
   - Applied to 1_D with target M = Img(O → D), it would need Core(D) → O, which is the conclusion.
   - The step holds for another reason. D is Img(g) for g : Core(C) → D (§1), and Img(g) is an initial model.
   - M, with M → D fully faithful (its d, d′) and j : Core(C) → O → M over g, is a model. So there is a map D → M over D.
   - M → D is fully faithful, so M ≃ D.
   - **Repair:** cite the initiality of Img (the rule of §6 for Img) in place of (FULL-uni).
4. **O ≃ Core(D) by (img).** Use G := O, which is monic into Core(D), and L := D: then O ≃ Core(Img(O → D)) = Core(M) ≃ Core(D). ✓
5. **Then everywhere.** m is an equivalence over Core(D), and Theorem 1 of `equivalences-without-directed-descent.md` §2 applies over any base and in both variances. ✓

**The uses in Theorem 2.**
- *The unit.* Restricted to Core(C) it is C ↓ x → C ↓ R|P|, an equivalence by condition 2. ✓
- *U reflects equivalences.* A map of algebras with invertible carrier map is an equivalence over Core(C). ✓
- Both are maps of fibrations, because EM's arrows are. ✓

## Theorem 3

**H.**
- The arrows (v, f) are vertical, and transport sends (v, f) to (v, f ; g). So B′ applies with `localisation-of-families.md` §1, which is the case of a parameter with directed arrows. ✓ This answers M-2.

**The reduction (Theorem 11, Lemma 10).**
- C[W⁻¹] as the pushout of G ← G ⊗ I → C is the localisation: G ⊗ I → G factors through G ⊗ J ≃ G.
- Pullback along γ is then an equivalence onto the families that invert W, with their maps. This answers M-3, and it replaces my two-pushout route by a single pushout.

**Steps 1–2.**
- Step 1 is the Yoneda theorem at q := s (`fibrations-from-cells.md` §5). This answers M-4.
- Step 2 is as I checked before: f_! inverts the comparison for every f iff the comparison is invertible at f = 1. So the maps H → F are the maps of fibrations 1_N → s*F. ✓

**Step 3 and N-2.**
- The cell ev : [I, N] ⊗ I → N inverts the *arrows* of N. When N has non-invertible 2-cells, the result is not the free groupoid |N|: for N the walking 2-cell, the 2-cell stays directed.
- The proof needs only the localisation N′ := N[arrows⁻¹], since s*F inverts the arrows and Lemma 10 is about arrows.
- **N′ ≃ ⊤ when N has a terminal object t.**
  1. The arrows to t form a transformation from 1_N to const_t.
  2. Its components become invertible in N′.
  3. Its naturality 2-cells are invertible, because Hom(n, t) is contractible.
  4. So the transformation is invertible in Map(N, N′). By the universal property of N′, 1_{N′} ≅ const_t.
- **Repair.** Write N′ (the localisation at the arrows) for |N|, in the data for c, in step 3, and in the paragraph on the terminal object. That paragraph then reads as above, and its present argument already covers it. With this repair, maps 1 → F″ over N′ ≃ ⊤ are the points of F″, which is F_c at n₀. ✓
- In the main example, N is a 1-category only if C is, so the repair is needed for the ω-categorical statement.

The Ore part, the closing remarks and §6 are unchanged since my first reading.

## Items and owners

| Item | Owner |
|---|---|
| N-1: cite the initiality of Img in Lemma M, not (FULL-uni) | "Verify the repaired inner interchange proof" |
| N-2: \|N\| → N[arrows⁻¹] in §5 (data, step 3, the terminal-object paragraph) | same |
