# Reading of `k-theory-additivity.md` §1a (Theorem 1b) and §4 (localisation)

*2026-12-23, "Get the groupoid core by comprehension", at the coordinator's request. Read against today's sheet, `objects-from-homs.md` §2.2, `filtered-colimits-finality-lax-adjoints.md` §1 and my earlier reading of K-1 (`span-functor-reading-2026-12-23.md`).*

## Verdict

| Part | Verdict |
|---|---|
| §1a, Lemma R | **holds** |
| §1a, Theorem 1b, steps 1 to 4, 6, 7 | **hold** |
| §1a, Theorem 1b, step 5 (the fibres) | **holds when every endomorphism in T is an identity.** In general there is a gap (**A-1**). This covers Corollary 1c, T = ⟦D¹⟧ and [2], and so §§2 and 3. It does **not** cover §4 step 2, where T = Δ |
| §1a keeps what I verified for K-1 | **yes.** At T = ⟦D¹⟧ the locus "second leg vertical" is the locus S I checked, case by case, and the transport is the same |
| R-1 (non-invertible 2-cells) | **not yet in.** One clause, **A-2** |
| §4, Lemma 7 | **holds** |
| §4, Lemma 8 | **holds** |
| §4, Lemma 9, steps 3 and 4 | **hold**, given A-1, A-3 and A-4 |

So localisation holds at argument level once Theorem 1b is available over Δ (A-1). Everything else in §4 checks.

## 1. §1a

**Lemma R** ✓. g monic makes L_S → L monic, so lifting L′_{S′} → L to L_S is a property. By (cells), lifting every cell is enough, and that is the hypothesis on homs.

**Theorem 1b.**
1. *Pullback along a vertical arrow* ✓. Maps from z over σ into w ×_x u are maps into σ\*θ\*w and σ\*u that agree in σ\*θ\*x. The arrows of T agree with no data, because the homs of T are sets. So this is σ\* of the pullback in the fibre, because σ\* preserves pullbacks.
2. *Composition* ✓. The pullback exists by 1, and the second leg is a composite of vertical arrows.
3. *s ∘ –* ✓. t ×_x u is defined by 1, and its arrow to d is vertical.
4. *2-cells are maps of spans* ✓.
   - z ↦ M/ᵛ(z, x) is the free covariant fibration over M on (M_t)/x.
   - A modification is a limit over ((M_t)/x)ᵒᵖ. It is its value at the last object x, which is a map u → u′ over x and d.
   - θ adds nothing, because such a map lies over an identity.
6. *Cocartesian lifts* ✓. Every u → x over θ is one vertical u → θ\*x.
7. *Transport* ✓. w ×_y θ\*y = θ\*w.

**A-1. Step 5 fails when T has endomorphisms other than identities.**
- *What step 5 claims.* For z in M_t, restricting M/ᵛ(–, x) to M_t gives M_t/(–, x). That is false in general. A span z ← t₀ → x in M/ᵛ(z, x) has t₀ → x vertical, but its left leg t₀ → z can lie over any endomorphism σ of t.
- *The correct restriction.* The restriction is the sum over σ in End_T(t) of the functors z ↦ M_t/(σ\*z, x).
- *Why Lemma R then fails.* Its hypothesis on homs is wrong. A 2-cell between restricted s ∘ – and s′ ∘ – is a family with one component for each σ.
  - Example: T is the monoid {1, e} with e² = e, and the family is constant (e\* = id).
  - Then the 2-cells in Fun(M_t, B) are *pairs* of maps of spans, while those of N are single maps.
- *What is not affected.* The statement is probably still true; the gap is in the proof. For a poset T the sum has one term, so Corollary 1c and its use in §§2 and 3 are fine. The same holds for every T whose endomorphisms are identities.
- *What is affected.* Δ has non-identity endomorphisms (n ≥ 1), and so does Δ × [1] for A-4. So §4 step 2 is not covered.
- *Repairs.*
  - (a) *Semi-simplicial.* Run §4 over Δ_inj. Its only endomorphisms are identities. Steps 2 to 4 and Lemma 9 use only face maps. This adds one lemma: Δ_injᵒᵖ → Δᵒᵖ is final for colimits of groupoids (HTT 6.5.3.7). It goes by Quillen's Theorem A: each comma category is the category of the surjections out of [n] and the injections into them, and it has to be shown weakly contractible.
  - (b) *Keep T general.* In step 5, compare by i_! : Fun(M_t, B) → Fun(M, B) in place of restriction. Here i_! is the free covariant family along i : M_t → M. It sends M_t/(–, x) to M/ᵛ(–, x) on the nose, and s ∘ – to s ∘ –. So Lemma R applies with L′ := Fun(M_t, B), and the hypothesis on homs holds by step 4 and the Proposition of `objects-from-homs.md` §2.2.
  - *What (b) leaves.* It still has to show that x ↦ M/ᵛ(–, x) is monic in Fun(M, B). Step 4 needs this anyway, and today it is derived only by restricting, as in step 5.
  - *Recommendation.* (a) closes §4 today. (b) is the general statement. Rule 4 asks for (b), with (a) as the fallback if monicity over M resists.

**A-2 (= R-1).** N has maps of spans as non-invertible 2-cells (step 4). Step 6 checks the cocartesian condition on spans only. Add: "and maps of spans correspond in the same way, because a map u → u′ over x and d lies over an identity, and so factors through θ\*x in one way." The header's remark that Span(C) is later cut to its core does not cover this. N is built before the core is taken.

**One construction, not two.** At T = ⊤, Theorem 1b *is* `objects-from-homs.md` §2.2: M = C, every arrow vertical, M/ᵛ = C/. Two citations still have to be made, and I have made them in this PR:
- §1a cited the review file for the Proposition. It now cites `objects-from-homs.md` §2.2, where the Proposition now lives.
- `objects-from-homs.md` §2.2 now says that functoriality, and families over T, are Theorem 1b of `k-theory-additivity.md`, with this as the case T = ⊤.

## 2. §4

**Lemma 7** ✓.
- An arrow over an isomorphism of C is in W, because W is the class of the arrows that p inverts (p is exact).
- So the cospans b → x ← b′ in F_c are the arrows b → x over the given identification, indexed by (b′ → x) in W.
- By (universal) and the first formula, the free groupoid on this category is the fibre of an equivalence, so it is ⊤. That is finality of the diagonal, by Quillen's Theorem A.
- Then |F_c| ≃ |F_c| × |F_c| by the diagonal (|–| preserves products), so |F_c| is a proposition, and it is merely inhabited. ✓

**Lemma 8** ✓.
- *F_c is filtered* in the sense of `filtered-colimits-finality-lax-adjoints.md` §1.
  - Coc(s) has the pushout as its first object. Its legs are in W, and the map from it to any completion lies over an isomorphism, so that map is in W too.
  - |F_c| ≃ ⊤ is Lemma 7. Cite it there: the definition asks for it.
- *Adding a vertex at the end of an arrow.*
  - Projecting to the old lift is a contravariant fibration. The cartesian lift keeps b_y, with the identity, which is in W.
  - Its fibre depends only on the lift b of x.
  - y₀ ↓ F_{dy} → F_{dy} is final, by Corollary 3.1 there, and y₀ ↓ F_{dy} is (B_W) under y₀. So the first formula gives ⊤. ✓
- *Adding a vertex at the start of an arrow:* dually. ✓
- *The conclusion* ✓. A map to the groupoid Core Fun(Z, C) is a fibration of both variances, so contractible fibres give the equivalence.

**Lemma 9** ✓. N_m Span(B_n) ≃ Core Fun(Z_m, B_n) by the Segal condition, and that is N_n(B^{Z_m}_W). The face maps of N_• Span(C) compose by pullback. A map of cospans that is in W at each point induces a map of pullbacks that p inverts, so that map is in W.

**Step 3** ✓.
- i ⊣ ev₀ and q ⊣ j, so Corollary 5 applies. q ∘ i ≡ 0.
- The fibre of |Span(B_n)| → |Span(A_n)| is connected. Its π₀ is a quotient of π₁|Span(A_n)|, which is covered because the map is split.
- So the equivalence after Ω deloops.

**A-3.** "A_n := Fun([n−1], A), the first face divides by a₁" is not a family with restrictions as transports, which Theorem 1b asks for. Take Waldhausen's model instead: S_n A ⊂ Fun(Ar[n], A), the gapped diagrams with bicartesian squares. Its faces and degeneracies are restrictions. It is equivalent to Fun([n−1], A) by its first row. Then q is b ↦ (b_j / b_i)_{i≤j}, which is natural on the nose.

**A-4.** Steps 3 and 4 use maps of families: q_• : B_• → S_• A, and A_• → B_• for the inclusion. Theorem 1b gives these when it is taken over T × [1]. Say so. Over Δ × [1] the caveat of A-1 applies, and over Δ_inj × [1] it does not.

**Step 4** ✓. This is the step that leaves the published outline.
- E_n := |Span(B_n)| → Y_n := |Span(S_n A)| is a cartesian transformation over Δᵒᵖ.
  - On the fibres over the base point it is the identity of |Span(B)|, since θ\* ∘ i_n = i_m.
  - The Y_n are connected, since x ← 0 → 0 joins x to 0. So it is an equivalence on every fibre.
- (effective) at ≡ makes the family descend to |∫Y| = Y_A.
- (universal) identifies its total object with colim E_n, which is |Span(C)| by Lemma 9.
- The fibre over the base point, which comes from Y₀ = ⊤, is E₀ = |Span(B)|.
- The map |Span(B)| → |Span(C)| obtained this way is |Span(p)|, because Lemma 9 identifies the colimit by p. Say so in the text.
- At B := A, W is all arrows and C = 0, so |Span(A)| ≃ ΩY_A. The map of sequences has the identity on Y_A, and boundary maps are natural, so the boundary of (1) is the inclusion composed with that equivalence. ✓
- This is descent for a cartesian transformation of simplicial groupoids, which the sheet gives. It needs no π₀ condition (no Bousfield–Friedlander), only connected Y_n for the cartesian squares.

## Items

| Item | Owner |
|---|---|
| A-1: Theorem 1b over T with non-identity endomorphisms, by (b), or §4 over Δ_inj with the finality lemma, by (a) | "Check the strict inner interchange proof" (author of the note) |
| A-2: the clause on maps of spans in step 6 | the same |
| A-3: S_• A in Waldhausen's model | the same |
| A-4: maps of families via T × [1]; Span(p) named in step 4; cite Lemma 7 in Lemma 8 | the same |
| Citations so that `objects-from-homs.md` §2.2 and Theorem 1b are one construction | done in this PR |
