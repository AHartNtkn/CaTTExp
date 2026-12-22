# Check of `k-core-theorem.md` (ledger S90)

*Thread "Build comparison cells for closed binders", 2026-12-22. Version checked: main after PR 2300. Argument level, read line by line, starting with the steps that §6 says to check hardest. The reviewer has not worked on the cores before.*

**Verdict: CORRECT WITH FIXES.** The induction, the term, the homs of T_k and both applications of (EQ-pt) are right, and so are the three steps §6 says to check hardest. The theorem holds for every k ≥ 2 once the fixes below are made. None of the fixes needs SUB, so the conclusion stands that SUB can leave the kernel.

One fix (K1) changes a line of §1 and of §6. Every reduction to points goes through (Det), which is stated as "inv if inv over a generic point". The cited Lemma D⁺ only gives "inv if inv over Core(W)". Bridging the two needs (G-abs), which the note says it does not use. (G-abs) is in the target kernel and reads only `grpd_1`, so this costs nothing in rules, but the tools table and §6 are wrong as written.

## K1. (Det) at a generic point needs (G-abs)

- **What is used.** §1 states (Det) as follows: a preserving map of cocartesian fibrations over S is `inv` if it is `inv` over a generic point of S. It is used in T1, in T2, in the full-faithfulness lemma of §5, and in Lemma 2 item 8.
- **What is cited.** `rule-replacements.md` B.2, Lemma D⁺, assumes an *inverse over V := Core(W)*. That is a family over the groupoid Core(W), not a statement at one point variable x : ⊤ → W. The other notes that use (Det) state it at *groupoid* points U → W (`truncation-from-homs.md` Prop. 2′, `low-cores-higher-cuts.md` §0).
- **Why "by substitution" does not bridge them.** §0 says that statements about points hold at groupoid-parametrised points "by substitution". That is not a substitution: a derivation in Γ, x : ⊤ → S has no instance at x := u : U → S. FULL turns pointwise facts into facts at maps only through (FULL-mark) at maps. After (EQ-pt) that is derivable only for marks (x ; α) `inv` with α `ps` (`collage-rule.md` §5, Corollary). The marks here are "(P_x → K_x) `inv`", on maps between fibres, and they are not of that form.
- **Why (EQ-pt) alone does not give it.** I tried. For a ↦ a_w `inv` at a generic w, the points premise holds. Full faithfulness reduces, by the hom formula of a cocartesian fibration, to the same statement one level up: hom maps over Hom_W(w, w′), `inv` on fibres at generic points. That regress has no base without a coinductive principle.
- **Repair.** Spec §6.10's example of (G-abs): "a map over G with an inverse at the generic point has an inverse over G", by two uses of (G-abs). Apply it at G := Core(W) to get Lemma D⁺'s premise, then use Lemma D⁺ (or D⁻ for Det°). This is how `rule-replacements.md` B.3 step 1 and `collage-rule.md` §4 step 6 already do it.
- **T2** then follows from (G-abs) directly, at G := B. The statement "C_kS is the total of the C_k(S_b)" is not needed for the detection, only C_jB ≃ B, for the base-change form of H_k. C_jB ≃ B itself follows from the `grpd_1` datum of B, then σ* monic, then T0.
- **Edits.** In §1, replace "SUB, (G-abs), (GLB) … are not used" by "SUB, (GLB) and `grpd_k` for k ≥ 2 are not used; (G-abs) is used, only through (Det) and T2". In §6, add (G-abs) to "No use of SUB" as the only abstraction rule used. (G-abs) reads `grpd_1` only (`grpd-k-cotensor.md` §5), so moving `grpd_1` to the cotensor datum does not affect it.

## K2. T1's fibration claims are not instances of input 1

T1 needs three things:
- C_kS → S, by the 0-target, is cocartesian, and over a fixed target it is cartesian by the source;
- its fibre over (s, s′) is C_m(Hom_S(s, s′));
- the same holds for E = C_kS ×_{C_kZ} C_mZ.

Input 1, as written, is about commas p ↓ S. C_kS for k ≥ 2 is not a comma.

The claims are true. I checked them at levels 1 and 2 with both lax directions, and the transport along g : t → t′ is whiskering by g. The doubly fixed fibre is the hom formula for lax cotensors by a suspension, which is the computation of `dj-over-l.md` §12.1, Lemma A, with Dᵏ = ΣDᵐ in place of I. That E is a fibration needs Fib(S) to be closed under pullback along preserving maps. That fact is not among the rules that conclude `cocart` in spec §9.2 (DESC₀, LOC-fib, DJ-cocart_L, base change, identities).

**Edit:** add both as inputs to §6, with Lemma A as the source of the first. The same applies to the full-faithfulness lemma of §5, at k = 1, where [I, J] *is* the comma 1_J ↓ J, so input 1 covers it.

## K3. Two unstated steps in Lemma 2 (k ≥ 3)

- **Item 4.** "S is nonempty" is not an `inv` mark on a canonical cell, because it is an existence. With the bound N it becomes one: the finite meet ∧_{i<N} σ(i), defined by ℕ-recursion on N from a meet I × I → I, lies over 0. State this, and say where the meet map comes from. The connection m of spec §9.0 (Lemma G0) is a map I ⊗ I → I, on the Gray tensor, not on the product. A meet on I × I needs its own line, for example the map out of the INIT presentation of I × I.
- **Item 6.** The least index i(x′) and the case "σ(i) over 0 or 1" are functions of *points*, and they are not stable under arrows of Č_a, because arrows can move an entry from 0 to 1. So the case split is made at points and then assembled:
  - over Core(Č_a)², i is functorial, because `inv` arrows of Cyl lie over identities of I;
  - FULL over the coproduct ⊤ ⊔ ⊤ handles the two cases, and (G-abs) assembles them, as in K1.

  This does not change the conclusion, but "decidable, so" is too short.

## Checks asked for

**The induction on k.** Nothing at level k is used before it is proved.
- Proposition 1 at k uses Lemma 2, which uses ABS(m) only on Λ_a, Λ_A ×_A Core(A) and the homs of Z.
- T1 lowers k by one, and is applied at m only when m ≥ 2.
- Lemma 3 uses Proposition 1 at k. Proposition 4 uses Lemma 3. §5 uses Proposition 4.
- The proof never reads `grpd_k` for k ≥ 2, nor `grpd_m` of T_m. Where one would expect it, it uses (tail) at m.
- `grpd_1` is read in three places: by T0, to get C_jB ≃ B; by (G-abs), after K1; and in K := T_{m}(H) as an `acc` source of e, which needs only the `acc` clauses for colimits and μ.
- The T_k term needs no `grpd_k` on its sort or its parameters, so (O-init-g) at k is not used inside its own proof.

**The homs of T_k, and κ at the ends of the arrow (§4).** Correct.
- *Step 1, the gluing D_n(i y) ≃ D_{n+1}(y).* It needs i^{n+|x|} i ≅ i^{n+|x|+1}. Compatibility of d with σ needs the path of i^{n+1} = i ∘ iⁿ to be the cocone cell at iⁿ followed by the path of iⁿ. That is exactly left multiplication in M_q (`low-cores-higher-cuts.md` §1). Compatibility with the gluing needs iⁿ i ≅ i iⁿ in M_q, with its paths. A map out of Q(D, σ) needs one more cell, on σ, and M_q supplies it. So Step 1 holds given input 4.
- *The retract.* d ∘ enc ≅ 1 is right, by (tr-map) and the transport of the identity. Enc lies over Hom_Y because d does. Only that composite is used, and Step 3's monicity argument closes the other side.
- *Step 2, s r ≅ σ.* (φ, φ̃) is an arrow of the pseudo pullback X ×_{ℕ×Y} X from (i^{n+|y|}x, i^g j c) to (i^{n+|x|}y, i^g j c′). Its 2-cell comes from r φ being a lift over Hom_Y.
  - These two points are the ones s uses for its κ-corrections. So the naturality cell of κ at (φ, φ̃) joins i φ to s r φ with no further correction, as the note says.
  - That cell is `inv` by the same Gray-component argument as T0, with (INV-fac).
  - The note is right that shifts of κ(x, i^{|x|} j c) would not do.
  - Write "i^{|x|} j c" for "i^{|x|} c" throughout.
- *Q(K × ℕ, 1 × succ) ≃ K* and Step 4 use "products preserve colimits". That is spec ch. 9's F8, derived (§9.6 row). Cite it.

**(EQ-pt) as stated.** Both applications match the rule of `collage-rule.md` §0.
- *First premise.* It is the comparison into (J × J) ×_{W×W} [I, W] with the lax cotensor. The full-faithfulness lemma of §5 gets it from the homs. The lax cotensor is what makes the fibre over fixed ends the whole hom, with its directed cells. With the pseudo cotensor the fibre would be the hom's core, and the lemma would not give the premise.
- *Second premise.* It is at a point variable w : ⊤ → W, which is what the rule asks for. (mono) projects w to (z, z′, γ), and (lift) lifts h w. No groupoid point is needed here.
- *(mono)'s "the cells γγ⁻ ≅ 1 lift, since the homs of T are monic".* This holds, but monicity in the sense used (Δ `inv`) is what gives it. The point (u u′, 1_z, the cell) of Hom_T(z, z) ×_{Hom_Y} Hom_T(z, z) lifts through Δ⁻¹. Say so, because "monic" alone reads as uniqueness only.

**The five inputs of §6.**
1. *Commas are cocartesian (DJ-cocart_L).* Exists: `dj-over-l.md` §12.2, a sketch that has been independently checked. It covers s ↓ S, Λ, G and D. It does not cover C_kS (K2).
2. *(LOC-fib) at a finite graph of preserving maps.* The spec rule localises one fibration at a vertical family. The graph form, used for Cyl, Q(L, τ) and Q(D, σ), is derivable: glue the diagram over ⟦Γ⟧ × A by DESC₀, then localise at the graph's arrows, which are vertical over A and stable under transport. Add that sentence.
3. *ℕ\(–) and FULL keep the (CF-hom) tower.* This is a sketch, as the note says. ℕ is `grpd_1`, so ℕ\F → ℕ\A is a fibration if products of fibrations over a discrete index are, then pulled back along the diagonal. Item 4 also needs K3's meet.
4. *Iterates in M_q.* Exists: M_q is the endomorphism object X\X (spec ch. 8) over T, and ℕ-recursion into it gives what Step 1 needs (above).
5. *(EQ-pt).* Checked (`reviews/eq-pt-check-2026-12-22.md`).

**Also checked and correct.**
- T0, T3 and T4.
- Proposition 1 from Lemma 2, including transport of the identity in step 3.
- Lemma 2 at k = 2.
- Lemma 2 items 2, 5, 7 and 8. Item 7: e → τ x and e → j p x are both in 𝒲, naturally in x, and p j = succ × 1.
- Lemma 3 items 1–5. Lambek's unfolding gives X₀ ≃ A, and the ℕ-recursion into Full(ℕ; …) is correct.
- §5's (tail), and the datum of `grpd_k`, which is the telescope of `grpd-k-cotensor.md` §1 with s := (σ*)⁻¹.
- The test at Y = D².

## Consequence

With K1–K3, the theorem holds at argument level, with inputs 1–4 as sketches. The only abstraction rule it uses is (G-abs), so SUB's k-cores can be replaced by T_k as planned. The spec's tools list for §6.9 should then name (G-abs).
