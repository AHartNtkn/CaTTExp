# Independent check: (T-hom-pt) as a lemma

*2026-12-22, by "Verify the repaired inner interchange proof", at the coordinator's request. The object is `notes/rule-replacements.md` Part B. DESC at v = − (spec §9.2) is taken as given. By hand, argument level. No term was run in a checker.*

## 1. Verdict

**PASS. (T-hom-pt) is a lemma, and the edits of B.4 can be made.** Every step uses rules that are in the spec. No use of (T-hom-pt) needs more than the lemma gives. The lemma has the same range as the rule: every context Γ, every C, every n ≥ 1.

Five points of wording (W1–W5) do not affect the proof. W1–W3 are applied to the note. W4 and W5 are for the spec edit.

| Step | Result |
|---|---|
| B.2 step 1, P₁ ≃ W | correct (§2) |
| B.2 steps 2–4 | correct; the rules used are listed more fully (W1) |
| B.3 step 1, the use of (G-abs) | correct; it uses the datum of the premise as well as its filler (W2) |
| B.3 step 2 | correct |
| B.3 step 3, the source pole | correct, with both restrictions (W3) |
| B.3 steps 4 and 5 | correct |
| Circularity | none (§5) |
| Uses of the rule | all covered (§6) |
| Generality | the same; two remarks on witnesses (§7) |

*What it inherits.* The proof is as good as its inputs, which are argued and checked by hand: Lemma E and Lemma F of `truncation-from-homs.md` §2.2, the fibrewise cotensors of `truncation-of-initial-models.md` §5.3 (Proposition E, step 3), and the symmetry D of `kernel-duality.md`.

## 2. Detection (B.2)

**Step 1.** Let j : W × D¹ → P₁ and k : V → P₁ be the legs, and let α be j read as a cell i₀ ⇒ i₁.
- *α is ps.* A cell between maps is ps when it factors through W × D¹, and it does.
- *α is `inv` at a point variable w.* (SUB-uni) applies to w : ⊤ → W. Its premise is a generic level-1 cell of 𝒦(X, ⊤), and that is `inv`. So w ≅ v ; ι. Then w ; α is conjugate to v ; (ι ; α), and ι ; α ≅ k ∘ pr is constant along D¹.
- *(INV-pt)* has its side condition, since W, P₁ and α do not mention w. So α is `inv`, and i₀ ∘ pr ≅ j. Since the merge into (FULL-mark) (spec §3.3), (INV-pt) is a derived form that concludes `inv` *by evidence*. That is enough. Every later use is an inverse taken by (DES), a mark in a gluing datum, or a premise of (S-conj) or (FULL-uni), and all of these accept evidence.
- *The equivalence.* Let q : P₁ → W be induced by pr and ι. Then q ∘ i₀ ≅ 1. For i₀ ∘ q ≅ 1 the pushout asks for a cell on each piece and agreement on V × D¹. On W × D¹ take the cell just found. On V take the gluing cell i₀ ∘ ι ≅ k. Both restrict to cells between maps that factor through pr : V × D¹ → V. Restriction along pr is full on such cells, so agreement can be read at the end 0, where both are the gluing cell. The note leaves this out, and it holds.

**Step 2.** cof(F) over D¹ is DESC₀ at one unmarked arrow. The maps cof(F) → cof(F′) and F′ × D¹ → cof(F′) are DESC₁ at the same *partial* marking. Its side condition holds: the first has the preserving component a, the second has the map to ⊤, and the comparisons are `inv`. The fibration data on cof(F) → W × D¹ is Lemma E. Its (CF-hom) tower is given by one clause that repeats at each level, which is how the other derived fibrations give theirs.

Lemma E uses that two parallel arrows between maps V → ⟦D¹⟧ are isomorphic, for a generic V. This has the finite proof of `truncation-of-initial-models.md` §5.2, by the meet on ⟦D¹⟧. So neither (T-hom-pt) nor (O-pd) enters.

**Step 3.** P₁ is a pseudo pushout, so DESC₀ applies at μ = all. The gluing datum over V × D¹ is an equivalence of fibrations, so it preserves cocartesian cells. The composite W × D¹ → P₁ ≃ W is pr, so the glued fibration pulls back to N × D¹.

**Step 4.** The generic family of arrows of F × D¹ along D¹ is cocartesian. A preserving map sends it to a cocartesian family, whose component in N lies over an identity of W, so it is `inv`. No second point test, over F, is needed.

**W1.** For Lemma D⁻ the note says that the gluing of maps used in Lemma F is DESC_{≥1}^− at μ = all, which is derived. The gluings over D¹ are at a partial μ. There DESC₁^− is one of the four *primitive* entries of v = −. It is in the kernel, so nothing breaks, but the list of rules has to name it.

## 3. The three steps over C (B.3, steps 1–3)

**Step 1.** Let H := Hom_C(p ; ι, q ; ι) at g = (p, q).
- *The cell d_g ∘ r_g ≅ 1.* At the universal pair (u, v) of n-cells of H with source f, it is a cylinder from (1_f, 1_f) to (u, v). Its side at the target end is u. The half at u is a degenerate cylinder on u, and the half at v is the filler u₀ → v₀ of H. The cylinder is `inv` only if u is, and that comes from the `grpd_n` datum of H, by (T-inv) at level n of a `trunc (n − 1)` object. **W2:** the note names only the filler.
- *(G-abs)* applies: G is `grpd_1` by (T-lim) and (SUB), and G, E_G and P′ do not mention g. The fibre of P′ over g is P′ ×_{E_G} (E_G)_g. A section of it is a pseudo cell from (d ∘ r)|_g to the inclusion that is `inv` at points, which is what the premise gives. (`ps` comes from `inv` by the evidence form `inv(e)`, spec §3.7.) The marked cotensor is the right one here. With the lax one, (INV-pt) would lack its ps premise.
- *One use is enough,* since d and r ∘ d ≅ 1 are given over all of C.
- The inverse is d, which is over G. If the cell d ∘ r ≅ 1 is wanted over G too, it is corrected in the usual way, because G is a groupoid.

**Step 2.** Over Core(C) × C, E and B are the fibrewise cotensors of the outgoing comma Core(C) ↓ C by ∂Dⁿ⁺¹ and Dⁿ⁻¹. A lift for V ⊗ A is the lift for the parameter V ⊗ A, precomposed with (V × D¹) ⊗ A → (V ⊗ A) × D¹. This is natural in A, so r preserves the cells. Core(Core(C) × C) ≃ G follows from (SUB-uni) in both directions.

**Step 3.** D exchanges the poles of [⟦Dᵐ⟧, C]. It also exchanges u₀ with v₀, and the source n-cell with the target n-cell. **W3:** so the D-image of "r preserves the cocartesian cells over the target pole" is a statement about the *target* restriction over the source pole. Over the target pole the statement holds for both restrictions, by the naturality in A above. So over the source pole it holds for both, and r is covered. The pullback of r along Core(C) → C in the source pole is the r of step 2 as a map of total objects, so its inverse is the one that Lemma D⁻ asks for.

## 4. The filler and the cell clause (B.3, steps 4 and 5)

**Step 4.** The cell d ∘ r ≅ 1_E at the universal pair has two halves, c_u : 1_f ⇝ u₀ and c_v : 1_f ⇝ v₀, with a common boundary cylinder b. That cylinder is `inv`, but its component on f need not be an identity. So c_u and c_v give an `inv` cell between u₀ and v₀, each whiskered by the same cells of b. Those cells are `inv`, and cancelling them with (DES) gives u₀ → v₀ of level n + 2. This is the type of fill_C.

**Step 5.** For a generic level-(n + 1) cell γ in 𝒦(X, C), the pair (γ, γ) : X → E gives a cylinder from 1_f to γ with all cells `inv`, the top cell included. This is what (S-conj) asks. (SUB-uni) at 1_C with n empty levels has one premise, on a generic cell of level n + 1, and accepts evidence. So C → C^{≃(n+1)} and its `inv` cell exist, and they are the `grpd_{n+1}` datum. (SUB-tail) and (OBJ-k) then give every higher level. Step 5 does not use fill_C beyond step 4, and step 4 does not use the datum of C.

## 5. No circle

(SUB), (FULL), (G-abs), (INV-pt), (S-conj), DESC and (DES) have no `trunc` in their statements. The only truncation facts used are the premise and the poset property of ⟦D¹⟧ (§2). DESC-univ^− and DESC_{≥1}^− at μ = all are derived with (LOC-fib) and free fibrations, which do not use truncation either.

The proof does not go through at n = 0, as it should not: r then has no map to C × C, and ⟦D¹⟧ is a counterexample.

## 6. Every use of the rule

I searched the spec, the notes, `checker/`, `rocq/` and `archive/agda/src/`. The rule is in no checker, and no Agda or Rocq module refers to it.

| Use | What it needs | Covered |
|---|---|---|
| Theorem P, step 6: (O-pd) (`truncation-of-initial-models.md` §5.1) | S = ⟦Γ′⟧, homs at two generic points, from FULL. n ≥ 1 | yes |
| T-graph, T-loc (spec §9.4) | the same at n = 1 | yes |
| (T-hom⁻), n ≥ 1 | the relative premise pulled back to points | yes. At n = −1 and n = 0 it does not come from (T-hom-pt), before or after |
| Homs of homs | C := Hom_C(x, y) in the context Γ, x, y. The conclusion there is the premise one level down | yes: Γ is arbitrary, and the premise accepts a datum |
| C in a family: C depends on a point variable g, or on other variables of Γ (`kernel-soundness.md` §44.3) | Γ contains g | yes. The constraint of §6.10 is met, because the term is built from formers that meet it |
| Points x, y : ⊤ → C, with C = ⊤ or C without points | no exception at ⊤ | yes. The premise is the same as the rule's |
| (D2), "⟦D²⟧ is `grpd_3`", in Lemma M | (O-pd) at n = 2 | yes, and the lemma does not use Lemma M |
| `kernel-duality.md`, invariance under D | the statement only | yes |
| C5⁺ row 18 and the span line in §32 | the statement as a clause | still valid. They are no longer needed once the clause is read as this lemma |

Relative `trunc n` over a base has no (T-hom-pt) rule, and no text uses one.

## 7. As general as the rule?

Yes. Γ, C and n are as in the rule, and all the terms used commute with substitution. Two remarks on what is produced:
- **W4. The mark is a datum.** The lemma gives the `grpd_{n+1}` *datum*. The rule also makes the bare judgment `C grpd_{n+1}` available for a C that is not of a known form. A premise that wants the bare mark can take the datum by evidence (spec §3.2, (S-sub)), so nothing is lost. The clause stays useful as a shortcut, like (T-init)'s.
- **W5. The witness.** The term depends on the premise's witness, that is on the filler and the datum of Hom_C(x, y). The symbol `trhom_C` shows only C. While the checkers read the clause this does not matter. When the elaborator builds the term, the symbol should display that witness, as `abs` displays its type. Two choices of witness give fillers that are joined by an `inv` cell, by (T-fill) one level up.

## 8. For the edits of B.4

Besides the places that B.4 lists, these call the rule primitive: `truncation-of-initial-models.md` (the table before §5.1, and §§5.1, 5.3), `truncation-from-homs.md` (§8.4 and the outcome in §9.2), and `kernel-soundness.md` (the paragraph on assumptions that are not gaps in C5⁺). The request `archive/conjectures/retired/semistrict-surface-heads-r7.md` lists the rule among the kernel's rules. That stays correct, since a derivable rule may be listed, and the request should not be changed for this.
