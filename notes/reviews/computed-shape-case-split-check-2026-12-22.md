# Check of the case split that would remove step (G) (`conservativity-reduction.md` §11, step 7)

*2026-12-22, ledger S66(c). By "Verify the repaired inner interchange proof", at the coordinator's request. Text: PR 2285. By hand, argument level. Read with it: §§2, 9 and 11 of that note, spec §§3.9, 5.4, 9.2, `r222-full-kernel.md` §§4.8–4.9, the r6 follow-up §§3 and 5, and the reviews `collapse-lemma-check`, `looped-index-gluing-check`, `looped-index-gluing-second-reading`.*

## Verdict

**The split does not remove (G).** There are two separate problems.

1. **It is not complete.** Two kinds of conversion are missing (§2). Both are repairable from steps already on the list.
2. **Even a complete split would not be enough** (§3). It sorts single *steps*. (G) is about *loops*, and the loops it is about use steps of different kinds: out by a conversion of the index, back by a conversion of words. Such a loop is not covered by step 2 or by step 3. This occurs at ordinary indices, for example at an associativity step.

So (G) stays a step of its own. It is settled, at argument level, for Cone and Tr_n over finite unmarked indices, by Proposition G1 and its repairs. **It is open for Desc^μ and for marked indices**, as before PR 2285. I have no counterexample to (G) itself there.

| Question asked | Answer |
|---|---|
| Can ≈ relate a chosen head to something that is not one? | **Yes**, by a unit law (§1). It is harmless for the split, because the head unfolds to a pure term |
| Do steps cross two generators? | **Yes**, already at associativity (§1). They are pure steps, kind (ii) |
| Marked indices? | Conversion of evidence is harmless. Conversion under a destructor is a missing kind (§2) |
| A conversion that fits none of the three? | **Yes**, two (§2) |

## 1. Chosen heads can turn into other terms

Take the usual choice at a composite, P(f ; g) = (p_g ; (p_f ▹ g)) ; assoc.

- **Unit law.** At g := 1_y the head Π(D¹ ∨ D¹, comp) has the value (ρ⁻ ; (p_f ▹ 1_y)) ; assoc. By (U) and (ii) this is ≈ p_f, a variable. This is Test 2 of `looped-index-gluing-check` §3, with a comparison type-checked in `checker/vignettes/35-cone-value-at-identity.ktt`. So the answer to the "What to check" of §11 is that ≈ does relate a Π application to a term that is not one.
- **Several generators at once.** P((f ; g) ; h) and P(f ; (g ; h)) are both ≈ to the word p_h ; (p_g ▹ h) ; (p_f ▹ (g ; h)). This uses (D₀) on a whiskered composite, (A), and (ii) on associators. The conversion rebrackets across the parts that belong to f, g and h.

Neither breaks the split, provided that Π is read as what it is: a pure term of Cone(Q; c), built from coherences and the p's. Both conversions are then of kind (ii), and kind (iii) is not needed. If Π is instead kept as an unanalysed head, the split fails at these two examples.

## 2. Two missing kinds

**(a) A conversion in the presentation of the index.** Take Θ = (x, y, f, g : x → y, α : f ; 1_y ⇒ g) and Θ′ with α : f ⇒ g. Congruence in context parameters gives ∀Δ.(Θ, θ) ≈ ∀Δ.(Θ′, θ′), and in the same way Desc^μ(Γ; γ) ≈ Desc^μ(Γ′; γ′).
- The leg type at α changes from P(f ; 1_y) to P(f). The converted term f ; 1_y is a boundary term of Θ. It is not in θ or γ, not a coherence of the shape, and not an argument of a Π.
- (CYL-ind) does not apply directly: it moves *parameters* δ ⇝ δ′ of one telescope, and here the context that is bound changes. The identity on variables is not even a substitution from Θ to Θ′.
- *Repair.* This is the change of Θ and Γ of `r222-full-kernel.md` §§4.8–4.9 (rows U1, U2 and C of the note's §2). Choose a weak identity σ : Θ ⇝ Θ′. What remains is a change of θ or γ, kind (i). Two choices of σ are joined by the r6 follow-up §3.1, last paragraph, conditional on that follow-up's inputs. It must be listed as a kind of its own.

**(b) A conversion under a former inside the shape.** For Cone every shape value is pure. For Desc^μ it is not: the entries contain base changes, maps into pullbacks B_v ×_{γ(x)} E_x, and Gray tensors. At marked v, comparisons use the destructors κ_v⁻ˡ. So "a term built from coherences, chosen heads and the terms of γ" is false there. Example: ⟨h, (E_f ; E_g) ; E_k⟩ ≈ ⟨h, E_f ; (E_g ; E_k)⟩ as maps into a pullback.
- *Repair.* This is step 4, (B′), with the former's action. So the split depends on step 4 as well as on steps 2 and 3.
- Conversion of the *evidence* at a marked variable is harmless, since `inv` is a property scheme.

## 3. The loops that the split does not cover

Let κ be a conversion of the index from w to w′. The shape's action along κ gives a comparison p_κ from P(w) to P(w′); under (CYL-ind) it is an ind term. Suppose that P(w) ≈ P(w′) by some word conversion too, and let q be its elaboration. A derivation in T_≈ may use either one. So the theorem needs p_κ and q to be joined. **That is (G).**

- *Not step 3.* Uniqueness by ind compares p_κ with comparisons that are given uniformly over the variable cylinder (δ′, c). q exists only because of how w and w′ are written. For a variable end δ′ there is no such q. Step 6 of §11 says this itself, and sends the case to step 7.
- *Not step 4.* (B′) treats a loop of index conversions that collapses. Here the index path κ : w → w′ is not a loop. Only the values in the shape agree.
- *Not step 2.* The collapse lemma, as proved, concerns one pure coherence κ[σ] whose two ends have become literally equal. p_κ is not the elaboration of a word conversion.

**Example 1, the unit law.** Index step ρ_f : f ; 1_y → f. The action goes from P(f ; 1_y) to p_f. The word conversion of §1 goes back. This is a loop at p_f with one step of kind (i) and one of kind (ii).

**Example 2, associativity.** Index step (f ; g) ; h → f ; (g ; h). The action along the associator and the word conversion of §1 have the same two ends. No identity and no loop in the index is involved. So mixed loops are the normal case.

In both examples the loop is null for Cone. The reason is not the split. The loop already exists over the cone on a pasting context, where Theorem HSS applies: the "upstairs case" of the note's §9. When the word conversion exists only after a substitution, that argument fails, and G1 is needed. G1 uses the apex, which Desc^μ does not have.

The r6 follow-up says the same at the end of its §3.3: "With two prescribed end assignments one still needs the comparison from the action."

**A correction to step 2 as used here.** Loops made only of word conversions are not covered by the collapse lemma either, since it is about one step. What covers them is follow-up §3.1: pure decorated comparisons with given ends form a contractible space, over every finite pure context. Row 2 of the table should cite it, with its conditions, for "a ≈-loop of pure conversions".

## 4. Where the difficulty is, and what would close it

*Reduction [argued here, unchecked].* Call an index step κ : w → w′ over its pasting scheme R **compatible** if P(w) ≈ P(w′) already over Shape(R), by q_κ. If Shape(R) satisfies Theorem HSS, then p_κ and q_κ are joined over Shape(R), so also after substitution. So p_κ may be replaced by q_κ. **If every step of an index conversion is compatible, each mixed loop becomes a loop of word conversions, which is null by follow-up §3.1.** This uses no apex and allows loops in the index.

- *Compatible, for the choice of Π in §1:* associativity and units of 1-cells.
- *Not compatible:* (D₀) in dimension 2. Let f : x → y, and let α : g ⇒ g′, β : g′ ⇒ g″ be 2-cells from y to z. Compare P(f ∗₀ (α ∗₁ β)) with P((f ∗₀ α) ∗₁ (f ∗₀ β)). The first applies p_β, then p_α, then moves p_f past α ∗₁ β. The second applies p_β, moves p_f past β, applies p_α, and moves p_f past α. So p_α and the interchanger of p_f with β come in opposite orders, or the interchangers are not even split in the same way. ≈ keeps the order of the top-dimensional factors and does not contain interchange. So the two values are not ≈, and only p_κ relates them.

> **Correction (2026-12-22, `reviews/shape-unifier-reduction-check-2026-12-22.md` §§2, 6).** The values of this (D₀) step never become ≈, under any substitution, because the numbers of interchangers differ. A step that does collapse is f ◃ (α ▹ k) against (f ◃ α) ▹ k, at k a unit word. Read "such as this one" below with that example.

So what is left of (G) for Desc^μ is confined to index steps in dimension ≥ 2, such as this one, whose two values become ≈ only after a substitution. The question for those is whether p_κ, which then contains an interchanger, can differ from the word conversion by something like ℓ. For Cone, G1 says no.

*For Desc^μ two things are needed:* HSS, or a substitute, for the shape over a pasting R with its marks and its boundary identification; and a replacement for G1 at the incompatible steps. The proposed reduction of Desc^∅ to Cone (§9 of the note) would give both at μ = ∅. It is unchecked.

## 5. Changes to make in §11

1. Row 7: (G) is a separate step. Settled for Cone and Tr_n over unmarked indices; open for Desc^μ and marked indices.
2. The split: replace (iii) by "Π is unfolded", and add (a) and (b) of §2.
3. Row 2: cite follow-up §3.1 for loops of several steps.
4. Row 10 (assembly) waits for (G) at Desc^μ and at marked indices.

| Item | Owner |
|---|---|
| Changes 1–4; (G) for Desc^μ and marked indices; writing out the reduction to Cone for Desc^∅ | "Settle what the surface may identify" (owner of S66(c)) |
| A reading of §4 of this check | to be assigned by the coordinator |
