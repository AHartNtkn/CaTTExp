# Independent check: (DESC-tr) from finite descent and initial models

*2026-12-22, by "Verify the repaired inner interchange proof", asked by the thread "Verify coherence for homwise Steiner diagrams". The object is `notes/archive/truncation-descent-derivation.md` (PR 2126). By hand, argument level. No term was run in a checker.*

## 1. Verdict

**CORRECT WITH THREE FIXES. (DESC-tr) follows from the rules listed there, so the clause can become a lemma and no request is needed.** I tried to break the four places of its §8, and the idea survives at each. Three statements are wrong as written. Each has a short repair with rules already in use, and all three are applied to the note.

| Item | Verdict |
|---|---|
| Signature of §2 against spec §9.3 | well formed. **F1:** the mark on the sort must go, and (O-init-g) does not replace it |
| (C1)–(C4), (S1), (S2) | correct |
| (U) at level 0 | correct, for every base B and every source object |
| (U) at higher cells | **F2:** the reason given is not enough. A better one is available |
| Lemma T | correct, homotopies included |
| §4, Tel(Y) is the truncation | correct |
| Lemma E | **F3:** the map δ does not express relative truncation. With the right δ the induction works, also for n-categorical fibres |
| Lemma F and gluing of maps | correct, given F2 and F3 |
| Circularity | none |

## 2. The signature (F1)

- X^S_ℕ × S is `acc`: a cotensor by a fixed object, a finite limit and a product. The target X is `lim`. The sort lies over the fixed object ℕ.
- *Base parts.* ℕ is a set and S is connected, so X^S_ℕ at the base model is ℕ^S ×_{ℕ^S} ℕ ≃ ℕ. The parts are 0 ∘ !, succ, succ ∘ pr, and the identity cell between two maps ℕ × S → ℕ. That cell is `inv`, as the mark on r asks.
- (PW) concerns only the lax-level clause of INIT. The proof uses INIT-J1 and J2 only, once F2 is applied.

**F1.** The note lets the sort carry `grpd_1` when Y is a groupoid, and says that (O-init-g) gives the same without the mark. Both halves fail.
- *With the mark* the models must be groupoids over ℕ. In (U) the model is F ×_B T, and F may have n-categorical fibres. So (U) could not be applied to the marked T(Y).
- *(O-init-g)* excludes cell variables (`object-marks.md` §7), and Δ_Y has the cell r.

*Repair.* Leave the sort unmarked. For a groupoid Y, T := T(Y) is a groupoid, because Core(T) is again a model:
- y factors through Core(T) by (SUB-uni), since Y is `grpd_1`. The map i restricts.
- Core(T)^S_ℕ is a groupoid, so h restricted to it factors.
- r lifts by (SUB-cons), being `inv`.

INIT gives s : T → Core(T), and ι ∘ s is a model endomorphism of T, so ι ∘ s ≅ 1 by INIT-J2. That is the `grpd_1` datum of T. This is the argument of `grpd-datum.md` §4, which already allows `inv` cells through (SUB-cons). Tel(Y) is then a groupoid by (O-colim).

## 3. The universal property (U)

**Level 0.** The dependent step is right. Over (f, t), with f a sphere in F over the sphere t in T, a pair (h_F, r_F) is a value v over h(t) with paths f(s) ≅ v over r(s), natural in s. The value and the path at s₀ determine each other. The rest of r_F compares two spheres of F with the same image in B and the same value at s₀, and S-locality makes them equal in one way. So the space of pairs is contractible, and sections that are model maps are the same as extensions of g. Neither B nor Y has to be a groupoid. This matters, because §6 uses (U) at Y := η*F, which need not be one.

**F2.** For cells the note says to "apply this with W ⊗ Dᵏ for the parameter". A cell of level k between maps Tel(Y) → F is a map on Tel(Y) ⊗ Dᵏ, and Tel(Y) ⊗ Dᵏ is not the telescope of anything given. INIT's lax-level clause would need (PW), which has not been checked here.

*Repair: use a cotensor in the target.* k-cells over B between maps into F are maps into [Dᵏ, F]_B := [Dᵏ, F] ×_{[Dᵏ, B]} B. It is S-local over B when F is. Indeed S is a groupoid, so W × S ≃ S ⊗ W, and the cotensors by S and by Dᵏ commute. By two out of three, [Dᵏ, F]_B → [∂Dᵏ, F]_B is S-local too. So level 0 of (U), with the base [∂Dᵏ, F]_B, says that a k-cell with prescribed boundary extends uniquely along η. That is the LIFT form at every level, and it uses INIT at `inv` levels only.

## 4. Lemma T

I checked the homotopies with their witnesses. An element of M is (j, d, b, w) with w : σʲd ≅ qb. Let σʲ⁺¹ := σσʲ, let θ_j : σʲσ ≅ σʲ⁺¹ with θ₀ = 1 and θ_{j+1} = σθ_j, and let ν : σq ≅ qσ.
- α(j, d, b, w) = (j+1, d, σb, σw · ν), and ρ(j+1, d, b, w) = (j, σd, b, θ_j · w).
- At (j+1, d, b, w), αρ has the witness σθ_j · σw · ν, and τ = ρα has θ_{j+1} · σw · ν. They agree because θ_{j+1} = σθ_j. So αρ ≅ τ on M_{≥1}, by a canonical cell κ.
- *Order of the two quotients.* On coeq(M, α), the map τ̄ comes with the homotopy τα ≅ ατ. It is built from (C1), whose homotopy is an identity, and from κ at α. On coeq(M, τ), the map ᾱ comes with the same cell κα, read backwards. So both iterated quotients are the colimit of one diagram on M with two commuting maps, and they agree.
- *Step 1.* The pullback of α along σ : D → D, on σ*M = M_{≥1}, is α itself. The structure map of R(B) is the one induced by α : M → M_{≥1}, since ρα = τ. (C1) with e := α and d the inclusion applies.
- *Step 2.* succ*U is coeq(M_{≥1}, αρ) by κ, and (C1) with e := α, d := ρ gives U ≃ succ*U. The fibre M₀ is B, with τ = σ.
- *Step 3.* The condition for R(B) ×_D C and for R_C(B ×_D C) is the same, by the naturality of σʲ along C → D. The resulting equivalence is induced by j = 0, so it is the canonical comparison map.
- S is a finite colimit of points, so A ↦ A^S_ℕ is a finite limit over ℕ. The terminal object ℕ goes to ⊤ by (C2).

All objects here are groupoids, so every use of VK is legitimate.

**§4 of the note.** Both homotopies fit. In (C1) the map ev must carry d e ≅ i^S to the identity of i ∘ ev. At s₀ the cell is r_{s₀} followed by its inverse, so it does. (S1) then gives the filler of `trunc m`, by translating a parallel pair to a loop, and the `grpd` part holds since Tel(Y) is a groupoid. For the universal property against every m-truncated Z, groupoid or not, use (S1) for the `inv` cells of Z, which is all that a map out of S sees.

## 5. Lemma E (F3)

**F3.** The note takes for δ "the restriction from relative (n+2)-disks to their boundaries". That δ is an equivalence for some fibres that are not n-truncated. Take n = 0 and the fibre ⟦D¹⟧. Any two parallel arrows of 𝒦(W, ⟦D¹⟧) agree, uniquely, so [⟦D²⟧, ⟦D¹⟧] → [⟦∂D²⟧, ⟦D¹⟧] is an equivalence. But ⟦D¹⟧ is not `trunc 0`, since its arrow is not `inv`. In general this δ misses the `grpd_{n+1}` half.

*Repair.* Let δ be the map of pairs of identities,

    δ : [Dⁿ, E]_X → P_{n+2}(E/X),   f ↦ (1_f, 1_f)      (n ≥ 0),        δ : E → E ×_X E   (n = −1).

- *δ is an equivalence iff E → X is relatively n-truncated.* If it is, an inverse gives both halves of the datum, as in `rule-replacements.md` B.3, steps 4 and 5, read over X. The relative mark comes from (GRPD-intro-rel): a level-(n+1) cell over an `inv` cell of the groupoid X is transported to a vertical one, which is `inv`. Conversely, the datum gives the inverse, as in B.3 step 1.
- *It fits the induction.* Source and target are finite limits of E and X and commute with base change in X. So δ_{k+1} restricts to δ_k over X_k and to its pullback along ev over X_k^S, and VK glues the equivalences.

**The induction object.** For n-categorical fibres, source and target of δ are not groupoids. This is harmless.
- The fibrewise hom of R-cot⁺ is built from the closed structure over the set ℕ and takes arbitrary objects (spec §9.7; `full-subobjects.md` §3). Its universal property is for every W → ℕ.
- P is the core of the object of inverse data. Maps from a groupoid into P are inverse data, and P and ℕ are groupoids, so the two uses made of it, at W = P and at W = ℕ, are covered. Taking the core loses nothing, since the maps used are points of the hom at each stage and the cells are `inv`.
- The step over the parameter P uses (S2) for the pulled-back family, and (S2) uses only the relative datum. It also uses VK over groupoid bases. The *total* objects may be n-categories, by Lemma G0.
- A model map ℕ → P composed with P → ℕ is a model endomorphism of ℕ, so it is 1 by INIT-J2. No proof that P is a proposition is needed.

**(S2) with n-categorical fibres.** A loop of level n + 2 in X based at the identity of level n + 1 lifts to a cell from 1_e to a vertical cell w parallel to 1_e, and the relative filler joins w to 1_e. Uniqueness is the filler one level up. For the form with a variable point, S is a pushout of two points along S^m, which has a point. So an equivalence at s₀ spreads over all of S by VK.

## 6. Lemma F and the conclusion

- The pullback of Tel(η*F) → F to stage k is g_k, by (b) of Lemma E and (C4). Both families come from Tel(Y), where h(f) ≅ i(f(s₀)). So over X_k^S the map is the pullback of g_k along ev, as the note says.
- For maps, (U) is used at the source η*F, which need not be a groupoid, and at the target F′ → Tel(Y), which is S-local by (S2). Both are allowed (§3 above). F2 gives all cells.
- Then base change along Y → Tel(Y) is a LIFT at every level, and Tel(Y) ≃ ‖Y‖_{n+1} under Y carries it to the rule as stated. Y is any groupoid in any context, and the terms commute with substitution. So the lemma is as general as the clause.

*Does it prove too much?* I looked for a false consequence.
- *One dimension lower:* with ‖Y‖_n in place of ‖Y‖_{n+1} the statement is false. There S would be S^{n+1}, and (S2) fails, as it should.
- *Y not a groupoid:* VK over the stages fails, as it should.
- *Round 2:* the round's examples do not have the initial algebra T, or they satisfy TD(n). So there is no conflict. The round-2 question, with polynomial initial algebras only, stays open and is not needed.

## 7. Circularity

I followed each rule of §7 of the note to its source.

| Input | Rests on | Uses (DESC-tr)? |
|---|---|---|
| DESC₀, DESC_{k+1}, DESC-univ at μ = all | primitive | no |
| Lemma G0, Prop. U | the definition of CF-L; DESC at μ = all | no |
| (O-colim), Core | SUB, couni | no |
| ℕ is a set, decidable equality on ℕ | (T-init) (`truncation-of-initial-models.md`), INIT, Prop. U | no; that note does not mention (DESC-tr) |
| R-cot⁺ over a set | chapter 8's hom, Prop. U | no |
| relative (T-fill) | the telescope | no |
| (GRPD-intro-rel), (SUB-cons), for F1 and F3 | SUB, (GLB) | no |
| `trunc m` of ‖Y‖ and its universal property | INIT with the carrier datum | no |

The results that do use (DESC-tr) are EX, the classifiers of `universe-classifiers.md` and (T4) there. None of them occurs in the proof. The lemma (T-hom-pt) is not used either.

## 8. For the spec edit

- (DESC-tr) at v = − stays derived, since Fib^− = Fib over a groupoid.
- The clause can stay as a shortcut with its LIFT form, as (T-init) and (T-hom-pt) do. The glued object is then Tel(E), up to a unique equivalence.
- C5⁺ row 38 is no longer an independent row.
- `rule-replacements.md` Part C and the ledger row S84(a)(5) say that no derivation is known. Both should point to the note.
