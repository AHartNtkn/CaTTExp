# Check of the derivation of (EQ-pt) (first reader)

*2026-12-22, ledger S90. By "Check the strict inner interchange proof". Checks `conjectures/answered/invertibility-cores-exactness-r6-eq-pt-2026-12-22.md` (caec206f). By hand, at argument level; no raw kernel term was built. Written before any contact with the second reader.*

## Verdict: CORRECT, with four additions to the text (A1–A4)

(EQ-pt) follows from the remaining rules of K_A, for an arbitrary W, a variable included. I found no circular step and no false step. The additions make explicit what the text leaves to the reader. None changes the argument.

**What carries the weight.** The rule goes, but its strength was already in the kernel. Three primitive rules supply it (§6):
- **(GLB-Σ) in (MIX-intro)**: mixed cells are tested only at parameters U and U ⊗ ΣC;
- **(tr-cc)**: a distinguished family is recognised from its components at points and its naturality cells;
- **(FIB-tr)**: transport along a lax cell with an arbitrary parameter, from (CF-1), which speaks only of pseudo families.

## 1. Circularity

I went through every rule and lemma the proof uses.

| Used | Where | Rests on (EQ-pt)? |
|---|---|---|
| (tr-lift), (tr-cc), (tr-mark), (FIB-tr) | §§1.1, 4, 5 | no, primitive |
| DESC₀, DESC₁ at `inv` or preserving θ, both variances | §§2, 4, 5 | no, primitive |
| (MIX-intro) with (GLB-Σ), (×-out) | §§1.2, 2 | no, primitive. (GLB) in (MIX-intro) is not one of the derived forms |
| (GRPD-intro), unrestricted, k = 1 | A₀ `grpd_1` | no: a substitution at the universal cell (`grpd-k-cotensor.md` §3) |
| (GRPD-intro) in its (GLB) form, (OBJ-gap), GT′ | nowhere | these do use (EQ-pt) or were proved beside it. Not needed |
| (G-abs) | sections over groupoids | no, primitive. Reads `grpd_1` only |
| FULL, with its mark at points | (1), and V in (4) | no. The mark *at maps* is derived from (EQ-pt), and the proof avoids it (§4 below) |
| (INV-pt) | nowhere | it is derived from (EQ-pt). §1.1 replaces the one case needed |
| marked-residual test, `collage-rule.md` §8 Lemma 3 | A₀ | no (spec §6.9, "None uses (EQ-pt), (INV-pt), FULL") |
| (COLL), k-cores, Lemmas D^±, (Det), Core's lifting rule | nowhere | Core is offered once as an alternative reading only |
| certificates: comma, base change, pullback | §§2–5 | no |

The premise of (EQ-pt) is used at the original v only, and by substitution at its pullbacks. The proof does not call itself.

## 2. §1.1, a product family invertible at points

Right.
- *First use of (tr-cc).* Over 1 : B → ⊤, the family 1_{a₀} is distinguished. Its filler d₀ is `inv` and d₀ l ≅ 1, so l is `inv`.
- *Second use.* a is distinguished, so d₁ is `inv`, and a ≅ d₁ l is `inv`.
- *Is a distinguished?* (tr-mark) asks for two things. The components at points are cocartesian arrows over an identity, which means `inv`, and that is the hypothesis. The naturality cells, at the cells of B of every positive dimension, are `inv` as whole families, because a factors through B × I. An `inv` family is distinguished at every later level by its inverse. So nothing is asked again at points, and the recursion stops at the first step.
- This is what fails for a lax a: the counterexample to the pointwise rule in spec §9.2 has a non-invertible naturality cell.

> **A1.** The proof needs "Y → ⊤ is `cocart`, and distinguished means `inv`" as a recorded certificate. Spec §9.2 lists identities, base changes and maps between groupoids, not this one. The recipe in the text is right: ℓ^♮ the constant arrows, ε^♮ the minimum connection, τ_ℓ a unitor. On homs, Hom_Y(x, y) → T is read in the slice over T, as (CF-hom) prescribes. Read absolutely, over Y × Y, it would be false.

## 3. §2 and §3

**§1.2.** Right, including the inner slot. A cell X ⊗ D² ⊗ Y → J whose image is `inv` agrees, after v, with the collapse of its own source face. Monicity lifts that agreement, so the cell factors through the collapse. No lift at an inner interval is needed. This matters, since (FF) lifts only at the outer one.

**§2 (fully faithful, cocartesian, points lift ⟹ `inv`).** Right.
- X = U lifts by (G-abs). X = U ⊗ ΣC lifts, as its poles do and (U ⊗ C) ⊗ I → A has lifted ends. Then X ⊗ I → A lifts by (FF). The tested square of γ is then degenerate, since M ⊗ I is collapsed in P.
- So γ is a family on A × I, `inv` at points, and §1.1 applies.
- Over M ⊗ I the glued fibration is constant, since M ×_A M ≃ M. Pulling back along a₀ ≅ a₁ gives m ≃ 1_A.

**§3 (SEG).** Right. This is the new idea, and I pressed it hardest.
- *The cut.* T_c = {t ≤ c(b)}, with c the colour of the *target*. Over B₁ both ends of α lift, so α lifts there. Elsewhere only t = 0 is kept, where α is x.
- *Step 3.* The family (b, t) ↦ α(b, max(c(b), t)) is a map B × I → B × I → A, so it is a product family.
  - Upper end, c(b) = 1: it is constant.
  - Lower end, c(b) = 0: it is α_b itself. Its target has colour 0, and no arrow of I goes from 1 to 0, so its source and the whole arrow lie in A₀. A₀ is a groupoid, so α_b is `inv`.
  - A generic b is one or the other by (1), and inverse data for a cell can be given by cases on a coproduct decomposition of the parameter.
  - §1.1 then gives the family.
- *Step 4.* z lifts y, so pseudo full faithfulness lifts α. (5) is the base change of m along the target, so it is monic, and a monic map with a section is `inv`.
- *Where the hypothesis on A₀ enters:* only at the lower end of step 3. Without it α_b would be an arbitrary arrow.

> **A2.** At a generic b, the case split is on a map whose *domain* depends on b. State the predicate for FULL as "(1) at b is `inv`", and say that the section over I comes from the recursion of I and its uniqueness. (Same pattern as `reviews/collage-without-sub-check-2026-12-22.md`, first point.)

## 4. §5, the interval calculations

- **(2)** Right. B₁ is closed under outgoing arrows, so a map into the family with fibres ⊤, Y is a map on B₁.
- **(3)** Right, for × and for ⊗. If h(b, 0) = 1 then h(b, t) = 1 for all t. Otherwise only t = 1 can have colour 1. So the 1-fibre is D at time 1 with C ⋆ I attached there.
  - In the lax case the passage from lifts to vertical arrows is (tr-lift) at v = −, with parameter B.
  - The vertical arrow object is a cartesian family. I checked the lax case separately, because the pseudo time and the lax time do not commute. The unit square is built on (X × I × I) ⊗ I. The base arrow used there factors through X × I × I, so (CF-1) applies with the whole tensor as parameter.
- **(4)** Right, with the attachment at time 0. In T_c, arrows from (b, 0) with b outside B₁ to (b′, t) with b′ in B₁ are the arrows b → b′. In the pushout they are the composites through (b′, 0). For the attachment at time 1 this would fail.
  - *FULL's body at maps.* V is the full sub-object of (d, f) with ρ_d f `inv`. A map B → V gives ρ_c f `inv` at each point of B. The proof needs it as a family. ρ_c f is a map B × I → D, as its time is a product coordinate, so §1.1 gives it. In the other direction the family is `inv` by the retract equations. So the derived mark at maps is not used.
  - *V → I is cartesian.* The lift of (e, f) along d ≤ e is ρ_d f. The comparison is naturality of ρ_d at a on a product square. The hom clauses hold because the homs of I are propositions, so every map into them is a fibration.
  - The mapping property gives a map on B, an arrow on B₁, and agreement at t = 0, which is (4).

> **A3.** Say that DESC over I is used at v = − here. That is legitimate: I has no cells of dimension ≥ 2, so the base is the same for both variances.

## 5. §4, the reduction of W to ΣW

- *E.* i : E → P is fully faithful: by (3), the coloured part of D ⊗ I is D₁-type data at time 1 and a cylinder with lifted ends, which (FF) for v lifts.
- *(CF-1) restricted from P to E.* Right, given that the target of the chosen lift stays in E. The input is K, and only its part A over the target t needs an argument.
  - Colour A by the source. A₁ ≃ J, where the map to W is v. A₀ is the object of pseudo arrows from s to t. So (SEG) applies, and it gives the lift on all of A at once.
  - Then ℓ^♮ lands in [I, E]^♮. The unit, the counit with its pseudo squares, and the triangle are cells between maps into full sub-objects, so they restrict.
  - (CF-hom) and (CF-wh) are pulled back from P, since Hom_E ≃ Hom_P at the generic pair.
- *A₀ is `grpd_1`.* Right. A generic cell of A₀ is a cell of the marked residual I\ᵐS with constant ends, so it is `inv` by Lemma 3 of `collage-rule.md` §8. (GRPD-intro) at k = 1 gives the mark. With the *lax* arrow object the fibre would be W, and the argument would stop here. The pseudo clause in (CF-1) is what makes it work.
- *Last step.* (FIB-tr) for p_E along the lax φ : W ⊗ I → S gives a : W → J. (tr-map) at i gives v a ≅ 1_W, and monicity gives a v ≅ 1_J.

> **A4.** (EQ-pt)'s side condition on its evidence should be carried over as a remark. The rule excludes corecursive instances inside e₁, e₂. In the derived form e₁ and e₂ occur under fibration evidence, (MIX-intro) evidence and (tr-cc), so the guards of those rules apply. The scope is that of row (II) of `kernel-soundness.md` §46.2, the kernel without the tower sources. This matters because with towers the statement is false in C, so the derivation must not be read as valid there.

## 6. Cross-check, and where the strength sits

**The structure of `eq-pt-independence-check-2026-12-22.md` §7.** There (EQ-pt) fails at M = (ℤ, ≤), with J = ∅. So some rule used here must fail in it. I followed the proof at v : ∅ → M.
- P exists there, with fibres ⊤ and M. E = ⊤ → ΣM is the pole s.
- A₀ is empty: a module of pseudo arrows from s to t would give arrows of M that are both strict and invertible. So K has no part over t, and s : ⊤ → ΣM *does* satisfy (CF-1), (CF-hom) and (CF-wh).
- The transport along φ would be a map M → ∅. There is none. So (FIB-tr) fails, at exactly the last step.

So the proof and the structure agree, and the structure shows that (FIB-tr) with a directed parameter cannot be dropped from this argument.

**Consequence for the review of the kernel's assumptions.** Dropping (EQ-pt) removes a rule, not an assumption. "Points and globes detect" remains in the primitive rules (GLB) and (tr-cc), and "pointwise lifts give lax families" remains in (FIB-tr). Their soundness is argued in the ω-category models, with (FIB-tr) at citation level and its family form argued only. These three are where a review should look.

**What it settles.**
- The question of §7 of the independence review: objects satisfying (EQ-pt) are closed under homs, because every object satisfies it. FULL sub-objects are covered too.
- (INV-pt), marks at maps on FULL, (D)^k for finite k, and the k-core theorem keep their proofs, now without a primitive (EQ-pt).
- Not settled, as the text says: a mono that receives all globes, with no finite bound.

## 7. Items

| Item | Owner |
|---|---|
| Second independent reading | "Verify the repaired inner interchange proof" |
| If it agrees: (EQ-pt) becomes a derived rule in spec §3.3, with A1–A4, and its rows in the soundness table go | the coordinator assigns it, after the second reading |
| A1's certificate in spec §9.2 | "Check the strict inner interchange proof", with that change |
| Review of (GLB), (tr-cc) and (FIB-tr) as assumptions | the coordinator assigns it, within the review Anthony asked for |
