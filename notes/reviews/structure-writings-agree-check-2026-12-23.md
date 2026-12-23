# Check: `structure-writings-agree.md` (two writings of one structure)

*2026-12-23, "Find what was smuggled into the kernel", at the coordinator's request. Read in full, against sheet §6 and `morphisms-by-contraction.md` §§2, 3. Argument level.*

## Verdict

**The first part is right, with one statement to make precise (W-2). The part on transport is at the end: its theorem holds, and its proof needs a repair (T-1). The first part survives the change of (nat) to the contraction rule,** and becomes shorter. Step 2 needs one instance of (nat) and one of (unit), and not the determination lemma (W-1).

## Step 2, directly (W-1)

Let Δ be first, U := μ_I[ρ], U′ := μ_{I′}[ρ′], a := [υ]_{U′} : U′ → U and b := [υ′]_U : U → U′. The lift c := [–]_U is a term over Γ, Δ, of type (U ▸ X). Use (nat) at c along the morphism a : υ′ → υ:
```
nat_c(a)  :  [υ′]_U ; a  ≡  [υ]_U          that is     b ; a  ≡  [υ]_U  ≡  1_U      by (unit)
```
The source U is over Γ, so nothing is composed on that side. The other composite is the same with U and U′ exchanged. For last structures take c := [–]_U : (X ▸ U). (nat) along a morphism h : σ → υ′ gives [σ]_U ≡ h ; [υ′]_U. At σ := υ and h := [υ]_{U′} this is 1 ≡ [υ]_{U′} ; [υ′]_U.

So no composite of morphisms has to be formed, and no cells of (nat) pasted. (nat-β) is not used in steps 1 to 3. This holds for several carriers, one at a time, and for a base t, which both writings share, since it belongs to Δ.

## The use of (nat) under the contraction rule

The rule is: to give a cell of type C for every h : σ → τ, give it at 1_σ, if the sources of C are over Γ and the target is covariant.
- *First.* C := ([σ]_U ; h ≡ [τ]_U), of type (U ▸ B). The source is over Γ, and the target is a carrier. At 1_σ it is a unit coherence. ✓
- *Last.* C := ([σ]_U ≡ h ; [τ]_U), of type (A ▸ U). The source A is the carrier of σ, which is over Γ here, and the target U is constant. ✓

So both instances meet the side condition. (unit) is unchanged. In that form the type of a morphism is another one, but steps 1 to 3 use a only through [υ]_{U′} : υ′ → υ, whatever its type is. **The argument survives.**

## Steps 3 to 5

- *Step 3* ✓. (eqv) is stated for objects, and s = s′ := b is allowed.
- *Step 4,* **W-2.** The two comparisons U → U″ are joined, by the same instance: [υ′]_U ; [υ″]_{U′} ≡ [υ″]_U. But "the cells that join them are unique up to the next ≡" is false for cells between the bare maps. For U = S¹ the map 1_U has a loop for each integer. What is unique is a cell **together with its compatibility with the structure morphisms.** *Write:* "the type of morphisms υ → υ″ is contractible, and the comparisons are elements of it". The contractibility is determination applied to morphisms: under the old rule by (nat) and (nat-β), and under the new one by contraction of h to 1_υ and (unit) at 1_υ. With that wording the coherence for three and more writings holds. This is the one place that uses (nat-β).
- *Step 5* ✓. [–], (nat) and (unit) are stable under substitution in Γ, and Δ[τ] is the signature of both writings at ρ ∘ τ and ρ′ ∘ τ.
- *Limits* ✓. For signatures that are only ≡, the question is different, as the note says.

## The section on transport along an equivalence of parameters (PR 3470)

**The theorem holds.** The construction has a gap for three or more entries, which has an easy repair (T-1). One claim about the rule is wrong (T-2), and so is one example (T-4).

- **What the user supplies** ✓. (ind) needs a motive that is a type of cells, so mv is trivial at an entry of type ⋆. Say so: the value of an object parameter is not moved.
- **T-1 (the base case).** At step i the cell c becomes refl, and the later entries ρ_j become mv_refl(ρ_j). The note joins them by "the comp cell mv_refl(x) ≡ x" and one congruence with one extra entry. That is right for one later entry. For two, the second one lives over the first: mv_refl(ρ_{i+2}) has a type over mv_refl(ρ_{i+1}), and ρ_{i+2} has one over ρ_{i+1}. So a cell mv_refl(ρ_{i+2}) ≡ ρ_{i+2} is not typed. An example is P = (A : ⋆, f : A → A, α : f ; f ≡ f) at i = 1.
  *Repair.* What is needed at the base is an equivalence of parameter lists that is refl up to entry i, with the comp cells after it, each moved along the earlier ones. That is an equivalence with fewer entries that change. So **the base case at i is the theorem itself for the entries after i,** and the construction is a recursion on the number of such entries, from the last one down. For the last entry the note's congruence is right.
- **T-2 ("why the single coherence does not work").** The claim is that no pattern has the type ∀_I[ρ] ≡ ∀_I[mv_refl(ρ)]. There is one: Θ := (x, x′ : ⋆, w : x ≡ x′) with A₀ := x ≡ x′. It contracts to a point, where A₀ is x ≡ x. Take for w the cell of T-1 between the two sides. Then A[κ] = A₀[ρ] literally, and (coh′) applies once, with all the e_i contracted together. So T_I(e) for n entries is one (coh′) whose pattern receives the T_I of a shorter equivalence. The "finding about the rule" should be withdrawn. What is true is that the pattern with refl alone does not fit, since transport at refl is only ≡ to the identity.
- **T-3 (the check by the universal property).** [e_*υ] and [(e⁻¹)_*υ′] are inverse, and they are T_I(e) and its inverse. The reason given for the second claim does not type: υ is a structure of I[ρ], and e_*υ one of I[ρ′], so there is no morphism between them. Use (ind) for both claims. At the identity equivalence they are step 2 of the first part and (unit).
- **T-4 (directed changes).** "Only in targets of operations of a first structure" with [h_*υ] : ∀_I[ρ] → ∀_I[ρ′] is not right. Let h : A → A′.
  - *Last structures, A in targets only:* h_*υ is a structure of I[ρ′] on U, so [h_*υ] : U → U′. ✓ This is the example meant, I think.
  - *First structures, A in sources only:* υ′ restricted along h is a structure of I[ρ] on U′, so its lift is U → U′.
- **Naturality, refl and composites** ✓, by (ind), once "e = refl" is read as the comp cells mv_refl(ρ_i) ≡ ρ_i, since refl itself does not have that type.

**Under the contraction rule for morphisms** nothing changes here: the construction uses (coh′) and (ind), and the check uses (unit) and step 2.
