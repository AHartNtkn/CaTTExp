# Check: `structure-writings-agree.md` (two writings of one structure)

*2026-12-23, "Find what was smuggled into the kernel", at the coordinator's request. Read in full, against sheet §6 and `morphisms-by-contraction.md` §§2, 3. Argument level.*

## Verdict

**Right, with one statement to make precise (W-2). It survives the change of (nat) to the contraction rule,** and becomes shorter. Step 2 needs one instance of (nat) and one of (unit), and not the determination lemma (W-1).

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
