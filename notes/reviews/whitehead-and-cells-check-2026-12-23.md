# Check of `whitehead-and-cells.md`: ω-categories in a topos as a model

*2026-12-23, by "Ask researchers for the smallest kernel", at the coordinator's request. Every rule of `spec/kernel-summary.md`, as of the change to the extended carrier (S126), is tested in 𝒱_𝔛 for an arbitrary ∞-topos 𝔛. Argument level.*

## Verdict

**The note holds.** 𝒱_𝔛 satisfies every rule, for every 𝔛, hypercomplete or not. Whitehead's theorem (W) fails in it for the parametrised spectra. (W) and (cells) are independent.

- **The reservation on (nat) can go** (§2). What the proof for Cat_ω uses is true of 𝒱_𝔛, and the diagram models it needs are again of the form 𝒱_𝔛.
- **(cells) and both cases of (effective)** use no hypercompleteness (§§3, 4).
- Four write-ins, W-1 to W-4. W-1 fills a step that the proof of (effective) skips, and W-2 gives a condition that the proof uses silently. W-3 and W-4 are about wording.

## 1. The setting

𝔛 is a left exact localisation of 𝒫(𝒞) := Fun(𝒞ᵒᵖ, Spaces). Put 𝒫 := Fun(𝒞ᵒᵖ, Cat_ω), with i : 𝒱_𝔛 → 𝒫 the inclusion and λ its left adjoint.

**λ is computed on each X(Θ).** The Segal conditions are finite limits. Completeness is one too, if it is stated with the walking arrow that has a left and a right inverse, which is a finite cell object at each level. So the left exact functor 𝒫(𝒞) → 𝔛, applied at each Θ, sends ω-categories to ω-categories, and this is λ. Finite limits are computed at each Θ on both sides, so λ preserves them. ✓

**Colimits** of 𝒱_𝔛 are λ of those of 𝒫. They are not computed at each Θ, and the note does not say that they are. ✓

**⊗ and ×.** In 𝒫 both are pointwise: the pointwise product preserves colimits in each variable, and it has the right value on the generators K · 𝒞(–, c). λ is the tensor product of Cat_ω with 𝒫(𝒞) → 𝔛, which is monoidal for × because it is left exact. So λ is monoidal for ⊗ and for ×. Hence i[K, X] = [iK, iX] for the residuals, and [λK, X] is computed in 𝒫 by the constant or varying K. ✓

**Constant objects.** Cat_ω → 𝒱_𝔛 preserves colimits, finite limits, ⊗ and ×. In particular it preserves ⊤, which is the unit of ⊗.

**W-2: which cotensors λ preserves.** The proof says that being a fibration, or fully faithful, is given by finite limits. These data contain [⟦D¹⟧, X], so one needs that λ preserves [K, –] for the shapes K that occur. It does for a **finite** K: the value of [K, X] at Θ is X evaluated at K ⊗ Θ, which is a finite cell object, so it is a finite limit of values of X. It need not for an infinite K, such as D or ℕ. This is why (cells) can not be moved along λ, and is proved in 𝒱_𝔛 itself. The note does this.

## 2. (nat), and contexts

**Contexts are read outside the topos.** A context is a space: a variable A : ⋆ is a point of the space of objects of 𝒱_𝔛, and a cell between multimaps is a point of a mapping space. A term is a section over that space. So nothing internal to 𝔛 has to be stable under change of stage, and an open context is no different from what it is for Cat_ω.

**The proof** is `morphisms-by-contraction-soundness-2026-12-23.md` §1. Step by step:

| Step | What it uses | In 𝒱_𝔛 |
|---|---|---|
| 1. 1_σ is initial in the coslice σ/Str | structures and morphisms form an (∞,1)-category | true in any (∞,1)-category |
| 2a. The target T of C acts on maps of σ/Str | first and last structures exist and are functors of what stands in open places | 𝒱_𝔛 is presentable, and its two tensors preserve colimits in each variable |
| 2b. The ends of C are natural along the cells h_e, which are of type ≡ | Theorem R, below | see below |
| 3. Sections over σ/Str are values at 1_σ | Yoneda | general |
| 4. Substitution | uniform in the point of the context | general |

**Theorem R** says that every term is natural, whatever rules it is built from. It interprets terms in the categories Fun(J, 𝒱) for the cubes J, with strong naturality. Here
```
Fun(J, 𝒱_𝔛)  =  𝒱_{Fun(J, 𝔛)},
```
and Fun(J, 𝔛) is again a topos. So the diagram models are models of the same kind. Its inputs (`theorem-r-proof.md` S.4) are met:
- *H1, H2, the ambient structure.* The k-cells between multimaps X⃗ → Z are the maps out of X⃗ with the constant ⟦Dᵏ⟧ in the gap. So 𝒱_𝔛 is enriched in Cat_ω with ⊗, and complete in each hom, because the walking equivalence of each level is inverted in Cat_ω. That is what an oriented category is there.
- *H3, limits, colimits, ⊗, first and last structures.* Presentability. A last source preserves colimits: K ⊗ – and – ⊗ K do, and the extended carriers do by §5. The lemma that evaluation at a face preserves last structures extends a structure by ∅, and needs only that a last source sends ∅ to ∅. That holds.
- *H3, the full image and descent, natural in base change:* §§4, 5, for every topos, so also for Fun(J, 𝔛).
- *H4′* is about the grammar, *H5* is presentability, *H6a* is general, *H6b* is completeness, *H7* is about the metatheory. ✓

So (nat) and (nat-β) hold, and with them the naturality of every term. **(unit), (unit-β):** morphisms to the last structure, or from the first one, form a contractible space, in any (∞,1)-category. ✓

## 3. (cells)

Let f : X → Y have Cell(f) invertible.
1. *ℕ and D are constant.* Both are first structures whose sources are built from the carrier, ⊤, ℕ and – ⊗ I. Cat_ω → 𝒱_𝔛 preserves these and colimits, so it preserves the initial algebras. So ℕ = ⊔ₙ ⊤ and D = ⊔ₙ Dⁿ.
2. *Coproducts over ℕ.* ℕ is a groupoid, that is, an object of 𝔛. Pullback along a map to a groupoid preserves colimits: in 𝒫 pointwise, and λ is left exact. So a map W → ℕ is a decomposition W = ⊔ₙ Wₙ. Then [D, X] = ⊔ₙ [Dⁿ, X], by its universal property.
3. *Core.* Core(X) is the last groupoid over X, by (core-grpd). That is a derivation which uses neither (cells) nor (img), so it holds in 𝒱_𝔛. Groupoids are the objects of 𝔛, so Core(X) = X(D⁰). By 2 the core of a coproduct is the coproduct of the cores. So Cell(X) = ⊔ₙ X(Dⁿ).
4. Pull Cell(f) back along the point n of ℕ: f is invertible at Dⁿ, **as a map of objects of 𝔛.** By Segal X(Θ) is a finite limit of the X(Dⁿ). So f is invertible at every Θ, and so invertible. ∎

Nothing here looks at homotopy sheaves. The hypothesis gives equivalences in 𝔛, and not maps that induce isomorphisms on homotopy, so hypercompleteness has no place where it could enter. ✓

## 4. (effective), at ≡ and →

**W-1.** The note says that in presheaves everything is pointwise. For fibrations this is not enough: p : E → X in 𝒫 is a fibration iff each E(c) → X(c) is one **and the restriction maps E(c) → E(c′) preserve lifts.** So for the glued object one has to check the restriction maps. They do preserve lifts, by the argument of `descent-single-rule-soundness.md` §2, which is written for diagrams of any shape J, here 𝒞ᵒᵖ:
- *at →,* the map G_→(h_c) → G_→(h_{c′}) is Φ(u₀, u₁, σ), for the restriction maps u₀, u₁ of the two given fibrations and the naturality square σ of h, and Φ preserves lifts, for any h;
- *at ≡,* it is a map out of a glued family whose restrictions to the pieces are maps of fibrations, so it is one, by (DESC-maps) in Cat_ω.

With this the rule holds in 𝒫. The passage to 𝒱_𝔛, for data F, h in 𝒱_𝔛:
1. i sends them to data of the same kind in 𝒫. The objects T E, L(v) and R(a) in the definition of Fib(X) are limits built with [⟦D¹⟧, –], and i preserves these. i also preserves and reflects Inv.
2. Glue in 𝒫. This gives G → S with a fibration structure, and invertible maps from the given totals to the restrictions.
3. Apply λ. S goes to the S of 𝒱_𝔛, since that is a colimit, or A ⊗ I. G goes to the G of 𝒱_𝔛: it is a pushout, and its piece (A ⊗ I) ×_A E₀ is a finite limit. The fibration structure goes to one, by finite limits and W-2. The restrictions ι*G are pullbacks, so they go to the restrictions, and Inv is preserved. ∎

The step that carries the weight is that λ is left exact. No infinite limit, and no hypercompleteness, is used, at ≡ or at →. ✓

*A plausibility test.* For groupoids the case ≡ is descent for pushouts in 𝔛, which is one of the axioms of a topos in the sense of Rezk and Lurie. It holds in every ∞-topos.

## 5. The other rules

| Rule | In 𝒱_𝔛 |
|---|---|
| (op), opaque definitions | nothing to check |
| (coh), (coh′), (coh-β), planar trees | The shapes are constant and Cat_ω → 𝒱_𝔛 is monoidal, so the composites and their contractible choices are those of Cat_ω acting on 𝒱_𝔛. Contraction of ≡-cells is contractibility of based path spaces ✓ |
| (eqv), (eqv°) | Each hom ω-category is complete (§2) ✓ |
| (form), (lift), first | presentable, accessible sources ✓. Carriers over an object: the same in the slice ✓ |
| (form), (lift), last | sources preserve colimits ✓ |
| … with X.N, as changed by S126 | N ↓ X = (N ↓ P) ×_P X, for any n : N → P. N ↓ P → P is a fibration in 𝒫 at each c, so pullback along it preserves colimits pointwise in 𝒫. The colimit in 𝒱_𝔛 is λ of that one, and λ is left exact ✓. The same for X ↓ N |
| (arrow), and the residuals on lists | After currying, the comparison is a map of constant shapes, an equivalence in Cat_ω ✓ |
| (prod) | n = 0: the unit is ⊤. n ≥ 1: P in 𝒱_𝔛 is λ of P in 𝒫. The condition mix is read at the universal arrows, over ⊗P/⟦D¹⟧ and ⟦D¹⟧\⊗Q, and λ preserves these by W-2. λ preserves × ✓ |
| Core | §3, item 3 ✓ |
| (img) | See below ✓ |
| `trunc n`, `grpd_k` | data, no rule |

*(img).* The reason that the note gives, that the sources of the signature are finite limits, is not by itself a reason for λ to preserve a first structure. The argument is this. Let g₀ : G → Core(L) be monic in 𝒱_𝔛, and Img_𝒫 the pointwise full image. For X fully faithful over L in 𝒱_𝔛, iX is fully faithful in 𝒫, so the maps λ(Img_𝒫) → X under G and over L form a contractible space. And λ(Img_𝒫) is fully faithful over L, by W-2. So it is Img in 𝒱_𝔛. Its core is the value at D⁰, that is λG = G. ∎

## 6. (W) fails: Proposition 2

✓, with these details.
- *Truncated.* The kernel's `trunc n`, at a groupoid, says that the iterated diagonal is invertible, which is n-truncatedness in 𝔛. Groupoids are the objects of 𝔛, so the kernel's ‖–‖ₙ is the truncation of 𝔛.
- *Truncated objects are the (X, 0).* Maps from (⊤, 0) show that X is an n-type. Maps from (⊤, Σᵏ𝕊) form the total space over X of the Ω^∞Σ⁻ᵏE_x. X and the total space are n-truncated, so each fibre is. Its πⱼ at the zero point is π_{j+k}(E_x), for every integer k. So all of them vanish, and E = 0. Conversely Map((Y, F), (X, 0)) = Map(Y, X) ✓
- *The quantifier.* ℕ = ⊔ₙ ⊤, so an inverse in the family over ℕ is an inverse for each number. So the model refutes (W) also with the strongest hypothesis, one datum over ℕ, and not only with a list of derivations. "In families over Y" is empty at Y = ⊤.
- 𝔛 is not hypercomplete, as it must be: (⊤, 𝕊) is ∞-connected and is not ⊤.

## 7. (cells) does not follow from (W), and the relation

- *§3 of the note* ✓. 𝒩 was read against the earlier sheet. The one rule changed since then that touches it is the extended carrier (S126). N ↓ P → P is a fibration of 𝒩, since that is a derived term, so the clause for fibrations that was read gives the new one.
- *§4, "Together".* **W-3.** "At all base points" has to mean the generic base point, in families over the source, and "for every n" one datum over ℕ. For a general 𝔛, a groupoid that is not empty can have no global point, so with global points the hypothesis would be too weak. With this reading: isomorphisms on components and on all homotopy groups give n-connected fibres for every n, by the long exact sequence, and then (W) and (cells) apply ✓
- *§5* ✓. If f is k-truncated and ‖f‖ₖ is invertible, both X and Y are the k-truncation of X over Y, so f is invertible.
- **W-4.** The sentence on (img) in Proposition 1 should give the reason of §5 here.

**Should (W) be a rule?** I agree with the note that it should not. No wanted row needs it but its own. It is also not a question of a wrong definition in the kernel: the definitions of truncation and of ℕ are the right ones in this model, and the statement is false there.

## 8. Items

W-1 to W-4 are written into the note with this review. Nothing is left open here.
