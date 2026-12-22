# Independent check of §2 of `reviews/lemma-cyl-directed-check-2026-12-22.md`: the closed formula with directed cells on the spine

*Thread "Check the DJ over L derivation", 2026-12-22, at the coordinator's request. I am neither the author of §41.1 nor of the check. By hand, argument level.*

## 0. Verdict

**The idea is right, but P̂ as defined is not a planar ∞-operad, so Higher Algebra 2.4.3.18 does not yet apply to it.** The repair is to type the colours as for bimodules (BM). After that repair the proof goes through, with two small additions.

| Question | Answer |
|---|---|
| Is P̂ an operad? | **No (F1).** Plugging an operation with a cube input into an input slot that is not the last gives a profile with a cube colour in the middle. P̂ makes that space empty, but the composite exists |
| Same algebras? | **Yes, after F1's repair**, given Heine's equivalence as the definition, which the check already says |
| Is spine composition respected? | **Yes.** Spine composites put the cube inputs at the end, contiguously, in the order K_β, K_α. The multi-cube profiles have to be defined (F2) |
| Do the theorem's hypotheses hold? | **Yes, after F1.** 2.4.3.18 is stated for any ∞-operad. Take the fibre over BM, not over Assoc |
| Steps 2–4 | Right. Step 2 needs that localising □ × [1]^⊔ gives □ back (F3), which step 3's argument gives |
| "It also covers directed cells in any gap" | **Wrong; delete it (F1).** That is exactly what P̂ cannot contain |

## 1. F1: P̂ is not closed under composition

Take g ∈ P̂(x₁, …, xₙ; y), an operation with no cube input, and φ ∈ P̂(w⃗, ⟦K⟧; x_i) with i < n. In a planar operad the composite g ∘_i φ exists, with profile (x₁, …, w⃗, ⟦K⟧, …, xₙ; y). The note gives this profile no operations: "a node off the spine has an input to the right of its time slot, and P̂ has no operation that moves it". So the composition map would go from a non-empty space to ∅.

This is not a choice of wording. The pair structure has ⟪L, α⟫ but not ⟪α, R⟫, so g ∘_i φ is not defined in 𝓔, and no value exists that could be put there. So P̂ is only a partial operad.

**Repair: typed colours, bimodule-shaped.** The restriction of §2.3 can be built into the colours rather than into empty spaces, as LM and BM do for modules.
- *Colours.* x♭ and x♯ for each object x, and ⟦K⟧ for each cube K.
- *Operations.*
  - P̂(x⃗♭; y♭) = P̂(x⃗♭; y♯) = 𝓜(x⃗; y);
  - P̂(x⃗♭, z♯, ⟦K₁⟧, …, ⟦K_m⟧; y♯) = Map(K₁ ⊗ … ⊗ K_m, 𝓔(x⃗, z; y)), with m ≥ 0;
  - the cube colours among themselves form □.
  - There are no other profiles. In particular a ♯ colour appears only as the last object input, and cube inputs appear only after it.
- *Closure.* A ♯ output can be plugged only into a ♯ slot, and that slot is the last object input. So cube inputs stay contiguous at the end, and every composite has an allowed profile.
- *Structure map.* ♭ ↦ a, ♯ ↦ m, ⟦K⟧ ↦ b gives a map to BM^⊗, whose operations are (a⃗, m, b⃗; m) together with those of a and of b. So P̂ is an honest ∞-operad over BM, a left 𝓜-module with a right □-action.
- *What is kept.* Spine composites. An operation into ♯ feeds the last object slot of the next one, which is §1.3's (L, x ▸ y) then (M, y ▸ z).
- *What goes.* The last paragraph of §2, "it also covers directed cells in any gap". Off-spine directed cells are exactly what the typing forbids, and they are not in the kernel (`slot-coherence.md` §2.3).

## 2. The rest of §2, with the repair

**F2. Multi-cube profiles.** P̂ was given only on profiles with one cube. The composite of β (cube K_β) into the ♯ slot of α (cube K_α) has the two cube inputs K_β, K_α. Its space must be Map(K_β ⊗ K_α, 𝓔(…)), as in the repair above. Then composition with □'s operation ⟦K_β⟧, ⟦K_α⟧ → ⟦K_β ⊗ K_α⟧ is an equivalence, and §1.3's tile D¹_β ⊗ D¹_α appears as the hom-object at the composite. The order matches the Gray order in §1.1.

**Step 1 (2.4.3.18).** The theorem holds for any ∞-operad O, any ∞-category C and any target D (with the repair in arXiv:2304.05796). The planar reduction of `lemma-cyl-check-2026-12-22.md` §2 takes fibres over Assoc. The same argument works over BM: Alg_{O/BM} is the fibre over the structure map, and on the right it is Fun(C, –) of that fibre. So arrows of BM-algebras P̂ → Q̂ are BM-algebras of P̂ × [1]^⊔. Q̂ is an ∞-operad over BM by the same construction, so the hypotheses hold.

**Same algebras.**
- An arrow of maps P̂ → Q̂ that is constant on □ has components that are unary ♭/♯ operations of Q̂, which are maps of 𝓜.
- Its squares at an operation with cube input ⟦K⟧ are paths in Map(K, 𝓔_Q(x⃗; y′)), that is natural equivalences of functors K → 𝓔_Q, so invertible in every dimension. These are exactly the arrows used by the cotensor Q^{[1]} in Lemma Cyl′.
- That maps of pairs are maps of P̂ over □ is Heine's equivalence (arXiv:2009.02428) for unary homs, and the definition for multi-homs, as the check says. With typed colours, this definition is also the natural one: a BM-algebra whose right action is fixed to □.

**F3. Step 2 is a relative statement.** "Constant on □" fixes the restriction to □ × [1]^⊔ to be the projection to □ followed by the given inclusion. Sending each e_K to an identity is weaker. So the operad wanted is the pushout of P̂ × [1]^⊔ ← □ × [1]^⊔ → □. That pushout is the localisation at the e_K provided the localisation of □ × [1]^⊔ at the e_K is □. The ρ-argument of step 3, applied to □ × [1]^⊔ alone, gives this. One sentence.

**Step 3 holds.** ρ sets the level of every cube colour to 0 and is the identity on the other colours. It is a map of operads, because lowering the level of an input only weakens the condition i ≤ j, and outputs with cube colour go to level 0 together with their inputs. ρ ∘ ι = id, and e : ι ∘ ρ ⇒ id has its components in the localised class, which ρ inverts. So ρ is the localisation. (The phrase "precomposition with e_K" describes only the inputs.)

**Step 4 holds.** R's operations are P̂'s when i⃗ ≤ j, with no condition from the cube. So 𝓔 of the result at ((x⃗, i⃗); (y, j)) has the same presheaf on cubes as 𝓔(x⃗; y), and density gives the formula. *Small point.* Campion's density (arXiv:2209.09376) is proved for (∞,∞)-categories in the inductive sense. 𝓔 should be read in that sense, which is the one the soundness model uses (`kernel-soundness.md` row 42 cites the same result).

**Tests.** I recomputed four rows of §4's table from R: one directed α, a directed loop, two spine nodes, a 3-cell. Each agrees. The loop row uses ♯ in its own last slot, which the typing allows.

## 3. Consequences

- **§3 of the check (uniqueness of fillers)** uses only the formula at spine profiles, so it is unaffected.
- **E20's semantic half** is complete at argument level once F1–F3 are applied.

## 4. Owners

F1–F3 go to the author of the check, "Check the strict inner interchange proof". Ledger E20 records them.
