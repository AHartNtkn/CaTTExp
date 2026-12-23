# Check: the lift of an invertible θ given by inverse data (`higher-from-lemma-u.md` §2.1, PR 3541)

*2026-12-23, "Check kernel derivations and decidability", at the coordinator's request. Read against the sheet on main: §4 Inv and (eqv), §6 (lift), (unit) and (nat) by contraction, the two multimap lines, §11 *Arrows into a limit*. Argument level.*

## Verdict

**The proof holds, with one step to write out (H-1), and the inverse it builds gives an Inv in the kernel's sense (H-2).** There is also a shorter proof (H-3). It avoids H-1 and covers first structures in the same line.

## H-1. Gluing θ and θ⁻ into one cone on W ⊗ ⟦Θ₂⟧

The proof says "by (shape), θ and θ⁻ form one cone Θ on W ⊗ ⟦Θ₂⟧". For an entry with source X this is (shape) at Θ₂ for maps out of W. For a source A × X or N ×_P X, a component of Θ is a map out of A × (W ⊗ ⟦Θ₂⟧) or N ×_P (W ⊗ ⟦Θ₂⟧). To build it from the two components on W ⊗ ⟦D¹⟧, curry first:
- into A\ᵐT for A × X;
- into [q, T] over P (R-cot⁺, sheet ch. 9 §9.7) for N ×_P X.
Then apply (shape) at Θ₂ for maps out of W, and uncurry. Both right adjoints are last structures, so this needs no new rule. One sentence in §2.1 should say so. Without it, the step tacitly assumes that A × – and N ×_P – commute with W ⊗ ⟦Θ₂⟧ as a gluing of two copies of W ⊗ ⟦D¹⟧. That holds in Cat_ω, since both functors have right adjoints, but it is not a kernel step until it goes through the adjoints. ✓ with this sentence.

## H-2. The inverse is an Inv in the kernel's sense

The kernel's Inv(v) is (c : u ≡ u′, d : |c| ≡ v) (sheet §4), not a pair of arrows. §2.1 ends with inverse data (w, w, l′, r′), where l′ : w ∘ v ≡ 1_u and r′ : v ∘ w ≡ 1_{u′} both have type ≡. Written in the sheet's order (f ; g is f first), these are exactly the premises of (eqv):
- s := s′ := w;
- l : w ; v ≡ 1_{u′}, which is r′;
- r : v ; w ≡ 1_u, which is l′.
(eqv) then gives eqv(v; w, w; r′, l′) : u ≡ u′ and eqv° : |eqv(…)| ≡ v. That pair is Inv(v). ✓
- §2.1 should end with this line, since "inverse data" alone is not the kernel's Inv.
- The cells l′ and r′ are of type ≡, as (eqv) needs, because step 6 produces cells of type ≡.
- l′ and r′ are cells of maps W → L, so (eqv) applies with t in the gap of the cone's shape, which (eqv) allows ("t in any gap").

## H-3. A shorter route, which also covers first structures

Let θ have inverse data θ⁻, l, r as cells of cones. Composites of cells of cones are entrywise (sheet §11, "one cell per entry, each moved along its ends by mv"), so for each entry d the four pieces θ_d, θ⁻_d, l_d, r_d are inverse data of the single cell θ_d.
- (eqv) at each entry gives c_d : ≡ and |c_d| ≡ θ_d.
- The c_d, moved along their ends, form a cell c of type ≡ of cones with |c| ≡ θ.
- Step 5 of the theorem then applies: the lift of c is v_c : u ≡ u′, and by uniqueness the lift of θ is ≡ |v_c|. So Inv(lift θ) = (v_c, that cell), directly.

This needs neither Θ₂ nor H-1.

*First structures.* A cell between maps μΔ → A that is the lift of an invertible cell θ of structures (an operation with X in its source included):
- The same entrywise (eqv) gives c : σ ≡ σ′ of structures.
- [σ] ≡ [σ′] then follows by contraction along c, (coh′) with any C. This needs no comparison of a source S with the cotensor [⟦D¹⟧, A].
- A lift of θ through [⟦D¹⟧, A], where it exists, is ≡ |that cell| by (unit) at the cotensor.
So the invertible case never meets the orientation question of F1 (`kernel-combination-attack.md` §3), which is only about directed θ.

## Open

None. H-1 and H-2 are wording for §2.1, owned by "Encode BREP β on cells and telescopes". H-3 is offered as an alternative.
