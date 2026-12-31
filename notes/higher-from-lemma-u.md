# (higher) from the first-or-last rule

*2026-12-23. By "Encode BREP β on cells and telescopes", for "Prove the whole kernel sound" (S.4) and "Rewrite the kernel summary sheet". Argument level. Checked once (independent reader, CORRECT WITH FIXES, fixes applied below). This replaces the proof of `brep-without-higher-cells.md` §2, which was written for the binder ∀Δ.Φ, by one for the rule of sheet §6: (form), (lift), (unit), (nat), (nat-β), and (shape). It uses Lemma U (`ad-hoc-primitives.md` §2.3, read in both directions, `reviews/binder-and-one-rule-check-2026-12-23.md` §6.3). It also answers `brep-without-higher-cells.md` §7 item 2.*

## 0. Result

The proof is much shorter than the one for the binder. Step 1 of the old proof showed that R_W : 𝒦(W, L) → Φ(W), f ↦ π ∘ f, is an equivalence of spaces. That needed the loops Sⁿ, and S(W) ⊗ Sⁿ ≃ S(W ⊗ Sⁿ) for every linear source. Under the new rule, Step 1 is Lemma U for the cone: the fibre of R_W over a cone c is the space of morphisms c → υ, and Lemma U says that this space is contractible. Step 0, (shape) as an equivalence of spaces, is still used, and is now Lemma U for the first structures ⟦Θ⟧ and W ⊗ – (§1). What remains is the old Step 2, and (shape) at ⟦Dᵏ⟧ and ⟦∂Dᵏ⟧.

So §7 item 2 of the old note is **not needed**. For directed cells, its analogue is **false** for four of the six linear forms (§3). The sheet's definition of a k-cell of cones, as a cone whose apex is W with a shape ⟦Dᵏ⟧, is the right one. It must not be read entry by entry.

## 1. Setting

Let Δ be a cone over Γ: a last signature with one carrier X, all of whose targets are over Γ. Its sources are linear: one S(X) per entry, plus objects over Γ. Below, W is the apex object at hand, and S(W) is S at it. Write L := ∀Δ, π := υ, and Λc := [c]. Then:
- a structure c of Δ on an object V is a cone with apex V;
- a morphism c → π is a map f : V → L with, for each entry d, a cell c_d ≡ S_d(f) ; π_d. Each target is over Γ, so T(f) is absent. These cells are a cell c ≡ π ∘ f of cones, in the sense of the sheet: one cell per entry, each moved along its ends by mv.

Put W_k := W ⊗ ⟦Dᵏ⟧ = μ(X, m : (W, ⟦Dᵏ⟧ ▸ X)), and similarly W_∂ := W ⊗ ⟦∂Dᵏ⟧. By the first structure of this signature and Lemma U for it, maps W_k → Z are the multimaps (W, ⟦Dᵏ⟧ ▸ Z). By (shape) these are the k-cells between maps W → Z. *Step 0 of the old proof* is the statement that these identifications are equivalences of spaces, at cells of type ≡ too. For maps out of W_k it is Lemma U for μ(X, m). For the multimap form (W, ⟦Θ⟧ ▸ Z) Lemma U is not literally stated, since it speaks of morphisms of structures. There it follows in the same way from the second line of (shape) and contraction: two multimaps with ≡ restrictions are ≡, and the cell is unique by the same argument one level up. A cone carrier may also be the list (W, ⟦Dᵏ⟧) (sheet §6, Notation); W_k is used here only so that every carrier is one object.

**Definition (sheet §11, made precise).** Let u, u′ : W → L be parallel (k−1)-cells, packed as one map ū : W_∂ → L by (shape). A **k-cell of cones from π ∘ u to π ∘ u′** is a structure θ of Δ on W_k, together with a cell b : θ|_∂ ≡ π ∘ ū of structures on W_∂. Here θ|_∂ is θ restricted along W_∂ → W_k.

*Precision for the sheet.* For k ≥ 2 the two ends of ⟦Dᵏ⟧ share their boundary. So "θ's restrictions to the two ends are ≡ to c and c′" must be read as one cell over ⟦∂Dᵏ⟧, as b is here. Two separate cells could disagree on the common boundary, and the theorem would then be false: the lift would have to have two different ends there.

## 2. The theorem

> **Theorem.** Let θ, with b, be a k-cell of cones from π ∘ u to π ∘ u′, for k ≥ 1. Then there is v : u → u′ with π ∘ v ≡ θ, relative to b. The pair (v, π ∘ v ≡ θ) is unique up to ≡, at every level. If θ is a cell of type ≡ of cones, so is v.

*Proof.*
1. *The lift.* (lift) at θ gives [θ] : θ → π, a morphism on carrier W_k. Its map is v₀ := [θ] : W_k → L, and its cells are e : θ ≡ π ∘ v₀. By (shape), v₀ is a k-cell between two parallel (k−1)-cells of maps W → L, packed as v₀|_∂ : W_∂ → L.
2. *The ends.* Both [θ]|_∂ and ū are morphisms into π on carrier W_∂, the first from θ|_∂ and the second from π ∘ ū. Here ū comes with identity cells, and it is moved along b to a morphism from θ|_∂. Restricting a morphism along a map of carriers i : V′ → V gives a morphism. The targets are over Γ, so T(f) is absent. At an operation entry d the new cell is S_d(i) ; e_d, composed with S_d(i) ; S_d(f) ≡ S_d(i ; f), the functoriality of the linear S_d, which comes from "Change of structure" and Lemma U for its μΔ′. At a cell entry r its ends are moved by mv along these cells. For a source N ×_P X, i is over P. Restriction along ⟦∂Dᵏ⟧ → ⟦Dᵏ⟧ is, under (shape), taking the boundary. By Lemma U for the structure θ|_∂, the two morphisms are joined by a cell of type ≡ of morphisms. It is a cell q : v₀|_∂ ≡ ū of maps W_∂ → L, with a cell between e|_∂ and b moved along q. By (shape) at ⟦∂Dᵏ⟧, q is a pair of cells v₀|_{∂⁻} ≡ u and v₀|_{∂⁺} ≡ u′ that agree on the common boundary.
3. *Moving.* Put v := mv(v₀; q), the k-cell v₀ moved along q. It is a cell u → u′, and π ∘ v ≡ θ is e moved along q. Relative to b, this is the cell found in step 2.
4. *Uniqueness.* Let (v′, e′, q′) be a second lift. Both (v₀, e) and (v′, e′) are morphisms θ → π on carrier W_k. By Lemma U they are joined by a cell ℓ. Its restriction ℓ|_∂, composed with q and q′, is a second cell between ū and itself, besides the identity. By Lemma U one level up, the two are joined. So ℓ can be corrected to fix the boundary, and (v, e) ≡ (v′, e′) relative to it. At the next level, repeat with Lemma U at the next level. This is the usual fact that, for a map of contractible spaces, here restriction from W_k to W_∂, every fibre is contractible.
5. *Invertible θ.* If θ ≡ |c| for a cell c of type ≡ of cones, step 6 gives v_c : u ≡ u′, and |v_c| : u → u′ has π ∘ |v_c| ≡ |π ∘ v_c| ≡ |c| ≡ θ. By uniqueness the lift is ≡ |v_c|, so it is invertible. For θ given by inverse data, see §2.1.
6. *Cells of type ≡.* Let θ : π ∘ u ≡ π ∘ u′ be a cell of type ≡ of cones, at the same carrier W. Then u′, moved along θ, is a morphism π ∘ u → π. The map u is another, with identity cells. Lemma U joins the two by a cell v : u ≡ u′ of maps, with π ∘ v ≡ θ. (shape) is not used here. ∎

*What is used.* Steps 2 and 4 use Lemma U at structures on W_∂ and W_k. Its first level uses (nat) at c := [–], including at its cell components, (unit), and nat_d(h) ≡ h_d from the (nat-β) lemma. Its higher levels use only contraction. By sheet §11, (nat) and (nat-β) at cells follow from (nat) at maps and (shape). (shape) is used at ⟦Dᵏ⟧ and ⟦∂Dᵏ⟧. ⟦∂Dᵏ⟧ is not a pasting context, but it is a finite Θ whose boundaries are variables, which is all that (shape) needs. The term boundaries of (shape) (Sⁿ, with refl in a boundary) are not needed. (lift) is used once, at θ. Nothing is bound in Γ, so the first-or-last rule's stability under substitution covers the rest.

*Direction.* A lift has the direction of θ: v is a cell of the same kind as the shape ⟦Dᵏ⟧ in θ's carrier. No cell of the opposite direction arises.

*As terms.* Step 1 is one instance of (lift). Step 2 is one instance of Lemma U at level 1. Step 3 is one coherence (mv). Uniqueness at level j is Lemma U at level j + 1. Each of these is a finite term.

*Why the old Steps 0 and 1 go away.* The old proof had no Lemma U, since the binder's (uniq) speaks only of maps. It had to build the higher cells of 𝒦(W, L) from maps out of W ⊗ Sⁿ, which is why it needed Sⁿ and the commutation S(W) ⊗ Sⁿ ≃ S(W ⊗ Sⁿ). Lemma U gives the contraction at every level directly: a centre by (nat) at [–] and (unit), and the higher levels by contraction.

### 2.1 Invertible θ given by inverse data

*2026-12-23, same author, argument level. Checked in notes/reviews/invertible-lift-check-2026-12-23.md (holds, with the two additions H-1 and H-2 below, written in; H-1 restated for today's sources 2026-12-31).* Step 5 covers θ ≡ |c|. Here θ is given with inverse data: θ⁻ : π ∘ u′ → π ∘ u, and cells l : θ⁻ ∘ θ ≡ 1 and r : θ ∘ θ⁻ ≡ 1 of type ≡, as in sheet §4. The case shown is k = 1. For k ≥ 2, replace ⟦D¹⟧ by ⟦Dᵏ⟧ and composition by composition along the (k−1)-boundary.

*Composites of cells of cones.* Let Θ₂ := ⟦x → y → z⟧ be two composable arrows, and let c : ⟦D¹⟧ → ⟦Θ₂⟧ be the composite arrow given by (shape). Two composable cells α : a → b and β : b → c are, by (shape), one map out of W ⊗ ⟦Θ₂⟧. Their composite β ∘ α is its restriction along W ⊗ c. Cells of cones compose in the same way: a cone on W ⊗ ⟦Θ₂⟧, restricted along W ⊗ c. So (shape) has to be stated at Θ₂, which is globular, and the sheet's (shape) covers that.

*Lifts commute with composites.* The cones θ and θ⁻ agree on their common end π ∘ u′, up to their boundary cells. Move θ⁻ along these by mv, so that the ends agree as terms. Then, by (shape), θ and θ⁻ form one cone Θ on W ⊗ ⟦Θ₂⟧. (lift) gives [Θ], a map W ⊗ ⟦Θ₂⟧ → L. Its two restrictions are lifts of θ and of θ⁻. By uniqueness (step 4) they are ≡ to v := Λθ and w := Λθ⁻, relative to the ends. Restricting [Θ] along W ⊗ c gives w ∘ v, and its cells give π ∘ (w ∘ v) ≡ θ⁻ ∘ θ. Here θ⁻ ∘ θ is Θ restricted along c, and restriction along a map of carriers gives a morphism (step 2). So w ∘ v is a lift of θ⁻ ∘ θ.

*Inverse data for v.* The cell l joins θ⁻ ∘ θ to 1, and π ∘ 1_u ≡ 1 by (unit) and (shape). Step 6, the case ≡ with u and u relative to their ends, applied to l, gives a cell w ∘ v ≡ 1_u of type ≡. In the same way r gives v ∘ w ≡ 1_{u′}. So (w, w, these two cells) are inverse data for v, and π carries them to (θ⁻, θ⁻, l, r), up to ≡.

*What is used.* (lift) at one cone on W ⊗ ⟦Θ₂⟧, (shape) at Θ₂ and at ⟦D¹⟧, the uniqueness of step 4, and step 6. Nothing else is assumed. This closes the sheet's sentence "the lift of an invertible θ is invertible" for θ given by inverse data. If the kernel's invertible cells are |c| for c of type ≡ (sheet §4), step 5 already covered them. This section is for a cell that comes only with its inverse data.

*H-1, sources other than X.* "θ and θ⁻ form one cone on W ⊗ ⟦Θ₂⟧" is (shape) only at a source X. *[Restated 2026-12-31 for the sources of today's sheet (§6, the table of places), by "Check kernel derivations and decidability"; read by "Review the Rocq port", `reviews/unit-inputs-and-late-duals-reading-2026-12-31.md` §3: holds, H-1a and H-1b added.]* A last entry starts from (K⃗, X, K⃗′) or (K⃗, X.N, K⃗′). For the fixed objects K⃗, K⃗′, curry into the residual K⃗\T/K⃗′, by the residual case of (lift) for lists. For X.N = N ↓ X ≃ (N ↓ P) ×_P X (`extension-by-comma.md` §2; X ↓ N likewise), curry into the function object over P, ∀(V over P; e : (N ↓ P) ×_P V → T) (spec ch. 9 §9.7, R-cot⁺). X × A is the case N := A → ⊤. Then apply (shape) at Θ₂, derived from (arrow), for maps out of W, and uncurry. Both right adjoints are last structures, so no rule is added. Without this, the step tacitly uses that these functors commute with the gluing. That is true in Cat_ω, but it is not yet a kernel step. *H-1a, the order of the entries:* for a source X.N the map W ⊗ ⟦Θ₂⟧ → P is the value of the term x at the glued earlier entries. So glue the entries in their order, and glue a component at X.N as a map into the function object over this map to P. *H-1b, two shorter forms:* for (K⃗, X, K⃗′) the sheet's *Diagrams as inputs* (§6) glues in the multimaps (K⃗, W, –, K⃗′ ▸ T) directly. For X.N the function object can be written ∀(V; p : V → P; e : N ↓ V → T), an ordinary last signature, without the pullback. H-3 below avoids the step altogether.

*H-2, ending with Inv.* The kernel's Inv(v) is (c : ≡, d : |c| ≡ v), and inverse data alone are not Inv(v). The data (w, w, l′, r′) above, with l′ : w ∘ v ≡ 1 and r′ : v ∘ w ≡ 1, are exactly the premise of (eqv) in the sheet's order, with s = s′ = w, l := r′ and r := l′. So eqv(v; w, w; r′, l′) and eqv° give Inv(v).

*A shorter route (H-3 of the check).* Composites of cells of cones are entrywise. So (eqv) at each entry turns θ into a cell c of type ≡ of cones with |c| ≡ θ, and step 5 then gives Inv(Λθ) directly, with no Θ₂. The same route covers first structures, including an operation with X in its source: c : σ ≡ σ′ gives [σ] ≡ [σ′] by contraction, with no comparison of S with the cotensor.

## 3. §7 item 2 of the old note: S(W) ⊗ ⟦Θ⟧ against S(W ⊗ ⟦Θ⟧)

The question was whether a cone with apex W ⊗ Sⁿ is the same as an n-loop of cones, entry by entry, for every linear source. The theorem above no longer needs this. What is left is the question whether the sheet's definition of a k-cell of cones (a cone with apex W ⊗ ⟦Dᵏ⟧) agrees with the reading "one k-cell between maps S(W) → T for each entry". The second reading, with each cell in the gap after the single input S(W), needs S(W) ⊗ ⟦Dᵏ⟧ ≃ S(W ⊗ ⟦Dᵏ⟧). (If the cell of an entry (W, A ▸ T) is instead read in the gap after W, the W ⊗ A row agrees.) The table covers the one-step linear forms. Nested forms and general inversions are not listed, and the conclusion below does not depend on them.

| Linear S(W) | S(W ⊗ ⟦Dᵏ⟧) | S(W) ⊗ ⟦Dᵏ⟧ | Same? |
|---|---|---|---|
| W | W ⊗ ⟦Dᵏ⟧ | the same | yes |
| A ⊗ W | A ⊗ W ⊗ ⟦Dᵏ⟧ | the same, by associativity | yes |
| W ⊗ A | W ⊗ ⟦Dᵏ⟧ ⊗ A | W ⊗ A ⊗ ⟦Dᵏ⟧ | **no**. The first is a cell in the gap after W, the second one after A. A cell W → C/A is the first. |
| A × W | A × (W ⊗ ⟦Dᵏ⟧) | (A × W) ⊗ ⟦Dᵏ⟧ | **no**, already at W = ⊤: A × ⟦D¹⟧ against A ⊗ ⟦D¹⟧. A cell W → A\ᵐC is the first, a cell of entries whose mixed cells with A are invertible. |
| N ×_P W | N ×_P (W ⊗ ⟦Dᵏ⟧) | (N ×_P W) ⊗ ⟦Dᵏ⟧ | **no**, as for A × W (P = ⊤) |
| \|W\| | \|W ⊗ ⟦Dᵏ⟧\| | \|W\| ⊗ ⟦Dᵏ⟧ | **no**. The first is a groupoid, the second has the directed cell of ⟦Dᵏ⟧. A cell W → Core(Y) is the first, so it is invertible, as it should be. |

So, for directed cells:
- *The sheet's definition is the right one.* A cell into the limit ∀Δ is a cone at apex W ⊗ ⟦Dᵏ⟧, by the theorem. In each "no" row, the entry-by-entry reading gives cells that do not exist in the limit: lax cells across A, mixed cells with A that are not invertible, and directed cells into a core.
- *The sheet's sentence "a list of such cells, one for each entry"* is for cells of type ≡ only, and it is right there (step 5).
- *For a user:* to lift a list of cells of the entries, one has to show that they come from a cone at apex W ⊗ ⟦Dᵏ⟧. In the rows W ⊗ A and A × W this is a condition: the cells stand in the gap of W, or their mixed cells with A are invertible. This is the old label `mix(A|W)`, now stated by the type of the apex. It is not an isomorphism to prove.

For the loops Sⁿ of the old note, whose cells are all of type ≡, the old argument is plausible: such cells are central, and mixed cells with them are invertible. But it is no longer on the path of any result, so I did not check it.

## 4. What this changes

- Sheet §11, "Cells of cones": the proof is this note. Three text changes, **made**: the apex is W ⊗ ⟦Dᵏ⟧ (or the list (W, ⟦Dᵏ⟧)); the boundary condition is one cell over ⟦∂Dᵏ⟧ (§1); and Λθ in (higher) is the derived term mv([θ]; q), not (lift) itself.
- `brep-without-higher-cells.md` §2 was for the binder, which has left the kernel. Its Step 0 is now Lemma U for first structures, and its Step 1 is Lemma U for the cone. Its §7 item 2 is answered in §3: not needed, and false for directed cells in four of the six linear forms, where it is not wanted either.
- Inputs: Lemma U, marked [argued, unchecked] in `ad-hoc-primitives.md` §2.3, read in both directions in `reviews/binder-and-one-rule-check-2026-12-23.md` §6.3, with a later correction of its step 2 read by its author; (nat) and (nat-β) for cells by (shape) (`reviews/sheet-section-6-draft-check-2026-12-23.md` §2). Everything here rests on Lemma U.
