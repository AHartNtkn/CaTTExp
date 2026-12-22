# Check of `grpd-k-cotensor.md`: the cotensor datum for `grpd_k`, and a derivation of (OBJ-gap)

*2026-12-22, ledger S78, S90. By "Verify coherence for homwise Steiner diagrams", at the coordinator's request. By hand, argument level. I = ⟦D¹⟧. (W, ⟦Dʲ⟧, V ▸ S) is a cell with its slot between W and V.*

## Verdict

**The datum is right and can replace SUB's. Two of the note's open items close, both by one theorem (§2), which is new here and needs its own check.**

| Point | Result |
|---|---|
| Lemma R, Lemma U, (GRPD-intro) at the universal cell | **Correct**, also at k = 1 (§1) |
| (OBJ-gap): soundness, canonicity row | Sound. The row is right as a sketch (§3) |
| (OBJ-gap) as a rule | **It can be derived, for every k ≥ 2**, from (MIX-intro) with (GLB), (×-out) and (INV-pt) (§§2, 3) |
| Item G: is the (GLB) form used at k ≥ 2? | **Yes**, in the closure of the k-test, on which T_k rests. So option (iii) fails. But the form can be derived, by the same theorem (§4) |
| (O-init) for `grpd_k` carriers | Correct (§5) |
| Retract lemma | Correct (§5) |
| (O-colim) at k ≥ 2 | Correct given T_k, with one more assumption to state. **There is a shorter route that needs neither T_k nor the retract** (§5) |
| §9, k = 1 for K_A (added while this check ran) | Correct, with a remark on item G and one on T_k (§6) |

## 1. The datum

- *Lemma R.* Correct.
- *Lemma U.* Correct. (a ⇒ b): the component of ε_C at each generator is a Gray cell with ε_C as a factor. (b ⇒ c): I recomputed the boundary of e₁ ⊗ x in D¹ ⊗ Dᵏ. The component at the target (k − 1)-generator runs from the source face to the target face, so it is u_C with no change of direction, for every k. The top component runs from u_C to u_C. So the contraction ρ_k exists as described.
- *(GRPD-intro).* Correct. The premise is used once, at X := C_kC, α := u_C.
- *k = 1.* Nothing in §§1–3 uses k ≥ 2. ρ₁ : I ⊗ I → I is a connection. So the same text gives `grpd_1` as K_A wants it.

## 2. The globe test

> **Checked 2026-12-22 (`globe-test-gt-check-2026-12-22.md`): right, given (S1), which is a real gap at generic n.** (OBJ-gap) and the absolute (GLB) form are proved there without (S1).

**Theorem GT.** Let k ≥ 1, let h : S → Z be a map, and let p : S → B. Call a cell of S *vertical* if p sends it to an `inv` cell. Suppose that h sends every vertical globe U ⊗ 𝔻_n → S with n ≥ k to an `inv` cell, for U `grpd_1` and n generic. Then:
- (lax) h sends every vertical cell (W, ⟦Dᵏ⟧ ▸ S) to an `inv` cell, for every W;
- (oplax) h sends every vertical cell (⟦Dᵏ⟧, V ▸ S) to an `inv` cell, for every V.

Every level j ≥ k then follows, because the hypothesis at k contains the one at j.

*Shapes.* The hypothesis also covers cells (U ⊗ 𝔻_m, ⟦Dʲ⟧, 𝔻_n ⊗ U′ ▸ S) with j ≥ k. U′ moves to the left by the source clause for `grpd_1` and (×-out). The components of the cell at the generators of the shapes are globes of dimension ≥ k over U × U′. A cell into a cotensor by a shape is `inv` when its components are.

*Proof of (oplax),* by induction on k. (lax) is the mirror image, up to one difference in the last step at k = 1.

**k = 1.** Let t : (I, V ▸ S) be vertical, and put g := h t.
1. *g has mix(I | V),* by (MIX-intro) with (GLB). For a : (X, I ▸ I) and b : (I, Y ▸ V), with X and Y globes over groupoids, sq(g; a, b) is h applied to sq(t; a, b). That is a vertical 2-cell of S between shapes. So its image is `inv` by *Shapes*. Vertical: p t is `inv`, so it has the mark (the repaired (MIX-iso), `core-without-sub-check-2026-12-22.md` §3), and the square of a marked map is `inv`.
2. So g factors through I × V, by (×-out). Swap the factors. This gives a pseudo 1-cell g♯ between maps V → Z.
3. At a generic point v of V, g♯ is the h-image of the vertical arrow t(–, v), a globe of dimension 1. So g♯ is `inv` at a generic point, and `inv` by (INV-pt).
4. So g♯ is joined to a degenerate cell. By uniqueness in (×-out) the same holds for the map out of I × V, and for g. By (S-conj), g is `inv`.

For (lax), t : (V, I ▸ S), no swap is needed.

**k − 1 ⟹ k, for k ≥ 2.** Let q : I ⊗ Dᵏ⁻¹ → Dᵏ collapse {0} ⊗ Dᵏ⁻¹ and {1} ⊗ Dᵏ⁻¹ to points. Put

    S′ := I\S,    Z′ := I\Z,    h′ := I\h,    p′ : S′ → T := (S × S) ×_{B × B} I\B.

1. *The hypothesis descends.* Let γ be a vertical globe of S′ over T, of dimension n ≥ k − 1. Its components at the ends of I are `inv`. Its component at the arrow of I is an (n + 1)-cell of S, and it is vertical over B. Since n + 1 ≥ k, h sends it to an `inv` cell. So all components of h′γ are `inv`, and h′γ is `inv` by (LIFT-inv).
2. *The cell descends.* Let α : (⟦Dᵏ⟧, V ▸ S) be vertical. Then α ∘ q, with I curried, is a cell α′ : (⟦Dᵏ⁻¹⟧, V ▸ S′). It is vertical over T: its ends are degenerate, and p α factors through Dᵏ → Dᵏ⁻¹ up to an `inv` cell, so p α q factors through I ⊗ Dᵏ⁻².
3. By induction h′α′ is `inv`. Its interchanger with the arrow of I is `inv` by (INV-fac). That interchanger is h α, up to unit whiskers, because q sends e ⊗ e_{k−1} to e_k and the ends to identities. So h α is `inv` by (S-conj). ∎

*Why the level drops.* An arrow object I\S has vertical cells, over its two ends, that are one dimension higher in S. The attempts in the note and in `core-without-sub-check-2026-12-22.md` §5 fixed the level and raised the dimension, so they did not end.

*What it uses.* (MIX-intro) with (GLB), (×-out), (INV-pt), (LIFT-inv), (INV-fac), (S-conj), cotensors by I on both sides. It uses no SUB, no core, no object mark on S or Z, and (EQ-pt) only through (INV-pt).

*Not written out:*
- *(S1) Shapes, uniformly in n.* The components of a cell at 𝔻_n for generic n : ⊤ → ℕ. For each numeral n it is the lim presentation. For generic n it is an ℕ-induction along 𝔻_{n+1} ≃ Σ𝔻_n. The predicate is `inv` of one universal cell, so FULL over ℕ carries it.
- *(S2) The identification in step 3* of the interchanger with h α. It is a cylinder of coherences between cells with the same image (`grpd-datum.md` §3.3, Lemma F).

## 3. (OBJ-gap)

**Derivation.** Let C be `grpd_k`, k ≥ 2, and t : (X, ⟦Dʲ⟧, X′ ▸ C) with j ≥ k.
1. Curry X to the left. X\C has the datum, since X\[⟦Dᵏ⟧, C] ≃ [⟦Dᵏ⟧, X\C]. So take X = ⊤.
2. Apply Theorem GT (oplax) with h := 1_C, B := ⊤ and V := X′. Every cell is vertical, and the hypothesis is (OBJ-k) at a groupoid parameter, in the last gap. ∎

So (OBJ-gap) is redundant for every k, and k = 2 needs no separate argument. **Until §2 is checked by someone else, keep it as a clause.** It is sound, so nothing is at risk.

**The clause itself.** *Soundness:* correct, C ∈ Cat_{k−1} and the exponential ideal property for both Gray homs. *Row:* correct as a sketch. The totals half must read the glued datum as an equivalence, as the (EQ-pt) row does, and it uses the *lax* cotensor only. *Decidability:* correct.

**The five routes, with (EQ-pt) and (CYL-ind).**
- *Route 4, (EQ-pt),* can also be made to end, if it is run for the relative mark. Full faithfulness of Dᵏ⁻¹\E → Dᵏ\E over B is the same statement for [I, E] → (E × E) ×_{B × B} [I, B], and that map is relatively `grpd_{k−1}`. But its base case, k = 1 over a base, still needs §2's argument. So §2 is the shorter proof.
- *(CYL-ind)* does not help alone. It moves a mark along an `inv` cylinder, and here the cylinder to a degenerate cell is what is missing.

## 4. Item G: (GRPD-intro) with (GLB)

**A use at k ≥ 2.** `k-core-closure.md` §3, (K1), tests H_k by "(GLB-Σ) at the tail premise of SUB-uni", for every k ≥ 2. `k-test-closure.md` §1 lists it as an input, and closure is what makes T_k → Y pass the k-test. So option (iii), restricting (GLB) to k = 1, would break the k-cores. I searched the spec and the notes. The other uses are at k = 1: cut one and the low cores, through (GRPD-intro-rel).

**No new rule is needed.** Theorem GT (lax) gives all the forms:
- *(GRPD-intro) with (GLB):* h := 1_C, B := ⊤. The restricted premise gives the hypothesis, since a globe of dimension n ≥ k is a level-k cell at 𝔻_{n−k}, read through the collapse q′ of spec §3.9.
- *(GRPD-intro-rel) with (GLB):* h := 1_S, over p.
- *The k-test H_k(h) on globes,* which (K1) needs: h : S → Z, B := ⊤. This replaces the tail premise of SUB-uni, which K_A no longer has.

So (GLB) stays primitive for (MIX-intro) only. As in §3, keep the present rule until §2 is checked. **If SUB goes first, (K1) has to cite §2 or a primitive (GLB) for H_k.**

## 5. The concluders

- *(O-init).* Correct. Only level k of the use rule is read, at the variables s_X, ε_X of Δ. The entry forms are right: the source is `acc`, the target `lim`, and d_X is a covariant term.
- *Retract lemma.* Correct.
- *Lemma D, item 2:* correct. *Item 3:* a sketch, as the note says.
- *(O-colim) through T_k.* Correct, with one more assumption. The lifts of the vertices must agree along the arrows, and coherently at higher index cells. "Uniqueness up to an `inv` cell" gives the first only. Assume instead that t_k is monic, which is claim (i) of `groupoid-core.md` §1.31. The rule marks every index cell, so no lax cocone cell has to be lifted. That matters: at a lax arrow, W ⊗ I is not `grpd_k` when W is.
- **(O-colim) directly.** (The note's §9 found the same route independently.) Let L be the colimit. The map 1_L passes the k-test on each vertex, because the vertices are `grpd_k`. By the closure theorem (`k-test-closure.md` §0) 1_L passes the k-test, and that is the premise of (GRPD-intro). ∎ This uses the (k − 1)-core only, no T_k, no monicity and no retract. At k = 2 it needs the groupoid core only. Its status is that of the closure theorem, a checked sketch, for finite graphs.
- *(O-init-g)* through T_k: correct with the same assumption. I did not look for a direct route.
- *Upward step.* Step 3 of §2 suggests a shorter proof than (K2′) for levels above k: for θ of level j + 1 in 𝒦(W, C), θ ∘ q is a level-j cell of 𝒦(W ⊗ I, C), so it is `inv`, and its interchanger with the generic arrow of W ⊗ I is θ. It rests on (S2) alone. The author may prefer it.

## 6. §9 of the note, and corrections

*§9 (k = 1 in K_A).* Correct: the datum, the entries on INIT sorts, and the removal of Option A.
- *Item G.* §9 suspects that the uses of the (GLB) form have gone with SUB. They have not: see §4 for the k-test. The relative form, used for t : Q(X) → Y in the low cores, is also covered there.
- *T_k(L) `grpd_k`.* §9 says that this is not among the claims (i)–(iii) of `groupoid-core.md` §1.31. It follows from (i) and (ii). Let θ be a level-k cell of T_k(L). By (ii) t_k θ is `inv`, so it is joined to the degenerate cell on its source face. As t_k is monic, the same holds for θ. The closure route is still simpler.

*Corrections:*
1. §4 item H and the list of open items: (OBJ-gap) is derivable by §2 above, pending its check.
2. Item G: record the use at k ≥ 2, and the derivation.
3. §6: use the closure route for (O-colim). If the route through T_k is kept, add monicity to the interface.
4. §0 items 1 and 5 still say that `grpd_1` stays the SUB datum. Point to §9 there.

## 7. Items and owners

| Item | Owner |
|---|---|
| Independent check of Theorem GT (§2) | coordinator to assign |
| (S1) and (S2) written out | this thread |
| Corrections of §6 | "Derive groupoid marks from the core" |
| (K1) re-cited to §2 when SUB leaves the spec; (O-colim) by the direct route | "Get the groupoid core by comprehension" |
