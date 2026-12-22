# Check of the nested-signature repairs (PR 1542)

*Thread "Verify the repaired inner interchange proof", 2026-12-22, ledger E11. Subject: the nested case of Proposition B.1 (`binder-representability.md` §2), `signatures-by-construction-2026-12-22.md` §8, and `rel(p; e)` in spec §3.7. By argument. Nothing was run.*

## 0. Verdict

**All three pass.** Two arguments need a change of order or of wording, and one hypothesis should be made visible.

| Point | Verdict |
|---|---|
| Nested case of B.1 | **Holds.** Steps 1 and 2 of B.1 must be run together along the telescope (§1) |
| `rec` into the restricted model commutes with substitution | **Holds, literally** (§1) |
| (T-init), (O-init-g) with nested sources | **Holds**, relative to (T-init) for fixed parameters, as stated. Step 1 should use the sorts of Δ only (§2) |
| Filtered colimits in Mod(I) are computed on carriers | **Holds** (§2) |
| No nested source in I | **Holds** (§2) |
| `rel(p; e)` | **Sound** (§3) |

## 1. Proposition B.1

**Substitution.** μΔ′(h) is `rec` at the model h*η′, that is, a leg of BREP for Δ′ at a model that is a term over the context of h. S″(h, 1) is defined by recursion on the *formula* S″, one nesting level down. The conjugating cells are built from h's structure cells by a recursion on targets. All three commute with substitution on the nose, since formers do. So S(π_{X,Δ})[σ] = S(π_{X,Δ}[σ]) = S(π_σ), which is what step 2 uses.

**Order.** Under (PAR) the entries of Δ′ may use *operations* of Δ, in points of homs and in boundaries of cells. Then h*η′ needs h to be a strong morphism on those entries, with its structure cells, and not only a map of carriers. For h = π_{X,Δ} these cells are the output of step 2. So step 1 for an entry of Δ needs step 2 for the earlier entries. The repair is to do steps 1 and 2 entry by entry. There is no circle, because step 2 at an entry uses only o_L for that entry and S(π) from the earlier ones. The same was already true without nesting, for sources Hom_F(x, y) and limits over earlier operations. *I added the sentence.*

**Identity, composition, `inv` cells.** For composition, restrict μΔ′(h′) : η_{P′} → h′*η_{P″} along h. This gives a morphism h*η_{P′} → h*h′*η_{P″} ≅ (h ; h′)*η_{P″}, by functoriality of S″, one level down. Both composites are then morphisms out of η_P into the same model, and J2 applies. For h ≅ h′ the two restricted models are joined by an invertible morphism on the same carriers, and J2 applies again.

**Step 5.** The path model σ^{S¹} needs S(lim) → lim S, which follows from the action on strong projections. So the all-levels argument is unchanged.

**The rule itself.** BREP-cone and (C2) for Δ mention S(h). For a nested S these are terms that use BREP for Δ′. The rule for Δ therefore refers to instances of itself at smaller nesting depth. That is well founded.

## 2. Truncation

**Step 1.** It says that the carriers of Mod(Δ, Δ′) preserve filtered colimits, "since all its sources and targets do". Read literally this is circular, since the sources of Δ include μΔ′ itself. Under (T-init)'s side condition Δ′ has no cells, and its sources are built from sorts, so Δ′ depends on the *sorts* of Δ only. Apply §7 with Δ replaced by its sorts, a family of objects Y. Then every source of (Y, Δ′) is a coproduct or finite product of sorts, parameters and nested objects of smaller depth, and the induction closes. *I added this.*

**Step 2, no nested source in I.** An operation of Δ marked `inv` needs a `lim` source, and μΔ′ is not in the clauses for `lim`. The marks of (T-init) given by bi-invertibility data are the same case: the inverses are operations with target S, so S must be `lim`. (PAR) is not the reason. It restricts the operations of Δ′ and not those of Δ.

**Step 3.** An `inv` operation of I has a finite product of sorts and parameters as its source, and a sort as its target.
- Finite products preserve filtered colimits in 𝒱, because 𝒱 is cartesian closed and the diagonal of a filtered category is cofinal. A filtered colimit of equivalences is an equivalence. So filtered colimits in Mod(I) are computed on carriers.
- F is a left adjoint, so F S U preserves them, S U does by step 1, and the initial algebra of the endofunctor F S U on Mod(I) is the colimit of its tower from ∅_I. The identification of models of Δ with algebras of F S U uses that no unmarked entry is a cell, which the side condition gives.

**A hypothesis to make visible.** "`trunc n` objects are closed under filtered colimits" is safe, but not for a formal reason. In the coinductively complete 𝒱, being complete is a condition along an infinite cell complex, so filtered colimits in 𝒱 are in general a completion of the levelwise ones. For `trunc n` and `grpd_k` objects, all cells above a fixed dimension are invertible, so completeness is a finite condition and the levelwise colimit is already complete. So the fact holds for the objects used here. It should not be quoted for general objects.

**`grpd_k`.** These objects are closed under all colimits. The ⊗ sources at k = 1 preserve filtered colimits in each variable, so the tower argument covers them as well. The datum version is as stated: S(core) needs a datum, and for S = μΔ′ that is (O-init-g) for Δ′ with the core as parameter. The cases that `grpd-datum.md` §4 leaves out (⊗ at k = 1, `inv` cell variables) stay out for the datum.

**The example.** List(X) = μ(L, n, c : X × L → L) meets the condition, so rose trees over a set are a set.

## 3. `rel(p; e)`

- *Sound.* t : W ⊗ Dᵐ → S with m ≥ k. If t ▹ p is invertible, so are all its components, that is, the images of the cells x ⊗ Dᵐ for cells x of W. These have level ≥ m ≥ k. Right orthogonality of p to Dʲ → Dʲ⁻¹ for j ≥ k makes the components of t invertible, and a cell of 𝒦(W, S) is invertible when its components are.
- *Decidable and stable.* The certificate names p and carries e for a term with a smaller certificate, so the check ends. "p grpd_k" is stable under substitution.
- *In the gluing.* Evidence must also be translated over spans (`kernel-soundness.md` §32.3, (B2)). At a vertex the certificate is rel(p_r; e_r), since declared marks are declared at every vertex. The displayed reading of the mark is the relative one of `brep-matching-and-nested-gluing-check-2026-12-22.md` §5, and it gives soundness of `rel` there: the rule supplies the syntactic member, and orthogonality the other. This is one more line for (B2)'s list. Owner: "Prove the whole kernel sound".

## 4. Open items

None for these three points except the line in (B2). (T-init) for `inv` operations of arity ≥ 2 stays as argued before, as the note says.
