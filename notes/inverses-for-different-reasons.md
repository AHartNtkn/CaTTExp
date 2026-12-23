# May two inverses of the same cell be identified?

*2026-12-23, ledger S101 and S66. By "Verify the repaired inner interchange proof", which also takes this question from "Settle what the surface may identify". [§§1–2 argued with explicit terms; §3 is a **sketch**. All unchecked.]*

Kernel: the one with ≡ (`kernel-without-marks.md` §1.1). Inv(t) = (c : a ≡ b, d : |c| ≡ t). A *reason* for t is an element of Inv(t). For e : Inv(t) write linv(e) for the inverse and λ(e) : linv(e) ; t ≡ 1 for its cancellation cell.

## 0. Answer

1. **There is always a cell.** Two reasons e, e′ for t are joined, and so are linv(e) and linv(e′), λ(e) and λ(e′) over that. The join is unique up to a cell, and so on.
2. **The cell alone does not allow an identification.** If the surface treats any two reasons as *the same term*, every invertible 2-cell 1_x → 1_x becomes trivial. This is a collapse (§2).
3. **What can be hidden** is the reason behind an inverse that is a symbol of its own: `f⁻¹` depends on f only, and is joined by a cell to linv(e) for each e, but is not equal to any of them. This is what the present kernel does with t⁻ˡ. It should be conservative; §3 is a proof sketch.
4. **So the surface may have one of these, not both:**
   - `f⁻¹` is the same for all reasons; or
   - `f⁻¹` *is* the g that the user supplied.

   With the first, g and `f⁻¹` are joined by a cell that the user or the elaborator names.

## 1. The join

`Inv_prop` (`rocq/Design/InvertibleCells.v`) gives c ≡ c′ and, over it, d and d′. ind along these gives the joins of linv and λ. For a term u(e) that mentions a reason, ind gives u(e) → u(e′) over the change of its type. Nothing more is needed for one replacement. The trouble starts when terms are used at types that have themselves been changed.

## 2. Two identifications that collapse

> **Proposition 1.** Extend the kernel with "e = e′ for e, e′ : Inv(t)" as an equality of terms. Then every α : 1_x ≡ 1_x is ≡ refl.

*Proof.* Take t := 1_x. Then |refl_x| ≡ 1_x by comp. Let e := (refl_x, comp) and e′ := (refl_x, comp · α). Both are elements of Inv(1_x). If they are equal, so are their second entries: comp = comp · α. Cancel comp. ∎

> **Proposition 2.** The same follows from the weaker rules linv(e) = linv(e′) and λ(e) = λ(e′), if linv and λ stand for the terms that the kernel defines by ind.

*Proof.* For the same e, e′ the first entry is the same, so linv(e) and linv(e′) are the same term already. λ(e) is made from linv(e) ; |c| ≡ 1 by moving along d. So d ↦ λ(refl_x, d) is an equivalence from the cells |refl_x| ≡ 1_x to the cells linv ; 1_x ≡ 1. If λ(e) = λ(e′), then comp ≡ comp · α. ∎

*Example.* Over x : ⋆ and α : 1_x ≡ 1_x, the cell α is not trivial: in K(ℤ, 2) it can be a generator. The braiding of α with itself would go as well. So neither rule can be allowed in the surface, not even silently.

*In the present kernel* the same happens if t⁻ˡ is made to depend on t alone **and** projections of supplied evidence compute. For evidence (1_x, l) and (1_x, l · α) for 1_x, the projections λ would be l and l · α. The kernel avoids it because supplied evidence is displayed in the term, and only the judgment's own t⁻ˡ is without evidence. This is one more reason for S92's change.

*Known.* This is the usual obstacle for strict proof irrelevance without uniqueness of identity proofs. Contractible types such as Σ_y (x = y) are propositions, and identifying their elements gives equality reflection (Gilbert, Cockx, Sozeau and Tabareau, *Definitional proof-irrelevance without K*, as cited in [arXiv:2304.10343](https://arxiv.org/abs/2304.10343)).

## 3. An inverse that forgets its reason

Let **(P□)** be the kernel with ≡ and one more operation, for t with a reason e:

    box(t) : Inv(t),        formed from any e : Inv(t), which is not part of the term.

So box(t)[σ] = box(t[σ]), whatever the reasons. There is no equation between box(t) and e. They are joined, since Inv(t) is a property. Then t⁻ˡ := linv(box(t)) depends on t only, and (M) of `marks-to-equiv.md`, without computing projections, maps to (P□) by a translation that is strict under substitution and under all binders. So (H) there follows from this statement:

> **Claim 3 [sketch].** (P□) is conservative over (P): if A is a type of (P) over Γ and has a term in (P□), it has one in (P).

*Sketch.* Find a model of (P□) in which a cell type over a context Γ of (P) is inhabited exactly when (P) inhabits it.
1. *The model.* Take simplicial presheaves on the contexts of (P), with the injective model structure. Its cofibrations are the monomorphisms, so every object is cofibrant. A type A of (P) gives the presheaf N(A) of its terms with iterated ≡ as higher simplices. Replace it by an equivalent fibrant one. By Yoneda, elements over the presheaf of Γ are the terms of A over Γ, up to ≡.
2. *Terms over contexts* (coherences, the constants) act on N, since each term acts on ≡-cells by ind, in all dimensions.
3. *Formers with a universal property* (BREP, FULL, (G-abs), the descent formers, ind) are determined up to a contractible choice by it: for each body the space of objects with a universal cone is contractible. The space of all such choices over the presheaf of bodies is a trivial fibration. The rules of (P) give a section over the discrete bodies, which are a subobject. **Since every monomorphism is a cofibration, the section extends to all bodies, strictly.** This replaces the infinite induction that (H) asks for.
4. *box.* Over the presheaf of cells t, let J be the subobject where Inv(t) has an element. Inv → J is a trivial fibration, because Inv is a property. J is cofibrant, so there is a section. It is box: it is a function of t alone and stable under substitution on the nose. It is not an inverse of Inv → J, so §2 does not apply.
5. A term of A in (P□) gives an element of N(A) over Γ, so N(A)(Γ) is not empty, and (P) has a term. ∎ (sketch)

*What is not written out.*
- (a) Step 2 for the types ⋆ and for multimaps: contexts with object variables, whose ≡ is equivalence of objects.
- (b) Step 3 for each former: that its rules give a contractible space of choices in every dimension. (LIFT) at → and ≡ is the statement needed. For the operation-like symbols of descent (`glue`, tr, the fillers) it is their uniqueness up to ≡.
- (c) Step 3 for bodies over the replaced types: the presheaf of Γ, Δ must be equivalent to the replaced extension.
- (d) The fibration types: they are properties, but have no ≡ in the syntax.
- (e) (coh) in the model at boundaries that are equal only after replacement.

*Literature.* The method of strict choices in the injective model structure is Shulman's, [arXiv:1904.07004](https://arxiv.org/abs/1904.07004). Conservativity of added strict equalities for type theories without uniqueness of identity proofs is Bocquet's subject, [arXiv:2010.14166](https://arxiv.org/abs/2010.14166) and [arXiv:2304.10343](https://arxiv.org/abs/2304.10343). As far as I read them (the abstract of the first and most of the second), they reduce it to a coherence condition and leave a general step as a conjecture. No theorem there applies as it stands: this kernel has binding formers and no Π-types.

## 4. What the surface may do

| Two terms | Identify silently? |
|---|---|
| `f⁻¹` and `f⁻¹`, found invertible for different reasons, nothing said about which | yes, if Claim 3 holds, with `f⁻¹` a symbol that does not unfold |
| the cancellation cells of `f⁻¹`, likewise | yes, under the same condition |
| `f⁻¹` and the g supplied in a proof that f is invertible | **no**; insert the named cell |
| two inverses g, g′ supplied by the user | **no**; the same |
| two elements of Inv(f), as terms | **no** (Proposition 1) |

*Until Claim 3 is proved,* the elaborator can do this without it: use one recorded reason per cell and context, and insert the joining cell where two reasons meet. `marks-to-equiv.md` Theorems 1–3 say when that suffices: always without binders, and with one layer of them.

*Together with the other surface equations* (S66). Claim 3's argument uses only that Inv is a property and that formers have their universal properties. Both still hold after adding equations that are conservative. So the two questions can be treated one after the other, once step 1 is available for the extended syntax.

## 5. Open items

| Item | Owner |
|---|---|
| Claim 3, items (a)–(e) | this thread |
| Independent check of §2 and of the plan of §3 | requested from the coordinator |
| The table of §4 in the surface notes | this thread, with "Settle what the surface may identify" |
