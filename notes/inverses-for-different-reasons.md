# May two inverses of the same cell be identified?

*2026-12-23, ledger S101 and S66. By "Verify the repaired inner interchange proof", which also takes this question from "Settle what the surface may identify". [§§1–2 argued with explicit terms; §3 argued at the same level, through two facts H1, H2 about the syntax and a condition (f). All unchecked.]*

Kernel: the one with ≡ (`kernel-without-marks.md` §1.1). Inv(t) = (c : a ≡ b, d : |c| ≡ t). A *reason* for t is an element of Inv(t). For e : Inv(t) write linv(e) for the inverse and λ(e) : linv(e) ; t ≡ 1 for its cancellation cell.

## 0. Answer

1. **There is always a cell.** Two reasons e, e′ for t are joined, and so are linv(e) and linv(e′), λ(e) and λ(e′) over that. The join is unique up to a cell, and so on.
2. **The cell alone does not allow an identification.** If the surface treats any two reasons as *the same term*, every invertible 2-cell 1_x → 1_x becomes trivial. This is a collapse (§2).
3. **What can be hidden** is the reason behind an inverse that is a symbol of its own: `f⁻¹` depends on f only, and is joined by a cell to linv(e) for each e, but is not equal to any of them. This is what the present kernel does with t⁻ˡ. It should be conservative; §3 argues this. It needs a check.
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

> **Claim 3 [argued, unchecked; from Theorem 4 with H1, H2, (f)].** (P□) is conservative over (P): if A is a type of (P) over Γ and has a term in (P□), it has one in (P).

*Revised 2026-12-23.* The five open steps (a)–(e) of the first version are worked through below. The plan holds, with one change (step 3), and Claim 3 follows from two statements about the syntax of (P), H1 and H2, and one side condition, (f). All three are argued below. [argued, unchecked]

**What the claim depends on.** It is false for a binder that does not respect ≡. *Example:* let F take a cell c over Γ, z and return an object, with no rule about it. Let z ⊗ t be invertible for two reasons e, e′ that differ under the binder. In (P□) the objects F(z. linv(box(z ⊗ t))) for both reasons are one term. In (P) F(z. linv(e)) and F(z. linv(e′)) are unrelated, and an arrow between them would be new. So the universal property of every binding former has to be used, and a rule added later without one can break the claim.

> **H1.** The contexts of (P), with the projections Γ, Δ → Γ as fibrations, form a path category in the sense of van den Berg ([arXiv:1604.06001](https://arxiv.org/abs/1604.06001)).
>
> **H2.** For each rule of (P), the new terms that it gives for fixed inputs (the value of a former with its cone and comparison cells; a lift with its comparison cell; ind with comp) are determined up to a contractible choice, when the value is required to be universal.

> **Theorem 4 [argued].** H1, H2 and (f) imply Claim 3.

*Proof.* Let C be the category of contexts of (P), y the Yoneda embedding, and E the simplicial presheaves on C with the injective model structure, localised at y of the equivalences of C. All monomorphisms are cofibrations. An injective fibration between local fibrant objects is a fibration.

1. *Types as a tower.* A cell type of (P) over Γ, of a given shape t, is a map Γ → ∂Dᵗ into the context of its boundary, and a term is a lift to Dᵗ. For example Dᵗ = (x, y : ⋆, u, v : x → y, c : u ≡ v). Going up the shapes, factor y(Dᵗ) → Cell_{∂t} into a monomorphism that is a local equivalence and a fibration:

        y(Dᵗ) ↪ Cell_t ↠ Cell_{∂t}.

   So syntactic terms are literally elements of the model. By H1, the space Cell_t(Γ) has as components the terms over Γ up to ≡, and a component over a syntactic boundary contains a term at exactly that boundary, because ind moves it there. **So the fibre of Cell_t over A at Γ is non-empty only if A has a term over Γ.**

2. *Bodies.* Let Δ be a telescope of (P) over Ξ, and Δ̂ → y(Ξ) the pullback of the tower. Then y(Ξ, Δ) → Δ̂ is a monomorphism, and a **local equivalence**. *Proof.* The fibre of Δ̂ at σ : Θ → Ξ is the space of elements of Δ[σ] over Θ. By H1 it is computed by a frame Δₙ of Δ over Ξ (iterated ≡): its n-simplices are the elements of Δₙ[σ]. So Δ̂ is the homotopy colimit of the y(Ξ, Δₙ). Each Δₙ → Δ is an equivalence, and the index category is contractible. ∎
   Hence a body over Ξ, Δ in the syntax extends to Δ̂, uniquely up to a contractible choice, and every map Δ̂ → Cell_t is joined to a syntactic one.

3. *Formers.* Let Body be the presheaf of pairs (telescope, body) of the model, and Univ → Body the presheaf of values with universal cones. It is an injective fibration. It is a trivial one: a fibre is non-empty because by step 2 each body over Ξ is joined to a syntactic one, where (P) has the former, and contractible by H2.
   Let S ⊂ Body be the bodies whose restriction to y(Ξ, Δ) is syntactic. S is stable under substitution. On S the value is prescribed: the syntactic former. So is the cone on the syntactic elements of Δ. Univ → (values with a cone on syntactic elements only) is a trivial fibration by step 2. So the prescribed part lifts to a section over S, and since S ↪ Body is a cofibration, it extends to all of Body. Operations on (body, element), such as a leg or β, are treated in the same way, one group of outputs after another.
   *This is the change to the first version.* There the syntactic bodies were called a subobject of the space of bodies. They are not, since a body of the model has values at non-syntactic elements as well. S is the correct subobject. It is enough, because a body in S determines its syntactic part.

4. *Coherences.* A coherence is an operation on the elements of its pasting context Π, and its type is a CaTT type over Π. The model value is a lift y(Π) → Cell_t, extended to Π̂ by step 2. The side condition of the rule is about variables in a raw type without box, so it is the same in (P) and (P□).

5. *box.* Let J ⊂ Cell_→ be the arrows t over which Inv is non-empty. Inv → J is a trivial fibration by Theorem 3.2 of `kernel-without-marks.md`. J is cofibrant, so it has a section. The section is a function of t, strictly stable under substitution. It needs no agreement with (P), since box is a new symbol.

6. *Conclusion.* This is a model of (P□), strict under substitution. By steps 1 and 3, a type A of (P) over Γ, taken at the identity element of y(Γ), has its syntactic value. A term of A in (P□) gives an element of the fibre of the tower over A at Γ. By step 1, (P) has a term. ∎

*No coherence between two interpretations is needed.* The syntactic values are hit on the nose. That is what S is for.

**The five steps of the first version.**

| Step | Result |
|---|---|
| (a) ⋆ | (ind) allows B = ⋆, so A ≡ B is a path object for ⋆. Univalence holds: A ≡ B is joined to (t : A → B, Inv(t)), by (path), path° and ind. That (ind) does not allow the *motive* ⋆ does no harm, because the constant value already works |
| (a) multimaps | a shape is a finite list of objects with a boundary, so it is a context as in step 1. (ind) has ≡ between parallel multimaps, so these shapes have path objects |
| (b) formers | this is H2; see the table below. No rule was found that fails it |
| (c) bodies | proved: step 2 |
| (d) fibration types | the clause of (ind) for entries with a fibration structure says that they can be exchanged freely. So the path object of such an entry has no entry. This needs the five types to be properties |
| (e) coherences | proved: step 4 |

**H1.** *What is there.* refl, ind and comp are propositional identity types, for every type but the fibration types, and (ind) with further parameters is derived (`ind-without-marks.md` Prop. 1). That a syntactic category with such types is a path category is van den Berg's theorem, for type theories. Here the types are fewer, and the argument uses only path objects, ind with parameters, and telescopes. *What it needs:* (ind) with **every** type as motive. So the condition on the label `mix` has to go first (C1; the reason that it can is in `reviews/core-at-label-mix-check-2026-12-23.md`).

**H2.** One principle covers most rules. (LIFT) at → implies (LIFT) at ≡ and above: c ↦ |c| is an embedding of u ≡ u′ into u → u′ whose image is the invertible cells, and `lift(i)` says that lifts keep them. So a value with (LIFT) in all dimensions represents its cones as a space. Two values with universal cones are then joined by an equivalence, unique up to a contractible choice, which is a ≡ by (path).

| Rule | Why the outputs are contractible | State |
|---|---|---|
| limits, colimits, ⊗ and the other BREP rows | (LIFT), as above | argued |
| lift with cmp; ⟨h; π⟩ with ε; FULL | (LIFT), FULL-lift, and Inv is a property | argued |
| ind with comp | contractibility of (b, c : a ≡ b) | argued |
| path with path° | the pair is an element of Inv(t) | argued |
| (A1), (C1′), (a′), (CONN), (GLB) | elements of Inv of a given cell | argued |
| (G-abs) | restriction to a generic point is an equivalence of sections, by its row of (LIFT) | argued |
| tr_c with λ_c and its evidence | Let (T, χ) and (T′, χ′) be distinguished over c. (tr-cc) gives v : T ⇒ T′, invertible, with R(v) ≅ χ′. The fibre of R over χ′ is contractible by (LIFT) for R in all dimensions. So the pair is unique. Without the evidence it is not, since λ_c is not invertible | argued |
| (tr-lift) | fibres of R_{χ,T′}, the same (LIFT) | argued |
| (DESC₀) | Two families with R_μ G ≅ e ≅ R_μ G′: (DESC₁) lifts the composite to v : G → G′ over S, and its inverse, and (DESC₂) joins v ; v′ to 1. The fibre of R_μ over the given comparison is contractible. So (G, gp, comparison) is unique, by univalence for G | argued |
| (DESC_{k+1}) | the same fibres | argued |
| (DESC-univ) | an element of Inv | argued |
| fibration evidence, and the unit, counit and lifts read from it | any two elements of a fibration type are exchangeable by (ind), and so are their projections | argued |
| (LOC-fib) | nothing to show: it is a theorem, not a kernel rule | – |

**(f) Side conditions that read the raw term.** `acc` and `lim` read the object expressions of a signature. For step 3, each signature of (P□) must be joined, at each Ξ, to one that (P) accepts. *Induction on object expressions.* Each is a former applied to parts, and `acc` and `lim` depend on the head former, on the classes of its object parts, and on where sorts occur. Replace the parts by syntactic ones joined to them, of the same classes; the head stays. No transport is ever put at the head, because it would be an ind with motive ⋆, and (ind) has none. The cells u, v of an entry have no condition of this kind, so box may be replaced there freely. Only existence at each Ξ is needed. [argued, against the table of `acc` in `spec/kernel-summary.md` §6]

*What to check hardest.*
1. Step 2, that Δ̂ is computed by frames when the types come only with propositional identity types.
2. Step 3, that a leg, β or lift at a pair (body in S, syntactic element) is prescribed consistently with the value chosen before it.
3. H1 for a list of types that is not that of a type theory, multimap types included.
4. (f), if the full spec has a condition that reads more than the summary says.

*A dependency.* H1 needs (ind) without the condition on the label `mix`. The spec's (CYL-ind) no longer has it (2026-12-23, spec §3.9). The text of `kernel-without-marks.md` §1.1 for (ind) has to say the same.

*Literature.* The method of strict choices in the injective model structure is Shulman's, [arXiv:1904.07004](https://arxiv.org/abs/1904.07004). Conservativity of added strict equalities for type theories without uniqueness of identity proofs is Bocquet's subject, [arXiv:2010.14166](https://arxiv.org/abs/2010.14166) and [arXiv:2304.10343](https://arxiv.org/abs/2304.10343). As far as I read them (the abstract of the first and most of the second), they reduce it to a coherence condition and leave a general step as a conjecture. No theorem there applies as it stands: this kernel has binding formers and no Π-types.

## 4. What the surface may do

| Two terms | Identify silently? |
|---|---|
| `f⁻¹` and `f⁻¹`, found invertible for different reasons, nothing said about which | yes, if Claim 3 holds, with `f⁻¹` a symbol that does not unfold |
| the cancellation cells of `f⁻¹`, likewise | yes, under the same condition |
| `f⁻¹` and the g supplied in a proof that f is invertible | **no**; insert the named cell |
| two inverses g, g′ supplied by the user | **no**; the same |
| two elements of Inv(f), as terms | **no** (Proposition 1) |

*Until Claim 3 is checked,* the elaborator can do this without it: use one recorded reason per cell and context, and insert the joining cell where two reasons meet. `marks-to-equiv.md` Theorems 1–3 say when that suffices: always without binders, and with one layer of them.

*Together with the other surface equations* (S66). Claim 3's argument uses only that Inv is a property and that formers have their universal properties. Both still hold after adding equations that are conservative. So the two questions can be treated one after the other, once H1 and H2 are available for the extended syntax.

## 5. Open items

| Item | Owner |
|---|---|
| Repairs to Claim 3 that the check asks for | this thread |
| Independent check of §2 and §3 (steps 2 and 3 first) | "Settle what the surface may identify" |
| The table of §4 in the surface notes | this thread, with "Settle what the surface may identify" |
