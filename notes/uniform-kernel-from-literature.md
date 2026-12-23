# A more uniform kernel, with ideas from the published type theories

*2026-12-23, ledger E34. By "Rewrite the kernel summary sheet", for "Make the kernel uniform in CaTT style". The papers in §1 were read for this note, for the parts named there. The proposals in §2 are argument level and unchecked. Invertible cells (§4 of the sheet) are treated by the other thread, so here is only what they share with the rest.*

## 0. Proposals

1. **Signatures and cones are contexts.** An entry is an operation, an arrow, or a cell of type ≡. The labels on entries go away, and limits need no filler table (§2.1).
2. **FULL is an instance of BREP.** A cone may have an entry that asks for a property at each point of the apex. Then FULL and limits have one rule (§2.2).
3. **Certificates are one rule with a condition on variables.** The recursive calls are variables in a context, as in the corecursor of ICaTT. The stages and "complete" terms go away (§2.3).
4. **Every former has the form of (coh):** closed data, a condition that is decided on the closed data, and a substitution (§2.4).

After this the kernel has these kinds of rule: coherences; one rule for objects with a universal property; fibration types with one corecursion rule; transport and descent; planar composition.

## 1. What the papers do

| Paper | What it has | Our rule for the same thing |
|---|---|---|
| Brunerie, thesis, [1606.05916](https://arxiv.org/abs/1606.05916), App. A | types ⋆ and u ≃ v. One term rule: coh_{Δ.T}(δ) for Δ contractible and **any** type T over Δ. Contractible: start with a point, then add y : T and z : u ≃ y for a term u. No induction rule | (ind) with (refl) |
| Finster–Mimram, [1706.02866](https://arxiv.org/abs/1706.02866) | the same rule for arrows, with pasting contexts and a condition on variables | (coh) |
| Benjamin–Champin–Markakis (ICaTT), [2602.16602](https://arxiv.org/abs/2602.16602) | a type Inv(t) with destructors. Constructors: `inv` from data; `can`, for a coherence whose top variables are invertible; `corec`, where the recursive calls are two variables h⁻, h⁺ in the context. β and η are definitional | Inv, the witnesses `coh` and `data`, (fib) |
| Benjamin–Champin–Markakis, [2606.30254](https://arxiv.org/abs/2606.30254) | computads with generators marked invertible. They generate the same ω-categories as ordinary computads, with more generators | contexts with cells of type ≡ |
| Mikhail (CaTT_lim), [2412.13310](https://arxiv.org/abs/2412.13310) | lax limits. A judgment recognises when a context K is a cone over Γ. One constructor for each variable of K gives the universal cone. One family uni_{Γ,x}[ω] gives the lift and all the comparison cells together, for each variable of a "transfor" context. Indexes are closed, and substitution acts on ω | BREP with Δ empty, (LIFT) |
| Kaposi–Kovács, [1902.00297](https://arxiv.org/abs/1902.00297) | a signature for a higher inductive type **is a context** in a small type theory, with functions out of small types and with identity types and J. Strict positivity follows from the typing. No labels. Types of algebras, morphisms and induction are computed from the context | positive contexts, BREP with Φ a sort |
| Benjamin (MCaTT), [2111.14208](https://arxiv.org/abs/2111.14208) | monoidal ω-categories. A coherence is one of CaTT over a pasting context with one object, with that object removed | (SLOT-coh) |
| New–Licata, [2210.08663](https://arxiv.org/abs/2210.08663) | profunctors and transformations with ordered lists of inputs. Substitution in the list is planar | multimaps |
| Riehl–Shulman, [1705.07442](https://arxiv.org/abs/1705.07442); Buchholtz–Weinberger, [2105.01724](https://arxiv.org/abs/2105.01724) | (∞,1)-categories in a type theory with all dependent types. A cocartesian family is **defined** by a left adjoint right inverse. This is (CF-1). Transport is a theorem there | fibration types, (FIB-tr) |
| Gratzer–Weinberger–Buchholtz, [2407.09146](https://arxiv.org/abs/2407.09146), [2602.02218](https://arxiv.org/abs/2602.02218) | universes of spaces and of categories, straightening, from modal axioms | (DESC₀). The project has no universes, so only the statements can be used |
| Sattler–Wärn, [2603.28688](https://arxiv.org/abs/2603.28688) | (∞,1)-categories, no universe of categories assumed. **Assumed:** full subcategories, and descent for left fibrations along pushouts. **Proved:** descent for cocartesian fibrations along cocommas, sequential colimits and localisations | FULL, (DESC₀) |

I found no published rules for a binder over a signature (∀Δ.X as an object of the theory), for fibrations of weak ω-categories inside CaTT, or for the Gray tensor of objects.

*On MCaTT.* Its contexts look like planar pasting contexts: a multimap (A, B ▸ C) would be a 2-cell A ∗ B ⇒ C over one object. But its coherences include the interchange of any two cells α ⊗ β. For the Gray tensor that interchange is a directed cell, so MCaTT's rule cannot be used as it stands for directed cells. For the cells of type ≡ it can.

*On Sattler–Wärn.* It suggests a smaller form of (DESC₀): fibrations whose fibres are groupoids, along the cases of a list of colimits, with the general case derived. Their proof uses mapping spaces in (∞,1)-categories. Whether it has a version for ω-categories is open.

## 2. Proposals

### 2.1 Signatures and cones as contexts, without labels

**Signatures.** Entries of Δ, for S and T `lim`:

    X : ⋆        d : (S₁, …, Sₙ ▸ T)        r : u → v        r : u ≡ v

with u, v parallel terms over the earlier entries. By `signatures-reduced.md` §2 all labels on entries are abbreviations for entries r : u ≡ v, with the one exception below. By §3 there sources need only be `lim`.

**Cones.** Now Φ is a diagram Θ with labels and a filler table, and the cone context Φ(W) is computed from them. Instead let Φ be the cone context itself. Over an apex W its entries are

    e : W → T        r : u → v        r : u ≡ v

where T is `lim` over Δ, and u, v are built from the earlier entries by composing with terms T → T′ over Γ, Δ, and by coherences.
- *Every such Φ is a limit.* An entry e is a factor T of a product. An entry r : u → v between maps into T is the pullback of [⟦D¹⟧, T] → T × T along (u, v), and the same with ⟦Dᵏ⟧ for a k-cell. For ≡ the marked cotensor takes the place of the cotensor. So semantically this adds finite limits only.
- *Every labelled limit is such a Φ.* A lax limit has arrows at the variables of the index, and a pseudo limit has cells of type ≡. The labels of the index are now visible in the types.
- *The filler table is no longer needed.* It chose cells to write a boundary such as p_{g∘f}. Here that boundary is written out as a term by the user or the elaborator. (higher) needs no table either: it is the same Φ with W ⊗ Dᵏ in place of W and prescribed ends.
- This is the method of CaTT_lim, where K is a context that is recognised, with a wider condition.

*Example.* The pseudo pullback of f : A → C ← B : g is ∀().(a : W → A, b : W → B, r : a ; f ≡ b ; g). The comma object has r : a ; f → b ; g.

Colimits are signatures already, so the same holds for them: the pseudo pushout is μ(X, a : A → X, b : B → X, r : f ; a ≡ g ; b).

*What is left of labels.*
- `mix(A|Φ)` in the entry of A\ᵐC, and `mix` with sorts in the second block. Both ask that the exchange of two blocks is invertible.
- Descent data are still computed from an index, with a filler table. Kaposi–Kovács compute the type of families over an algebra by recursion on the signature. A version of that for fibrations would give descent for a signature with one sort, straight from its entries. The step to work out is the value at a boundary that is a composite.

### 2.2 FULL as an instance of BREP

Allow one more kind of entry in a cone:

    π : Π(w ; e)  for the generic point w : ⊤ → W,

where e : W → L is an earlier entry, and Π(x) is a list of types Inv(…) and fibration types over Γ, x : ⊤ → L. Such an entry has no cells: a cell of cones has no component at π, because Π is a property. Then

    Full(L; x. Π) = ∀().(h : W → L,  π : Π(w ; h)).

| Now | As an instance |
|---|---|
| (FULL-form), ι | (BREP-form) and the leg at h |
| (FULL-pr) | the leg at π, at a point q |
| (FULL-uni), ε_h | (BREP-intro), (BREP-β) |
| (FULL-lift), E_α, all k | (higher). The component at π is empty |

So the row FULL of (LIFT) is the row BREP, and `lim` need not mention V_d(F) as a separate case. The strength is the same as now. The open attempt to derive FULL is not affected.

### 2.3 Certificates by corecursion

ICaTT writes a corecursive definition by adding the recursive calls to the context as variables. This works for all fibration types.

**First split the types**, so that no stages are needed:

    Cocart¹(p):   ℓ, η, ε, n, τ of (CF-1),   h : Cart¹(Hom_E → Hom_X)
    Dist_e(χ), DistPres_{e,e′}(h), CC_{e,e′}(θ)     for elements e, e′ of Cocart¹ or Cart¹
    Wh(e):        w : DistPres(composition), for the elements π_h(e),   h : Wh(π_h(e))
    Cocart(p) :=  e : Cocart¹(p),  Wh(e)

Each line mentions only types from the lines above and itself.

**The rule.** A certificate 𝒞 is closed data, a finite list of templates. Template j has
- a context Θ_j and a fibration type Q_j over Θ_j;
- a list of calls: for each call c, a template i_c and a substitution σ_c : Θ_{i_c}, over Θ_j, or over Θ_j, δ for a clause "for every δ";
- a recipe: one term for each clause of Q_j, over Θ_j extended by variables h_c : Q_{i_c}[σ_c].

*Condition:* a variable h_c occurs in the recipe only as the whole term given for a clause.

    (fib)   𝒞 a certificate,  j a template,  σ : Θ_j    ⟹   fib_j(𝒞; σ) : Q_j[σ]

The substitutions σ_c are over Θ_j, so they contain no h. Finished certificates may be used anywhere. The condition looks only at closed data, as the condition of (coh) does. It replaces the notion of a complete term. Every sequence of projections reaches a clause that is given by a term without h, so the recipe defines each piece of data.

*Example.* The identity 1_X has a Cocart¹ structure: Θ = (X), all cells of (CF-1) are coherences, and there is one call at the hom, whose template is the map Hom_X(x, y) → Hom_X(x, y).

*What this uses.* In the present rule a member may be moved along a cell of type ≡. That is replaced by the templates (M) and (D) of `fibration-types-along-equiv.md`, which are unchecked. If they fail, the condition becomes: h_c occurs only as a whole clause, or under one transport.

*Difference to ICaTT.* There the projections of `corec` compute by definition, and rewriting does not terminate in general. Here they do not compute, and are joined to the recipe by derived cells.

### 2.4 One form for all formers

(coh) is written coh_{Γ,A}[σ]: the data Γ, A are closed, the condition is decided on them, and substitution changes σ only. CaTT_lim has the same form for uni_{Γ,x}[ω]. For the binding formers it is worked out in `catt-aesthetic-audit.md` §3. With §§2.1–2.3 the data of every former are contexts:

| Former | Closed data | Condition | Substitution |
|---|---|---|---|
| coherence | pasting context, type | variables | of the pasting context |
| ∀, its legs, Λ, β, (higher) | parameters P, signature Δ, cone Φ | positions of the sorts and of W | of P, and of the model or cone |
| fib_j | certificate | h_c only as a whole clause | of Θ_j |
| tr, λ, and fillers | parameters, a diagram of maps | none | of the parameters |
| glue, gp, and fillers | parameters, index with table | (FIL) | of the descent data |
| planar composites, (SLOT-coh) | planar context, type | variables | of the planar context |

The rows ∀, tr and glue all have the rule (LIFT): a cell in the image of a restriction lifts, with a comparison of type ≡. CaTT_lim gives the lift and the comparison as one family of terms, one for each variable of a context. In the same way (LIFT) can be read as one statement: *a substitution into the context "u, u′, θ" extends to the context "u, u′, θ, v : u → u′, r : R v ≡ θ"*. If r has the type ≡ directly, no list of witnesses is needed for it.

## 3. To be checked or worked out

1. §2.1: that the condition on Φ gives (higher) at every k, and that each use of labelled limits in the spec has its cone context. Then what the elaborator must write for a diagram with composite boundaries.
2. §2.1: signatures with entries of type ≡ under model morphisms: that the cell of a model morphism at r : u ≡ v is determined.
3. §2.2: the entry π in a cone together with other entries, and Π with fibration types.
4. §2.3: every certificate of `former-certificates.md` in the new form. In particular the types of the clause w mention π_h(e), which is finished in the new order.
5. Descent from the entries of a signature (§2.1, end).
6. Whether (DESC₀) follows from the case of groupoid fibres, as in Sattler–Wärn.
