# Choosing declarations: canonical closing commutes with substitution (R11, proof attempt)

*Thread "Build comparison cells for closed binders" (CCB), 2026-12-22. Port part R11; ledger S86. Kernel: `notes/archive/rocq-kernel-design.md`, with the change to the hooks from `reviews/rocq-kernel-design-closed-binders-2026-12-22.md` §4. Status: an argument with four lemmas. L1 and L2 are argued in full. L3's marks part is proved in Rocq for every table of formers with a stable hook (`rocq/Closing/Reading.v`, `judge_factors`, `body_factors`), so the per-rule check is not needed for marks; its typing part (the pattern is typed at the instance) is open. L4 is checked for BREP at Φ = X_i only.*

## Statement

**The open term.** Fix an open term t over Γ. A *binder occurrence* in t is a former applied to its data, such as ∀(Δ).X_i, Λ_Δ(c), β_σ or ι. Relative to such an occurrence, a subterm is *ambient* if it contains no variable bound by the occurrence. Variables bound by an enclosing occurrence do not count as bound here.

**Canonical closing.** cl(t) is defined by induction on t:

1. Variables and coh stay as they are, with cl applied to the arguments.
2. At a binder occurrence, first close its data recursively. Then take the *maximal ambient subterms* s₁, …, s_n of the occurrence, in order of first occurrence, and give each one a fresh parameter p_k.
3. The type of p_k is the generic globe of the dimension of s_k: p_k : (p_k⁻ ⇒ p_k⁺) over further fresh parameters for its boundary, down to ⋆.
4. Collect the equations that typing the abstracted occurrence demands: at each argument incidence, the inferred type must equal the expected type. Let μ be their most general unifier.
5. The index is (P, data) with μ applied, and the arguments are ρ = the s_k and their boundaries, with μ's identifications. The arguments are closed by cl.

**Claim (R11).** With the kernel's hooks reading through parameters, the following hold.

- **(a) Commutation.** cl(t[τ]) = cl(t)[cl(τ)] for every substitution τ of the ambient context.
- **(b) Translation.** Every open derivation Γ ⊢ t : A gives Γ ⊢ cl(t) : cl(A) in the kernel with declarations.
- **(c) Meeting.** In particular, whenever two forced faces of a derivation are equal as open terms, they are equal closed terms. So no comparison cell is ever inserted.

Without the hook change, (b) fails (review §4).

## L1. Canonical patterns are invariant under ambient substitution

Let τ substitute the ambient variables of an occurrence.

- **The skeleton does not change.** τ introduces no bound variables, so a maximal ambient subterm s stays ambient, and s[τ] stays maximal, because its parent still contains a bound variable. No new ambient subterm appears outside the s_k. So the abstracted occurrence, the skeleton, is the same before and after τ, and so are the parameters' generic types. Only the dimensions of the s_k enter, and τ preserves dimension.
- **The equations do not change.** The equations of step 4 are read off the skeleton alone, so they are the same before and after τ.
- **The unifier exists and is unique.** The equations are first-order: patterns are built from parameters, rigid bound variables and heads with closed indices, and no binder lies inside a pattern. They are solvable, because the actual arguments ρ solve them, since t is typed. So by Robinson's theorem μ exists and is unique up to renaming of parameters. Dependent typing adds the type equations of the parameters, which are also first-order, and ρ solves those too.
- **Conclusion.** The index of the occurrence in t[τ] is the index in t, and its arguments are ρ[τ]. By induction on t this gives (a). Nested occurrences inside indices are closed first, and τ does not reach them, because they sit under a closed index.

Ambient substitution covers more than the ambient context. The variables of an enclosing former's model are ambient for an occurrence nested in its body, so L1 also covers substitution of a model into a body. This is exactly the step that β's result takes.

## L2. Canonical indices reproduce themselves

Let I be an index produced by cl, and form its occurrence at the identity substitution over P. The maximal ambient subterms of that occurrence are P's variables themselves. Their typing equations are those of I, which already hold syntactically, so μ is the identity. Hence cl gives back I. This matters because `rule_of` writes heads into result types: for example, `beta`'s result contains `lam`'s own index at the identity, and E's `leg` at the model. Those heads are cl of the corresponding open terms over the generic arity.

## L3. Mark derivations factor through parameters (marks part proved in Rocq; typing part open)

*Update.* In the Rocq kernel, hooks and premises are read in a world that carries the instance of the variables. There `judge_factors` (`rocq/Closing/Reading.v`) proves that a term read in the world sending its variables to s, with the marks of s, has exactly the marks of its instance. If the kernel takes evidence for marks, the evidence has to agree across s in both directions (`evidence_moves`, `evidence_returns`). `body_factors` applies this to a body and its pattern. The rule-by-rule pass below is therefore not needed for marks. What remains is that the pattern is typed over P at the instance, which needs the parameters' generic types.

**What (b) needs.** Each premise of a former must hold over P under the induced marks if and only if it holds of the instantiated data over Γ. The "if" direction is the substitution lemma. The "only if" direction is the factorization. Take a derivation of a mark on p[ρ] over Γ and cut it at the positions of the s_k. Above a cut, the derivation is replaced by the induced mark of the parameter. Below the cuts, every rule applied mentions a bound variable, and its premises must still be available over P.

**The rules split into three kinds.**

1. **Rules whose premises are marks of immediate subterms.** These are (COH), read through F(Δ, μ_γ) one argument at a time, (DES), (DES-inv), (LIFT-inv) and (opq-mark). They factor directly.
2. **Rules that test syntax.** These are (FULL-mark) and (SUB-mark): "a composite ending in ι". They factor because of the change to the hooks: a composite ending in a parameter whose argument ends in ι⟨I⟩ counts, with the hook's data read from I.
3. **Rules that read the type of a subterm.** (SUB-tail) asks for "a cell of 𝒦(W, Sub(L; π)) of level > n". If Sub(L; π) is ambient, it is abstracted to an object parameter S. This factors only if S's induced object marks imply the tail, for example a `grpd_k` with the right k computed for Sub(L; π) by the object-mark judgment. The design induces object marks, and part R7 owns them. What must be checked is that the object-mark judgment gives Sub(L; π) exactly the mark that (SUB-tail) uses.

**What is left.** A rule-by-rule pass over chapter 3, and over §§6–7 of the kernel summary, confirming that every mark rule falls in one of the three kinds. I found no other kind. The rules that alternative premises affect, (INV-fac), (PS-fac), (OBJ-k), (OBJ-seg) and (OP-ps), are all of the first kind, with disjunctive premises. Disjunction factors as well: the derivation over Γ chose one premise, and the same premise holds over P.

## L4. The results of the formers are canonical closings of the open results

For each former, r.result over the arity must be cl of the open former's result at the generic arity. This is where L2 is used. For BREP at Φ = X_i, the records give the following.

- **`lam`:** W → ∀_E[υ]. The open result is W → ∀Δ.X_i. Its ∀ closes to E at υ, by L1 applied to E's own canonical form.
- **`beta`:** Λ[id] ; π_E[υ, id] ⇒ c. By L2 the Λ is cl of the open Λ at the generic arity. π is E's leg at the model, again by L2, and c is cl(c) by definition.
- **`lam_cell` and `beta_cell`:** the same argument, one dimension up.

The rest (FULL, SUB, cones, the DESC symbols) is the same check for each record and is not done.

## Proof of the claim from L1–L4

**(b).** Induct on the open derivation.

- Structural rules and (coh) commute with cl, because cl is a homomorphism on variables and coh.
- At a former, the premises transfer by L3, and the result is cl of the open result by L4 and L1.
- Every incidence, meaning a type that must equal an expected one, compares cl of two terms that are equal as open terms. So the two sides are equal closed terms, because cl is a function of the open term.

**(c)** is the last point applied to forced faces. For instance, in β ∗ β⁻″ the middle faces are cl(c)[σ] and cl(c″)[σ″], which by L1 are cl(c[σ]) and cl(c″[σ″]). These are equal, because c[σ] = c″[σ″] as open terms.

**What this says about the cost.** Comparison cells are needed only between terms that were not produced by cl. The example is the design's `other_declaration`: a declaration over (A, B) used at (A, A), against one written over (A). Under cl, ∀(X, g : A → X, k : A → X).X closes with two parameters, because typing does not force A = A at the two positions. So it is the first declaration at (A, A), not the second. A user who writes the second by hand has chosen a non-canonical declaration and needs the comparison map.

## Open

- **L3:** the typing part (the pattern is typed at the instance). The marks part is proved in Rocq. (SUB-tail) is covered once its hook is written and proved stable, with R7.
- **L4:** the records other than BREP at Φ = X_i.
- **Checks in Rocq.** The β ∗ β⁻″ instance of (c) is the prototype's `composite_accepted`, which is cl's output on this example. The hook counterexample needs FULL or SUB, which belong to R5.
- **Unification.** The claim that first-order unification suffices assumes that no pattern contains a binder. Nested binder occurrences are closed first, so they enter a pattern as heads with closed indices. This seems right, but it has not been checked against cones, whose index contains a model morphism.
