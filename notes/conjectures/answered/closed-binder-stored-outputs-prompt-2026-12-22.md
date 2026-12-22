# Closed binders whose outputs are computed from stored closed data: presupposition and translation

*A self-contained problem.*

## 1. Setting

**CaTT.** This is Finster–Mimram's type theory for weak ω-categories (E. Finster, S. Mimram, *A type-theoretical definition of weak ω-categories*, LICS 2017).

- Types are ⋆ and arrows t →_A u.
- A term is a variable or coh_{Δ,A}[σ]. Here Δ is a pasting context and A is a type over Δ that satisfies a decidable side condition on (Δ, A) alone.
- The data (Δ, A) are closed, substitution acts on σ alone, and conversion is syntactic.

**Notation.** f ; g is composition in diagrammatic order. ∗_j is composition of cells along a j-dimensional cell, and ∗ is ∗₁. α ▹ h whiskers a cell by a map. ⇒ and ⇛ are 2- and 3-cells. All of these are fixed coherence terms. A *weight* is an object W, the source of the maps a binder abstracts.

**A representable ∀ (open presentation).** A *telescope* Δ lists sorts X₁, …, X_m : ⋆ followed by arrows. The source of each arrow is an earlier sort or an ambient object, and its target is a sort. A *model* σ of Δ in Γ is a substitution for the variables of Δ. The *generic model* gen is Δ's own variables, in the scope Γ ⧺ Δ. The weight W and the maps f below are over Γ, so they do not mention Δ. A *body* is a cell over Γ ⧺ Δ of dimension k ≥ 1 whose 1-dimensional boundary is a pair of maps W → X_j (for k = 1, a map W → X_j). For W, a body and a model σ, the formers are:

- ∀Δ.X_j : ⋆;
- Λ on bodies of every dimension k ≥ 1 (Λc : W → ∀Δ.X_j for c : W → X_j, and Λα : Λa → Λb for a body α : a → b of dimension k ≥ 2);
- π_σ : ∀Δ.X_j → X_j[σ];
- β_σ and β⁻_σ on bodies of every dimension. On maps this is Λ(c) ; π_σ ⇒ c[σ]. On a body α of dimension n ≥ 2 it is the (n+1)-cell β_α : L_n → R_n. Here L₁ = Λα ; π_σ (a whisker), R₁ = α[σ], L_{j+1} = L_j ∗_j β_{t_j α} and R_{j+1} = β_{s_j α} ∗_j R_j for 1 ≤ j < n, with s_j α and t_j α the j-dimensional source and target of α. For α : a ⇒ b this is (Λα ▹ π_σ) ∗ β_b ⇛ β_a ∗ α[σ];
- η and η⁻ on maps f : W → ∀Δ.X_j (η_f : Λ(f ; π_gen) ⇒ f), and on 2-cells between such maps (the 3-cell cylinder Λ(γ ▹ π_gen) ∗ η_{f₁} ⇛ η_{f₀} ∗ γ);
- the cone rule and its reverse. A model morphism h : σ → τ has a map h_i : X_i[σ] → X_i[τ] for each sort, and for each arrow x : S → X_i of Δ a cell x[σ] ; h_i ⇒ h_S ; x[τ], where h_S is h_l if S = X_l and is omitted if S is ambient. The rule gives cone_h : π_σ ; h_j ⇒ π_τ;
- for each pair (t, t⁻) above, where t : u → v and t⁻ : v → u, laws t ∗ t⁻ → id_u and t⁻ ∗ t → id_v one dimension up (∗ along the common face);
- inverses. Some cells carry a syntactic mark *invertible*: the cells of the pairs above, the laws, and cells built from marked ones by coherences, Λ and the operations of this item. Each marked t : u → v has a left and a right inverse v → u and two marked cells contracting the composites to identities.

In the open presentation, Δ, W and the body live in the ambient scope, and substitution enters them. A former's *index* is its bound data: (Δ, j) for ∀, π and the cone rule; (Δ, j, W, body) for Λ, β and their laws; (Δ, j, W, f or γ) for η and its laws. Its own arguments are σ for π and β, (σ, τ, h) for the cone rule, and none for ∀, Λ and η. Each former's output type is given by a template over its index and arguments. The template contains copies of the body and its faces, instantiated at the arguments, and *generated* occurrences built from them (β at the faces, Λ of the body, the projection, ∀Δ).

**Closed binders.** The binder is made to look like coh:

- **Parameters.** Each occurrence carries a parameter context P, is written over P, and is applied to arguments ρ : Γ → P followed by its own arguments.
- **Closed index.** Its stored index is a closed context: P, then *own entries* E₁, …, E_n. The first own entries are Δ. The rest hold the remaining data as *tags*. A term t : A is stored as an entry of type t →_A t, whose variable is never used. So X_j, W, the body and f are tags, and a body stored with type a → b stores a and b too.
- **Nested occurrences** are closed in turn: the index of a nested occurrence is again closed. If its open form mentions E_k, then E_k is one of its parameter arguments.
- **Typing of the index.** The stored index is type-checked as a closed context: each entry is checked in the scope of P and the earlier entries.
- **Side condition.** The former's side condition is the open one, applied to the erasure of the index: Δ is a telescope as above, W and f do not mention Δ, and each tag's type has the required form (⋆ for W, W → X_j or a cell type over it for a body, W → ∀Δ.X_j or a 2-cell type over it for f and γ), up to syntactic equality of open terms.
- **Heads.** Substitution acts on arguments only. The argument telescope and the output type are functions of the closed index, with the arguments as bound slots.

Erasure ‖−‖ substitutes ρ into the index; it commutes with substitution. A closure of an open term t is a closed term t′ with ‖t′‖ = t.

**Two output rules.** Both compute the closed argument telescope and output type from the open template applied to ‖index‖. They differ in how the template's binder occurrences are written closed.

The *scope* of the argument telescope and of the output is P followed by the former's own arguments. The scope of a nested telescope is the enclosing scope's chosen prefix followed by the telescope's own earlier entries. *Traversal order* is: entries left to right; in t →_A u first A, then t, then u; a node before its arguments, arguments left to right.

- **(Reclose).** Every occurrence is closed again over the shortest prefix of its scope that contains the free variables of its open index. This rule is known to fail (K1).
- **Declarations (available in both rules).** Between P and the own entries, an index may hold a list of declarations, each either a placeholder or a closed binder occurrence t over P. Each binder occurrence met at depth 0 of the output, in traversal order, consumes the next declaration. If that is an occurrence t, the node is written with its own former and own arguments but with t's stored index and t's parameter arguments. The result must erase to the node, otherwise the index is rejected. A placeholder, or an exhausted list, means the default rule.
- **(Stored).** This rule is precise as follows.
  - *Depth 0.* A subterm is at depth 0 of a term or telescope if it is not inside the telescope of a nested binder occurrence or the data (Δ, A) of a coherence. Arguments of occurrences and of coherences are at depth 0.
  - *The dictionary.* D is the list of binder occurrences and coherence terms at depth 0 of the types of the own entries E₁, …, E_n, in traversal order. Each s ∈ D is recorded with its *open form*: ‖s‖ with P's entries as free variables and E_k as the k-th bound variable of the index.
  - *Reuse.* The open template is turned into closed syntax node by node, at three places: the argument telescope, the output type, and the telescopes of generated occurrences. At a node at depth 0 of one of these, if its open form equals the open form of some s ∈ D, take the first such s. Write s with each reference to E_k replaced by the k-th own variable of the current scope: the k-th argument slot in the argument telescope and the output, or the k-th entry in a generated telescope. References to P are kept. If the current scope's prefix of P does not contain them all, s is not reused and the node falls back.
  - *Fallback.* Otherwise close the node as in (Reclose). A generated occurrence is closed over the longer of two prefixes: the shortest prefix containing the free variables of its index, and the shortest prefix of P containing the parameter references of every s ∈ D whose open form occurs at depth 0 of its telescope.
  - *Priority.* A declared occurrence takes priority over reuse. Reuse at a node is allowed only if the node's arguments would consume no declared occurrence (placeholders may be consumed). Declarations apply at depth 0 of the output only, never to the argument telescope or inside generated telescopes.

  For example, β on a body d : a ⇒ b stores d and its type entry a ⇒ b. Its output then contains d[σ] and copies of a[σ] and b[σ]. If no earlier entry of D has the open form of d, a or b, these are literally the stored d, a and b instantiated. The generated β_a, β_b and Λd have indices built from the stored a, b and d.

## 2. What is known

**(K1) (Reclose) fails at β on a 2-cell body.** Work over (A : ⋆). Put Δ = (X, x : A → X), D_X = (Y, y : X → Y), U_Y = (Z, z : Y → Z) and c = x ; (Λ_{U_Y}(y ; z) ; π^{U_Y}_{(Y,1_Y)}). Over Δ at (X, 1_X), put d = β^{D_X}_c : a ⇒ b with b = c[X, 1_X], and form T = β^Δ on the body d at (A, 1_A).

- T is typed openly.
- Under (Reclose), the closed checker rejects even Λ_Δ(d), because the stored body's closed type does not end at the closure of b.
- If the stored body's declared type is taken to be its actual closed type, T is accepted. Its returned type is ill-formed, though: its two 2-faces end at two different closures of b[σ], each forced by a head's own output rule.
- No declaration over P can name the projection involved, because its index mentions a formal argument slot.

This is verified on a certified checker. The general form (all prefixes, all insertions) is a scope argument.

**(K2) (Stored) repairs K1.** With the stored body at its actual closed type, under (Stored):

- Λ_Δ(d), T and id_T are accepted, so T's type is well-formed;
- η and η⁻ on the 2-cell Λ_Δ(d) are accepted, together with their identities, whereas (Reclose) rejects them;
- on ten further closed terms (laws whose occurrences are declared differently, comparisons J₁ and J₂ of K4 with declarations, and ill-typed variants), (Stored) gives the same verdicts and types as (Reclose).

All of this is checked on one certified checker.

**(K3) Both the arguments and the output must use the stored data (checked on a certified checker).** Work over Γ = (A, X, x : A → X, Z), with A, X, Z : ⋆. Let U = ∀(Y, y : A → Y).Y, let U₀ be its minimal closure (over A) and U₄ its closure over all of Γ. Let g = Λ_U(y) : A → U, and let g₄ be its closure whose output declares U₄. Take T′ = ∀(V, v : U → V).V and the β of T′ on the body g ; v : A → V. Store its index with U₄ for U and g₄ for g; the erasure is that of the plain closure.

- **Output-only reuse fails.** If only the output reuses stored terms, the β at the model (U₀, 1_{U₀}) is accepted at an ill-formed type. The output pastes the stored body through U₄ against an argument typed at U₀.
- **Fix 1: lift the argument telescope with the same dictionary.** The β at (U₀, 1_{U₀}) is then rejected. At (U₄, 1_{U₄}) it is accepted, but its type is still ill-formed. The generated projection is closed over the minimal prefix (A), where U₄ cannot be reused.
- **Fix 2: close generated occurrences over the prefix that their reused subterms need** (the fallback rule above). Then the β at (U₄, 1_{U₄}) is accepted with a well-formed type, while (Reclose) rejects it. The plain closure is well-formed under both rules.

**(K4) Comparisons (argued; J₁ and J₂ checked on instances under both rules).** For parallel k-cells R, N with literally equal boundaries and equal erasure, an invertible comparison J_k(R, N) : R → N, a marked (k+1)-cell, is derivable in every dimension k ≥ 1. The construction uses β on k-dimensional bodies, declarations, and η on maps, and cancels common whiskers. For k = 0, two closures B₁, B₂ of one ∀ have comparison maps B₁ → B₂ and B₂ → B₁ with marked contractions of both composites to identities, and each erases to an abstraction of the generic projection, Λ(1 ; π_gen), not to an identity. Different admissible repairs of one meeting need not be related by higher cells: an integer grading separates a repair through η from one through β alone.

**(K5) With first-match lookup, (Stored) fails when the index holds two closures of one open term (checked on a certified checker).** Keep Γ, U₀ and U₄ from K3. Take

- Δ = (V, v : U₄ → V, w : U₀ → V), weight U₀, and body c = 1_{U₀} ; w : U₀ → V.

The index is well typed and satisfies the side condition. Take the β on c at the model (U₄, 1_{U₄}, 1_{U₄}).

- The first stored closure of U is U₄. So the argument telescope is written with w : U₄ → V, and the model is accepted.
- The body is reused whole. Instantiated, it composes 1_{U₀} with a map out of U₄.
- So the β is accepted at an ill-formed type.

If v is stored with source U₀ as well, the β at (U₀, 1, 1) has a well-formed type and the β at (U₄, 1, 1) is rejected. So (Stored) does not have presupposition as it stands. Two repairs suggest themselves:

- **(U), a side condition.** Whenever the lookup reaches a node whose open form is that of some s ∈ D, all elements of D with that open form are equal. This is decidable and local to the index. It allows two closures of one open term as long as both occur only inside larger reused terms, as in K2's example. A sketch, not a proof, derives presupposition from (U) and presupposition of the open system. Its unproved step is that lifting a generated occurrence with the outer dictionary agrees with lifting its output with the dictionary of its own index.
- **(Position), a different rule.** Replace lookup by provenance: each copy of index data in the template is the stored entry it was copied from. The argument telescope of β is then the stored Δ itself. Generated occurrences take the stored entries as their indices. An occurrence of ∀Δ.X_j is generated from the stored Δ, so η needs a condition that the stored type of f ends at that closure.

## 3. Questions

**Q1 (main: presupposition, all dimensions).** Find a rule for argument telescopes and outputs, computed from the closed index alone, with a decidable side condition on that index, such that typing implies well-formedness: if Γ ⊢ t : A in the closed system, then Γ ⊢ A. Prove it for the whole signature of §1, assuming presupposition for the open system. Decide in particular whether (Stored) with (U), or (Position), has this property. If one of them does not, give a counterexample and the weakest decidable condition, local to the index as coh's side condition is, that repairs it. The rule must accept the terms of K2.

A side condition that type-checks the computed argument telescope and output does give presupposition, by fiat. By itself it is not an answer. If you use it, characterise the well-typed indices that satisfy it by a condition on the stored terms, so that Q2 can be proved for it.

Treat in particular:

- (a) generated occurrences whose telescopes mix reused and re-closed parts;
- (b) copies of Δ's entry types instantiated at two models, as in the cone rule;
- (c) nested occurrences whose open telescopes mention the index's own entries, and so take those entries as parameter arguments.

**Q2 (main: translation, all dimensions).** For the rule found in Q1, prove the following, or show that it fails:

- every open derivation Γ ⊢ t : A translates to a closed derivation Γ′ ⊢ t′ : A′;
- each body is stored at the actual closed type of its translation, and that index satisfies the side condition;
- comparisons are inserted only where two typed closed terms with equal erasure meet: for example J_k of K4 at the instantiated outputs, and the maps of K4 for k = 0 where two closures of one ∀ meet;
- the erasures of t′, A′ and Γ′ are t, A and Γ with those comparisons inserted.

Where an earlier insertion has already changed the boundary of a later cell, say how the later comparison is formed, since K4 needs literally equal boundaries. Include the law formers (whose outputs mention the raw β and η heads), inverses, and the cone rule.

**Why it matters.** Closed binders make a binding former look like a CaTT coherence: closed data, a local side condition, and substitution on arguments only. Reclosing outputs breaks this already at β on a 2-cell body. Computing outputs from the stored closed data is the CaTT discipline: nothing is ever closed again. Whether that discipline gives a type theory with presupposition, and a conservative translation of the open one, decides whether binders can be heads at all.

**What would count as a solution.** A rule with proofs (or a precise reference) of Q1 and Q2, a proof that no rule of this kind exists, or the sharp fragment of Q3.

**Q3 (fallback).** If no rule as in Q1 exists, or Q2 fails for it, find the largest fragment, by dimension of β bodies and of η, for which both hold, and give the first obstruction.
