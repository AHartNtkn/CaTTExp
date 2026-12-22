# Closed binders whose outputs are computed from stored closed data: presupposition and translation

*A self-contained problem.*

## 1. Setting

**CaTT.** This is Finster–Mimram's type theory for weak ω-categories (E. Finster, S. Mimram, *A type-theoretical definition of weak ω-categories*, LICS 2017).

- Types are ⋆ and arrows t →_A u.
- A term is a variable or coh_{Δ,A}[σ]. Here Δ is a pasting context and A is a type over Δ that satisfies a decidable side condition on (Δ, A) alone.
- The data (Δ, A) are closed, substitution acts on σ alone, and conversion is syntactic.

**Notation.** f ; g is composition in diagrammatic order, ∗ is vertical composition of cells, α ▹ h whiskers a cell by a map, ⇒ and ⇛ are 2- and 3-cells. A *weight* is an object W, the source of the maps a binder abstracts.

**A representable ∀ (open presentation).** A *telescope* Δ lists sorts X₁, …, X_m : ⋆ followed by arrows. The source of each arrow is an earlier sort or an ambient object, and its target is a sort. For a weight W, a body over Γ ⧺ Δ, and a model σ of Δ in Γ, the formers are:

- ∀Δ.X_j : ⋆;
- Λ on bodies of every dimension k ≥ 1 (Λc : W → ∀Δ.X_j for c : W → X_j, and Λα : Λa ⇒ Λb for a body α : a ⇒ b);
- π_σ : ∀Δ.X_j → X_j[σ];
- β_σ and β⁻_σ on bodies of every dimension. On maps this is Λ(c) ; π_σ ⇒ c[σ]. On a (k+1)-cell body α it is the cylinder of α[σ] along the β's of α's faces; for α : a ⇒ b this is (Λα ▹ π_σ) ∗ β_b ⇛ β_a ∗ α[σ];
- η and η⁻ on maps f : W → ∀Δ.X_j (η_f : Λ(f ; π_gen) ⇒ f), and on 2-cells between such maps (the 3-cell cylinder Λ(γ ▹ π_gen) ∗ η_{f₁} ⇛ η_{f₀} ∗ γ);
- laws t ∗ t⁻ ⇛ id and t⁻ ∗ t ⇛ id for each pair, inverses of invertible cells, and a cone rule h ∘ π_σ ⇒ π_τ along model morphisms.

In the open presentation, Δ, W and the body live in the ambient scope, and substitution enters them. Each former's output type is given by a template over its index and arguments. The template contains copies of the body and its faces, instantiated at the arguments, and *generated* occurrences built from them (β at the faces, Λ of the body, the projection, ∀Δ).

**Closed binders.** The binder is made to look like coh:

- **Parameters.** Each occurrence carries a parameter context P, is written over P, and is applied to arguments ρ : Γ → P followed by its own arguments.
- **Closed index.** Its index (P, Δ, W, body) is closed data, mentioning only P and its own entries. Nested occurrences are closed in turn.
- **Typing of the index.** The index is type-checked as closed syntax: each entry is checked in the scope of P and the earlier entries.
- **Side condition.** The former's side condition is the open one, applied to the erasure of the index.
- **Heads.** Substitution acts on arguments only. The argument telescope and the output type are functions of the closed index, with the arguments as bound slots.

Erasure ‖−‖ substitutes ρ into the index; it commutes with substitution. A closure of an open term t is a closed term t′ with ‖t′‖ = t.

**Two output rules.** Both compute the closed argument telescope and output type from the open template applied to ‖index‖. They differ in how the template's binder occurrences are written closed.

- **(Reclose).** Every occurrence is closed again over the shortest prefix of its scope that contains the free variables of its index. A former may also declare, in a fixed traversal order, closed heads over P for some occurrences. This rule is known to fail (K1).
- **(Stored).** This rule is precise as follows.
  - *Depth 0.* A subterm is at depth 0 of a term or telescope if it is not inside the telescope of a nested binder occurrence. Arguments of occurrences and of coherences are at depth 0.
  - *The dictionary.* Write the stored index as P, then the declared-target entries (if any), then the own entries E₁, …, E_n. D is the list of binder occurrences and coherence terms at depth 0 of the types of E₁, …, E_n. It is in traversal order: entries left to right, and within a term a node before its arguments, arguments left to right. Each s ∈ D is recorded with its *open form*: ‖s‖ with P's entries as free variables and E_k as the k-th bound variable of the index.
  - *Reuse.* The open template is turned into closed syntax node by node, at three places: the argument telescope, the output type, and the telescopes of generated occurrences. At a node at depth 0 of one of these, if its open form equals the open form of some s ∈ D, take the first such s. Write s with each reference to E_k replaced by the k-th own variable of the current scope: the k-th argument slot in the argument telescope and the output, or the k-th entry in a generated telescope. References to P are kept, which requires the current scope's parameter prefix to contain them.
  - *Fallback.* Otherwise close the node as in (Reclose). A generated occurrence is closed over the longer of two prefixes: the shortest prefix containing the free variables of its index, and 1 + the largest parameter reference of the stored terms reused inside its telescope.
  - *Declarations.* A declared head takes priority over reuse. Reuse at a node is allowed only if the node's arguments would consume no declaration. Declarations apply to the output only, never to the argument telescope.

  For example, β on a body d : a ⇒ b stores d and its type entry a ⇒ b. Its output then contains d[σ] and copies of a[σ] and b[σ] that are literally the stored d, a and b instantiated. The generated β_a, β_b and Λd have indices built from the stored a, b and d.

## 2. What is known

**(K1) (Reclose) fails at β on a 2-cell body.** Work over (A). Put Δ = (X, x : A → X), D_X = (Y, y : X → Y), U_Y = (Z, z : Y → Z) and c = x ; (Λ_{U_Y}(y ; z) ; π^{U_Y}_{(Y,1_Y)}). Over Δ at (X, 1_X), put d = β^{D_X}_c : a ⇒ b with b = c[X, 1_X], and form T = β^Δ on the body d at (A, 1_A).

- T is typed openly.
- Under (Reclose), the closed checker rejects even Λ_Δ(d), because the stored body's closed type does not end at the closure of b.
- If the stored body's declared type is taken to be its actual closed type, T is accepted. Its returned type is ill-formed, though: its two 2-faces end at two different closures of b[σ], each forced by a head's own output rule.
- No declaration over P can name the projection involved, because its index mentions a formal argument slot.

This is verified on a certified checker. The general form (all prefixes, all insertions) is a scope argument.

**(K2) (Stored) repairs K1.** With the stored body at its actual closed type, under (Stored):

- Λ_Δ(d), T and id_T are accepted, so T's type is well-formed;
- η and η⁻ on the 2-cell Λ_Δ(d) are accepted, together with their identities, whereas (Reclose) rejects them;
- on ten earlier closed terms (laws with mixed declarations, parallel comparisons with declared heads, and their negatives), (Stored) gives the same verdicts and types as (Reclose).

All of this is checked on one certified checker.

**(K3) Both the arguments and the output must use the stored data (checked on a certified checker).** Work over Γ = (A, X, x : A → X, Z). Let U = ∀(Y, y : A → Y).Y, let U₀ be its minimal closure (over A) and U₄ its closure over all of Γ. Let g = Λ_U(y) : A → U, and let g₄ be its closure whose output declares U₄. Take T′ = ∀(V, v : U → V).V and the β of T′ on the body g ; v : A → V. Store its index with U₄ for U and g₄ for g; the erasure is that of the plain closure.

- **Output-only reuse fails.** If only the output reuses stored terms, the β at the model (U₀, 1_{U₀}) is accepted at an ill-formed type. The output pastes the stored body through U₄ against an argument typed at U₀.
- **Fix 1: lift the argument telescope with the same dictionary.** The β at (U₀, 1_{U₀}) is then rejected. At (U₄, 1_{U₄}) it is accepted, but its type is still ill-formed. The generated projection is closed over the minimal prefix (A), where U₄ cannot be reused.
- **Fix 2: close generated occurrences over the prefix that their reused subterms need** (the fallback rule above). Then the β at (U₄, 1_{U₄}) is accepted with a well-formed type, while (Reclose) rejects it. The plain closure is well-formed under both rules.

**(K4) Comparisons (argued; checked for k = 1, 2 on instances).** For parallel k-cells R, N with literally equal boundaries and equal erasure, an invertible comparison J_k(R, N) : R ⇒ N is derivable in every dimension k ≥ 1. The construction uses β_k and η on maps (cancellation of common whiskers), and it is invertible in the sense of the (DES) rule. Different admissible repairs of one meeting need not be related by higher cells: an integer grading separates a repair through η from one through β alone.

**(K5) Ambiguity.** If D contains two closures of one open term, (Stored) takes the first in traversal order. In K2 this is harmless only because whole coherence terms are reused before their parts.

## 3. Questions

**Q1 (main: presupposition, all dimensions).** For the signature of §1 under (Stored), prove that typing implies well-formedness: if Γ ⊢ t : A in the closed system, then Γ ⊢ A. Assume presupposition for the open system, and that every stored index is type-checked as in §1. If this fails, give a counterexample, and the weakest decidable side condition on the closed index (local to the index, as coh's side condition is) under which it holds. Treat in particular:

- (a) generated occurrences whose telescopes mix reused and re-closed parts;
- (b) the ambiguity of K5: a canonical choice of stored term, or a proof that the choice does not matter;
- (c) nested telescopes of stored occurrences that mention the index's own entries.

**Q2 (main: translation under (Stored), all dimensions).** Prove the following, or show that it fails:

- every open derivation Γ ⊢ t : A translates to a closed derivation under (Stored);
- each body is stored at its actual closed type, and comparisons are inserted only where two typed closed terms with equal erasure meet, for example J_k of K4 at the instantiated outputs;
- the erasure of the translation is t with those comparisons inserted.

Include the law formers (whose outputs mention the raw β and η heads), inverses, and the cone rule.

**Why it matters.** Closed binders make a binding former look like a CaTT coherence: closed data, a local side condition, and substitution on arguments only. Reclosing outputs breaks this already at β on a 2-cell body. Computing outputs from the stored closed data is the CaTT discipline: nothing is ever closed again. Whether that discipline gives a type theory with presupposition, and a conservative translation of the open one, decides whether binders can be heads at all.

**What would count as a solution.** A proof (or a precise reference) of Q1 and Q2, a counterexample with the weakest local repair, or the sharp fragment of Q3.

**Q3 (fallback).** If Q1 or Q2 fails in general, find the largest fragment, by dimension of β bodies and η, for which both hold under (Stored), and give the first obstruction.
