# Are strict associativity and units conservative over CaTT-style theories with directed interchange at every level? (round 4)

*A self-contained problem. Standard higher category theory is the only background assumed. This is the fourth round. The earlier prompts and their responses are reproduced in three repository files:*
- *`notes/conjectures/answered/semistrict-surface-conservativity-2026-11-24.md` (round 1, "R1.n");*
- *`notes/conjectures/answered/semistrict-surface-conservativity-r2-2026-11-25.md` (round 2, "R2.n");*
- *`notes/conjectures/answered/semistrict-surface-conservativity-r3-2026-11-27.md` (round 3, "R3.n").*

*§2 summarises what is settled. Those results are taken as known and are not re-asked.*

**What we are asking for.** One conservativity statement remains open: making associativity and units definitional (the binary surface ≈_{A,U}) over a CaTT-style theory whose kernel has directed interchange at every level. We want it **in every finite context and every degree**, for every admissible kernel, by a uniform argument, or a counterexample. The analogous statements over ordinary CaTT, including the surfaces with strict interchange and Catt_sua, are now proved in all contexts and degrees by rank induction and a model comparison (§2, item 3). The difficulty here is specific to directed kernels. Round 3 isolated it as two return steps in a free presentation (§2, item 4). We do not want further degree-by-degree bounds, results on single classes of presentations, or per-context recognition results.

## 1. Setting

### 1.1 CaTT and its strict images

**CaTT** is Finster–Mimram's type theory for weak ω-categories (arXiv 1706.02866).
- Contexts are finite computads, written as lists of typed variables.
- Types are ⋆ or `t →_A u`.
- Terms are variables or `coh_{Δ, A}[σ]`. Here Δ is a pasting context (`Δ ⊢ps`), A = `t →_B u` is a type over Δ, and σ : Γ → Δ is a substitution.
- The rule for `coh` has a side condition on (Δ, A) alone.
- There is no definitional equality: types are compared syntactically.

**Kernels.** A *kernel* 𝕋 assigns to each finite computad Γ a strict higher-categorical structure F_𝕋(Γ), free on Γ. It is functorial for substitutions of cells for generators, and it comes with a projection π : F_𝕋(Γ) → ν(λΓ) to the free strict ω-category on Γ, read as a polygraph (Steiner, *Omega-categories and chain complexes*, HHA 2004). In every kernel below, composition is strictly associative and strictly unital. Every well-typed term t over Γ has a strict image ⟦t⟧ ∈ F_𝕋(Γ):
- a variable goes to its generator;
- `coh_{Δ, A}[σ]` goes to σ_*(c), where c is the cell of F_𝕋(Δ) supplied by the side condition (below).

The theory **CaTT_𝕋** has the syntax and rules of CaTT. Its `coh` side condition is:

```
SC_𝕋(Δ, t →_A u)  :⟺  F_𝕋(Δ) has a cell c : ⟦t⟧ → ⟦u⟧ (an identity allowed)
                       whose projection has full support.
```

Support is measured in the Steiner bases of the relevant Gray-enriched or strict quotient (below). The coherence is in the *coherence case* if ⟦t⟧ = ⟦u⟧, and in the *operation case* otherwise. Three kernels are in play:

| Kernel | F(Γ) | Interchange |
|---|---|---|
| ν (ordinary **CaTT**) | the free strict ω-category on the polygraph Γ (ν(λΓ) when Γ is strong Steiner) | strict at every level |
| 𝔉 (the **Gray variant CaTT_G**) | the free category enriched in strict ω-categories with the lax Gray tensor | strict inside each hom; directed across objects |
| E (**CaTT_E**), for admissible E (§1.3) | F_E(Γ) | directed at every level |

For ν and 𝔉, c is unique when it exists. The operation case is then exactly "⟦t⟧ = ∂⁻τ_Δ and ⟦u⟧ = ∂⁺τ_Δ" for the total cell τ_Δ, and the coherence case is exactly "⟦t⟧ = ⟦u⟧ with full support".

**Two forms of the coherence case.** The rule above is the *full-support form*. Round 1 used it throughout. A second, *variable form* (written CaTT_𝕋^V) replaces the coherence case by:

```
⟦t⟧ = ⟦u⟧, and every variable of Δ occurs in t : A and in u : A.
```

The operation case is unchanged. For ν the two forms agree. For 𝔉 and F_E the variable form accepts strictly more coherences; §1.2 gives an example. The variable form is the one we intend to use. Answers for the full-support form are also wanted. Please say which form an answer concerns.

### 1.2 The Gray kernel

Every pasting context decomposes uniquely as Δ = ΣΘ₁ ∨ … ∨ ΣΘₙ, with objects a₀, …, aₙ. The homs of 𝔉(Δ) are

```
𝔉(Δ)(aᵢ, aⱼ) = ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ),
```

with ⊗ the Steiner–Ara–Maltsiniotis tensor and factors in execution order. For a general finite computad Γ, 𝔉(Γ) is the free such enriched category on Γ. The total cell τ_Δ is the tensor of the composites of the Θᵢ. Support is measured in the Steiner bases.

Example: over Δ = ΣD¹ ∨ ΣD¹, with α : f ⇒ f′ and β : g ⇒ g′, the coherence of type (f ◁ β) ; (α ▷ g′) → (α ▷ g) ; (f′ ◁ β) is accepted. Its reverse is not, and no term at all has the reverse type.

The coherence case needs full support in the Steiner bases, not only that every variable occurs. Over the same Δ, βα = (f ◁ β) ; (α ▷ g′) and βα₂ = (1_{f;g} ; (f ◁ β)) ; (α ▷ g′) are parallel, have equal images and together use every variable. Their images miss the basis element α ⊗ β, so no single coherence has type βα → βα₂ (either way). A composite of two coherences, a unitor whiskered by α ▷ g′, does have that type. So in CaTT_G with the full-support form, parallel terms with equal images over a pasting context cannot in general be joined by one coherence-case coherence over the variables they use. In the variable form CaTT_G^V, coh(βα → βα₂) is accepted.

### 1.3 Kernels with directed interchange at every level

These kernels direct interchange along k-cells for every k, including inside homs. They are strict theories on the following signature:
- strictly associative and unital composition ∗ₖ in every dimension;
- an elementary interchanger χ for every pair of levels k < l;
- one naturality cell per varying argument, with Leibniz-signed orientation;
- higher cells between routes.

Such a theory E is **admissible** if its free objects on finite pasting diagrams satisfy five requirements:

1. They have an explicit combinatorial description by generators with explicit boundaries.
2. Two cells of the same dimension that use the same generators, counted in the expanded basis, are equal.
3. Every elementary interchanger exists, and its reverse does not.
4. Making every interchanger along a k-cell with k ≥ 1 an identity gives 𝔉(Γ). Making every interchanger an identity gives ν(λΓ), the free strict ω-category (on pasting diagrams the two agree).
5. They are closed under substitution of cells for generators.

The projection of §1.1 is the composite of requirement 4. For E, π denotes the first map, to 𝔉(Γ), and support is measured there. The expanded basis of F_E(Γ) is infinite already on Σ[2] ∨ Σ[2].

**Known facts about these theories** (proved elsewhere; full constructions in the repository files `notes/conjectures/answered/lax-interchange-every-dimension-r8-2026-11-20.md`, `-r9-2026-11-20.md` and `-r10-2026-11-20.md`):
- **The least theory V.** On finite pasting diagrams there is a least admissible theory V: F_V(Γ) maps generator-preservingly into F_E(Γ) for every admissible E.
- **Settings.** Two further laws change free objects on pasting diagrams: the *inner law* (crossing a composite A₁ ∗ A₂ past B equals the paste of the two crossings) and its mirror *R*. All four of V, V + R, V + inner law and V + both are admissible and pairwise distinct.
- **Decidability.** Equality and reachability in F_{V+S′}(Γ) are decidable for each of the four settings S′, in every dimension.
- **Loops.** Some free objects have non-identity endo-paths, for example a degree-4 loop H on the 2 × 2 grid with pairwise distinct powers. So c in SC_E need not be unique. The image of an operation-case coherence is a chosen lift: the first shortest witnessing path in a fixed enumeration.
- **Comparison with CaTT_G.** Every CaTT_E derivation projects to a CaTT_G derivation.
- **Interchange inside a hom.** Inside a hom, for 2-cells a, b of one object composable along a 1-cell, there are directed interchangers b ∗ a ⇛ a ∗ b and a ∗ b ⇛ b ∗ a. They are not inverse to each other. The Eckmann–Hilton cells are therefore non-invertible.

The question in (a) concerns only inhabitation. It does not depend on the choice of lift, since ≈_S below is syntactic.

### 1.4 Semistrict equalities

Write A, U and I for the associativity, unit and interchange laws:
- A: (x ∗ₖ y) ∗ₖ z = x ∗ₖ (y ∗ₖ z);
- U: 1 ∗ₖ x = x = x ∗ₖ 1, and 1_{a ∗ⱼ b} = 1_a ∗ⱼ 1_b;
- I, in whiskering form: for j-composable cells a, b of dimension > j, (a ∗ⱼ s b) ∘ (t a ∗ⱼ b) = (s a ∗ⱼ b) ∘ (a ∗ⱼ t b), together with the analogous laws for cells of unequal dimension. Here s and t are the source and target one dimension below the cells, and ∘ is composition along them. With U this is equivalent to Godement's law.

For a kernel 𝕋:
- **Words** over a pasting context Δ are terms built from variables, identities, and the binary composites that exist in CaTT_𝕋. In CaTT these are all ∗ₖ. In CaTT_G and CaTT_E they are vertical composites and whiskerings, since a horizontal composite of positive-dimensional cells across a directed interchange does not exist.
- For S ⊆ {A, U, I}, **≈_S** is the smallest congruence on terms, stable under substitution, that contains:
  - (i) w ≈ w′ for all raw-parallel words w, w′ over a pasting context that are equal in the free algebra satisfying exactly the laws in S;
  - (ii) coh_{Δ, w → w′}[σ] ≈ 1_{w[σ]} for every such pair whose coherence exists in CaTT_𝕋.
- **Published closed forms.**
  - ≡_su is Catt_su (Finster–Reutter–Rice–Vicary, arXiv 2007.08307: disc removal, endo-coherence removal, pruning).
  - ≡_sua is Catt_sua (Finster–Rice–Vicary, arXiv 2302.05303: the same with insertion).
  - They contain ≈_{U} and ≈_{A,U} respectively.

**Conservativity.** T_≈ is T plus the conversion rule: from Γ ⊢ t : A and A ≈ B, conclude Γ ⊢ t : B. T_≈ is **conservative over T in Γ** if every T-type over Γ that is inhabited in T_≈ is inhabited in T. This is the inhabitation form. We do **not** ask for T-terms ≈-equal to the given ones (see §2, item 1).

**A remark on strict images.** For a finite computad Γ that is not a pasting context, "the free strict ω-category on Γ" means the free strict ω-category on Γ read as a polygraph. It need not equal ν(λΓ) computed from Steiner's chain complex: on one object with loops f, g, the words fg and gf have the same Steiner 1-chain. On pasting arities, where the coherence side condition is tested, the two agree.

## 2. What is known (proved or checked; not re-asked)

**1. Forms and general facts.** Relative coherence (EL) fails for every binary surface already on a point (R1.43). Every S ∋ I fails over every CaTT_E, already at ΣD¹ ∨ ΣD¹ in dimension 3. If a surface has a counterexample in degree n, then every finite context has a finite extension (a disjoint union with the counterexample) that fails in degree n. So no nonempty extension-closed class of conservative contexts exists unless the surface is conservative everywhere (R3.1).

**2. A, U over CaTT_E: what was known before round 3.**
- Through degree 4, in every finite context, for every admissible E, both coherence forms and every S ⊆ {A, U} (R2.99).
- In the variable form, every interchange-free binary surface is conservative on every finite globular pasting context in every dimension (R2.3).
- The full-support and variable forms first give different inhabitation answers in degree 5 on a pasting tree (R2.83, R2.85, R2.113).
- Raw terms on a pasting tree do not reach every strict cell of F_E in degree 4 (R2.13).
- Over the Gray kernel 𝔉, ≈_{A,U} is conservative in every finite context and degree (R1.222).

**3. The ordinary-CaTT analogues are proved (round 3).** ≈_{A,U,I} is conservative over ordinary CaTT in every finite context and degree (R3.2–R3.5), and so is Catt_sua (R3.6–R3.11). Both proofs use rank induction. For each rank r they build, from any algebra Y of the rank-(r−1) theory, an algebra of the rank-r theory whose raw reduct is connected to that of Y by a span of raw globular trivial fibrations. Over fixed lower data this goes through the temporal factorization lattices (R3.2), a homotopy algebra on fixed-endpoint arrow spaces with Bergner rigidification (R3.4), and a cylinder lift for higher heads (R3.5). An old inhabitant is then returned declaration by declaration along the spans. The step that uses the ordinary kernel is positional strictification on globular generating sets (R2.261), together with the raw model structure (R1.3).

**4. Round 3 on (a) (partial).**
- *Rank reduction* (R3.19). In the variable form, an old degree-n type in any finite context has an ≈_{A,U}-inhabitant iff it has one in the theory W that keeps all heads and substitutions but only the generating equations of output degree < n − 1. In the full-support form the same reduction is equivalent to a test on trees: for every raw-parallel degree-(n−1) word pair of clause (i), there are W-cells in both directions on their own arity.
- *A free simplicial presentation* (R3.12–R3.15). For any raw algebra Y there is a bar-type presentation X(P) on finite globular arities. Return from a point of the homotopy fibre of X(D_n) → X(∂D_n) to an actual filler at any written sphere holds in the variable form (R3.14). The same holds in the full form for the support-restricted subspaces; the unrestricted version fails there. Each component of X(P) has a terminal object, the greatest simultaneous raw reading (R3.15). In the variable form, Q1(a) is equivalent to reflection of nonemptiness of named fibres across the set-valued tuple reflection of the component presheaf C_L (R3.15).
- *Two obstructions to a naive comparison.* The Segal maps of the presentation are neither surjective (R3.13) nor injective (R3.15) on components. Two already-composable pairs can have identical components on each input and different components on their temporal composites. Old parallel terms with distinct components can become equal in the reflection; at the example given, both directions are returned by hand (R3.15).
- *Reflection by covers* (R3.16–R3.17). Restrict to the site of pasting trees and boundaries with split binary covers. Freely attaching a missing composable tuple reflects existence of extensions at every prior boundary, and on trees it preserves directed reachability between old globe labels. A uniqueness quotient preserves old reachability iff each identified pair is already mutually reachable. Two return questions remain. First, a path in the initial graph may match adjacent cells by equality of individual globe components, including at compound poles. Second, an initially unreachable old pair may first become reachable at a uniqueness quotient whose identification lacks prior reachability.
- *Two cases of the first question* (R3.18). Separately read poles of a seam can be corrected in arbitrary dimension. An initial path whose normalized edges have ordinary values that are iterated identities on cells of dimension ≤ n − 2 returns an old filler with no bound on the path length or the computad.

**5. Semantic background.** Gordon–Power–Street: every tricategory is triequivalent to a Gray-category. Simpson's conjecture: strict associativity and interchange with weak units model all homotopy types.

## 3. Questions

**Q1 (main).** For every admissible E, is ≈_{A,U} conservative over CaTT_E^V (the variable form) in every finite context and every degree? Prove it uniformly, or give a counterexample: a finite context Γ and an old type over Γ, inhabited after conversion but not before, with its non-inhabitation certified by an invariant (a model of the kernel) that can be checked by hand or by a short program. The same question for the full-support form is also wanted. There it is equivalent, by R3.19, to conservativity together with the per-word test on trees.

Each of the following would be a complete answer to Q1 in the variable form:
- a span comparison at each rank, as in R3.5, for directed kernels: from any algebra of the rank-(r−1) theory, an algebra of the rank-r theory whose raw reduct is connected to the original by raw globular trivial fibrations. A replacement is needed for positional strictification on globular generating sets, which fails for directed kernels (R2.13);
- a proof of both return questions of §2 item 4 (matching by individual globe components, and identifications at uniqueness quotients), for every finite context;
- a counterexample, which by §2 item 4 must contain an identification at some finite quotient round that lacks prior reachability in the direction used.

**Q2.** If Q1 fails for some admissible E, which admissibility requirements does the failure use? Is there a dividing line among kernels between the least admissible theory V and the Gray quotient 𝔉?

## 4. What counts as a solution

A proof valid for every admissible E in every finite context and degree (in the variable form, and separately in the full-support form), or a counterexample with a checkable invariant. A proof may cover a class of kernels instead of all admissible E; in that case, say which requirements it uses.

## 5. Literature (searched 2026-11-22, 2026-11-24, 2026-11-25 and 2026-11-29)

- Finster–Reutter–Rice–Vicary (arXiv 2007.08307) prove Catt_su conservative for terms over pasting diagrams. Finster–Rice–Vicary (arXiv 2302.05303) define Catt_sua. Rice's thesis (arXiv 2502.17068, Ch. 4) gives partial rehydration over pasting contexts. None of these treats arbitrary contexts or directed interchange.
- Chanavat–Hadzihasanovic (arXiv 2507.00146) use top associativity in globular operations.
- No published treatment of CaTT-style theories with directed interchange at every level was found.
