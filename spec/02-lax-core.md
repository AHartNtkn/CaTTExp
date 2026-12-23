# Chapter 2. The lax core L

The lax core keeps all of chapter 1: the same syntax, the same judgments, the same `coh` rule. It changes **only the side condition** of `coh`.

**What the side condition is.** It is a finite combinatorial test on the coherence's own pasting context Δ and type A. It passes when t and u name the same cell and each uses every variable of Δ (a coherence), or when a cell of the right shape, using every generator of Δ, runs from t to u (an operation). Plain CaTT's test treats interchange as an equation. L's treats interchange **across objects** as a directed step.

**Where "strict" enters, and where it does not.** To decide the test, the checker needs a finite description of all the cells a pasting shape has. It uses the free strict object F_𝕋(Δ) on Δ: finitely many generators with explicit boundaries, in which equality and reachability can be computed. That is the only role of strict structure. It is a **decision device**. Nothing in the ambient 𝒦, its objects or the kernel's judgments is strict, and the kernel has no definitional equations (§0.3). The test is trusted because of the soundness theorems in §2.2, which interpret every accepted coherence in weak models (oriented (∞,ω)-categories), not because anything is strict. This is safe only on pasting contexts, which have no loops and no parallel generators, so their free strict and free weak objects agree. General diagrams are never read through a strict object (chapter 4).

**Two versions, on one example.** Take the pasting context Δ of two whiskerable 2-cells: objects x, y, z, 1-cells f, f′ : x → y and g, g′ : y → z, and 2-cells α : f ⇒ f′ and β : g ⇒ g′. In the ambient 𝒦, x, y, z are ω-categories, f, g are functors and α, β are transformations. There are two ways to compose α and β: "β first" (f◁β);(α▷g′) and "α first" (α▷g);(f′◁β). The versions differ in what the side condition says about a cell between them.

- **Plain CaTT, written P** (chapter 1). The side condition is Finster–Mimram's *variable check*: a coherence of type t → u is accepted if t and u each use every variable of Δ, or if t uses exactly the variables of Δ's source boundary and u those of its target boundary (chapter 1, §1.4). Interchange is an equation here, so the two composites are the same cell, and coherences between them are accepted in both directions and are invertible. In 𝒦 this means α and β commute up to an invertible cell: transformations are pseudo. The device is the free strict ω-category ν(λΔ).
- **L (two-tier), the kernel.** The side condition is the *crossing-aware check*. When a cell in the hom 𝒦(x, y) and a cell in 𝒦(y, z) are composed across the object y, swapping their order is a **directed** step, the interchanger χ_{α,β} : (f◁β);(α▷g′) → (α▷g);(f′◁β). So the coherence from "β first" to "α first" is accepted and the reverse is rejected: transformations are lax, and χ is their naturality cell. Inside one hom, where cells compose within a single object's hom, interchange stays an equation, as in P. Hence "two tiers": directed across objects, an equation within a hom. Its device is the free Gray-enriched category 𝔉(Δ), whose homs are Gray tensors (§2.5).

**Why two tiers.** This is exactly the shape of the reference model. 𝒦 = ∞-Cat_lax is enriched in ∞-categories for the lax Gray tensor (Gepner–Heine's oriented categories), and each hom Fun^lax(B, C) is an ordinary ω-category. So the composition of 𝒦 is Gray only at the outermost level, and inside an object C the cells form an ω-category, where CaTT reasoning is plain CaTT (`notes/pseudo-vs-gray.md` §3). A theory with directed interchange inside objects too ("uniform L") is a studied alternative, not the kernel. It is not forced by 𝒦: its extra models have objects that are not ω-categories, and it derives nothing true in 𝒦 that L does not. It is recorded in `notes/archive/uniform-l-alternative.md` and compared in `notes/archive/kernel-uniform-vs-two-tier.md`. Two-tier L is uniform L with every object marked `ord` (Proposition 1 there).

| Version | Side condition | Decided in | Role |
|---|---|---|---|
| **L** (two-tier) | crossing-aware across objects, an equation within a hom | 𝔉(Δ) | **the kernel** (§2.2, §2.5) |
| **plain CaTT (P)** | variable check, interchange an equation | ν(λΔ) | the reference instance of chapter 1; L plus invertibility data (chapter 3) |

𝔉(Δ) maps onto ν(λΔ), so (§2.6) every derivation of L is a derivation of P. L accepts fewer coherences and has more models. That is the precise sense in which L ⊂ P.

## 2.1 Notation

- Every pasting context decomposes uniquely as a wedge of suspensions Γ = ΣΘ₁ ∨ … ∨ ΣΘₙ, with objects a₀, …, aₙ. Θᵢ is the pasting context of the cells in the hom from aᵢ₋₁ to aᵢ.
- For 𝕋 = ν or 𝔉, **F_𝕋(Γ)** is the free object on Γ, the decision device. Every term t over Γ has a **combinatorial image** ⟦t⟧_𝕋, a cell of F_𝕋(Γ), defined by induction: a variable goes to its generator, and a coherence goes to the cell its side condition provides, transported along the map of free objects its substitution induces.
- **supp(c)**, for a cell c of ν(λΓ) or 𝔉(Γ), is the downward-closed set of Steiner basis elements used by c and by its iterated boundaries.
- Composition order is diagrammatic, and composition across objects is 𝒦(a, b) ⊗ 𝒦(b, c) → 𝒦(a, c) in execution order (`notes/conventions.md` §1, §4).

## 2.2 The side condition

**Rule.** The `coh` rule of chapter 1, §1.4, with the following test on (Γ, t →_A u). It has two clauses. The coherence clause has Finster–Mimram's shape: t and u use every variable of Γ, and they name the same cell. The operation clause asks for a cell from t's image to u's image that uses every basis element of Γ.

```
SC_𝕋(Γ, t →_A u)   :⟺   (coherence)  ⟦t⟧_𝕋 = ⟦u⟧_𝕋  and  Var(t : A) = Var(u : A) = Var(Γ)
                     or   (operation)  F_𝕋(Γ) has a cell  c : ⟦t⟧_𝕋 → ⟦u⟧_𝕋  with full support
                                       in the Steiner basis of F_𝕋(Γ)        (𝕋 = 𝔉 for L, ν for P)
```

**Over a planar tree** (chapter 8, §8.1) the same two clauses are read through the tree's input word: the operation clause asks for the total cell τ_T of the Gray tensor Θ₁ ⊗ … ⊗ Θ_m of the vertices' shapes, in the order of the word, and the coherence clause for equal values with every variable used. When every vertex has one input the tree is ΣΘ₁ ∨ … ∨ ΣΘₙ and this is the clause above, literally.

Var is Finster–Mimram's syntactic set of variables used by a term and its type (chapter 1, §1.4). On derivable terms over a pasting context it is the set of variables in the closed support of ⟦t⟧, and it is a pasting sub-context (`notes/lax-sc-completeness.md` Lemma 4.2). The coherence is in the **coherence case** if the coherence clause holds, and in the **operation case** otherwise. By Lemma 2.2.1 the operation case is c = τ_Γ, the total cell.

For 𝕋 = ν the image equality is automatic: two parallel terms that use every variable both have full support in ν(λΓ), so they are equal by support-determines-cells. So the ν row is exactly plain CaTT's variable check. For 𝔉 the image equality is a real condition, and it is what keeps interchange across objects directed: "β first" and "α first" use the same variables but have different images (example (a)).

**Interpretation.** The cell c is unique by support-determines-cells, and it is the interpretation of the coherence. Because substitution never changes a coherence's context and type, ⟦coh_{Γ,A}[σ]⟧ := σ_*(c_{Γ,A}) is stable under substitution. In path form the condition reads: *a full-support witness exists, and all full-support witnesses have the same value*, which is Finster–Mimram's reading of a coherence. On ν and 𝔉 the second half is automatic, since full-support witnesses with the same endpoints have the same value and the free objects have no loops (**Agda-checked** for any layer with those two properties, `Uniform/ForcedUniform.agda`: `sc⇒forced`, `forced⇔sc`).

**Why the test is sound.**
- *Strict Gray models.* Every derivable term over a pasting context is a cell of the free strict Gray-enriched category, and no term has the reverse interchanger's type. The soundness proof uses the coherence clause at exactly one step, that the two sides have equal images, which is the clause itself read through support-determines-cells. That step is **Agda-checked** for the rule above (`Gray/CohCaseVar.cohV-top`). The full soundness theorem is **Agda-checked** for the implemented checker's rule (`Strict/Soundness.sound-tm`, `Strict/ReverseInterchanger.no-reverse-interchanger`, no hypothesis). Its typing instance at the rule above is **Agda-checked** too (`Gray/CohCaseVarSound.soundV`, closure-form operation case; ledger S30). For plain CaTT, soundness in every strict ω-category is **Agda-checked** (`Strict/OmegaSound`, chapter 1, §1.4).
- *Oriented (∞,ω)-categories.* Every oriented (∞,ω)-category in Gepner–Heine's sense, in particular ∞Cat with lax transformations, interprets L. Operation-case coherences go to lifts of the total cell, and coherence-case ones to the invertible cells between parallel cells with equal image. The argument uses only the image equality, not which variables are used. **Proved on paper**: `notes/pseudo-vs-gray.md` Theorem 2, and `notes/lax-sc-completeness.md` §4 for the coherence clause above. Its hypotheses (D)–(F) are discharged from the literature (Campion, arXiv 2311.00205, Ex. 3.2, Cor. 3.5; Chanavat, arXiv 2603.22242, Thm 3.29; Gepner–Haugseng §2.5).
- *Open ends.* Interpreting a dependent type theory with strict substitution in (∞,ω)-categories needs a coherent choice of composites and coherence cells. This gap is shared with plain CaTT. One direction is done and reconstruction is open (`notes/semantics-gaps.md` §2, (S2′)).

**Lemma 2.2.1 (agreement with the support form).** For 𝕋 = ν (plain CaTT) and 𝕋 = 𝔉 (two-tier L), SC_𝕋 holds iff one of
```
(operation)  ⟦t⟧ = ∂⁻τ_Γ  and  ⟦u⟧ = ∂⁺τ_Γ,  where τ_Γ is the total cell of F_𝕋(Γ)
(coherence)  ⟦t⟧ = ⟦u⟧  and  Var(t : A) = Var(u : A) = Var(Γ)
```
By support-determines-cells the operation clause is the support condition `supp(t:A) = Supp(∂⁻τ), supp(u:A) = Supp(∂⁺τ)` of `notes/pseudo-vs-gray.md` §3.3, and the coherence clause is `↓supp(t:A) = ↓supp(u:A)` with every variable of Γ occurring in it (`Gray/CohCaseVar.cohCaseV`).

*Proof.* The total cell τ_Γ has full support (`Gray/FullSupp.agda`). If c has full support it contains the top generator, so dim c ≥ dim τ_Γ. If dim c = dim τ_Γ then c = τ_Γ by support-determines-cells (`Strict/Recon.b-supp`), which is the operation clause. If dim c > dim τ_Γ then c has no generator in its own dimension, so it is an identity on a full-support cell; then ⟦t⟧ = ⟦u⟧ and both use every variable, which is the coherence clause. Conversely τ_Γ is a cell of the required kind. ∎

**Fullness.** On pasting contexts the rule names every cell. Every cell of 𝔉(Δ) between the images of two derivable terms is the image of a derivable term of exactly that type, so no further side condition on pasting contexts adds a type that is sound in 𝔉 (`notes/lax-sc-completeness.md` Theorem 1, **proved on paper**; its inputs are Lemma 4.2 there, strengthening, and Steiner's generation by atoms).

**Status.** The rule is **stated here**. The coherence clause in Finster–Mimram's shape is chosen on the evidence of `notes/lax-sc-completeness.md` §4. It accepts every coherence the full-support form accepts (full support uses every variable), it is sound, and it is complete on pasting contexts. The full-support form, by contrast, rejects a single coherence between two layerings of the same cell (§2.5 example) and reaches that type only through composites. Lemma 2.2.1 is **stated here** with the proof above, whose two inputs are Agda-checked. On a single hom (n = 1), the 𝔉 instance equals Finster–Mimram's Var condition: **Agda-checked** (`Gray/SingleHom.agda` for the rule level, `Gray/SuppVars.agda` and `Strict/SuppFV.agda` for the term level; ledger E1).

**Source.** `notes/pseudo-vs-gray.md` §3.2–3.3, §3.6 (Theorem 2); `notes/lax-sc-completeness.md` §3–4; `notes/semantics-gaps.md` §2; ledger E1, S29, S30.

## 2.3 Examples

**Example (a): the interchanger.** Δ = ΣD¹ ∨ ΣD¹: α : f ⇒ f′ : x → y and β : g ⇒ g′ : y → z.
- `coh_{Δ, (f◁β);(α▷g′) → (α▷g);(f′◁β)}` is accepted. Its cell is the elementary interchanger χ_{α,β}, which is the lax naturality cell when β is a transformation and α an arrow of an element.
- The reverse, `coh_{Δ, (α▷g);(f′◁β) → (f◁β);(α▷g′)}`, is rejected, and no term at all has that type (§2.4).
- There is no horizontal composite. A cell from f ; g to f′ ; g′ has hom-dimension 1, so it cannot use the generator α ⊗ β, which has hom-dimension 2, and no such cell has full support.

**Example (b): inside an object.** In one object C, take two 2-cells a, b of C composable along a 1-cell (the context Σ(ΣD¹ ∨ ΣD¹), placed in the hom 𝒦(X, C)). Both layerings have the same image in 𝔉, so the interchanger between them is accepted in the coherence case in both directions, and it is invertible. With a, b : 1 ⇒ 1, this gives Eckmann–Hilton b ∗ a ≅ a ∗ b as one invertible coherence. This matches 𝒦, where the cells of an object form an ordinary ω-category.

**Example (c): the Gray cube.** See §2.5.

## 2.4 Which coherences are invertible

| Cell | Invertible? | Reason |
|---|---|---|
| coherence case (⟦t⟧ = ⟦u⟧) | yes | the reversed coherence satisfies the same side condition; Benjamin–Markakis's argument goes through unchanged |
| operation case on a single hom | no, as in CaTT | |
| elementary interchanger across an object | **no** | the reverse type is uninhabited (Agda-checked, below) |
| interchange inside one hom | yes | coherence case (§2.3 example (b)) |
| interchanger with an invertible or pseudo factor | only by an element of Inv, chapter 3 | chapter 3 |

**Status.** Non-degeneracy (no term of the reverse interchanger's type) is **Agda-checked** with no hypothesis (`Strict/ReverseInterchanger.agda`, `no-reverse-interchanger`, from strict-model soundness `Strict/Soundness.agda`; ledger E3).

## 2.5 The implemented checker

Two-tier L computes the side condition in the free Gray-enriched category 𝔉(Γ), whose homs are Gray tensors of Steiner complexes:

```
𝔉(Γ)(aᵢ, aⱼ)  =  ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ)      (factors in execution order)
```

Generators are tuples θᵢ₊₁ ⊗ … ⊗ θⱼ with dimension the sum and boundary by the Leibniz formula. The total cell τ_Γ is the tensor of the composites ⟨Θᵢ⟩. Supports are Steiner chains, so the side condition of Lemma 2.2.1 is integer linear algebra.

**The implemented checker.** `graySide` (`Gray/Pure.agda`) decides the operation clause as stated. Its coherence clause is stronger than §2.2's: it asks that t and u each have full Gray support, not merely use every variable. So it accepts fewer coherences, and it is the rule with a full machine-checked soundness proof (`Strict/Soundness`). The rule of §2.2 is `graySideV` (`Gray/CohCaseVar.agda`). The two derive **the same types**: every cell of 𝔉(Δ) between term images is named under either rule (relative-coherence r9 Response 1 for `graySide`, verified, non-constructive; `notes/lax-sc-completeness.md` §3.3). The difference is how: under §2.2's rule one explicit coherence names it (Theorem 1), under `graySide` sometimes only a composite does (example below).

**Decision procedure.** Symbolic supports and an exact cover check (`Gray/Cover.agda`, `Gray/Fast.agda`), proved equal to the explicit support computation for the implemented strong rule only (`fastSide ≡ graySide`). The rule of §2.2, which the integrated kernel uses (`SupportG.sideG` at `CcV.ccV`, with the closure-form operation case), has no fast form yet: it is decided by the explicit supports, and the symbolic version and its equivalence proof are open (ledger S77(t)). Measured growth on n-fold wedges is about n⁶ up to n = 28. Explicit supports are exponential (a term of size O(n) has support of size 3ⁿ), so the symbolic form is required.

**Example (two layerings of one cell).** Δ = ΣD¹ ∨ ΣD¹ as in §2.3 example (a). Let βα = (f◁β);(α▷g′) and βα₂ = (1_{f;g};(f◁β));(α▷g′), the same composite padded with an identity. Both have type f;g → f′;g′, the same image in 𝔉(Δ), and use every variable. So `coh_{Δ, βα → βα₂}` and its reverse are accepted in the coherence case, and they are invertible. Their image is the identity, which does not contain the generator α ⊗ β, so the full-support form rejects them: `graySide` rejects both directions, and no single coherence over Δ has this type (`Gray/CohCaseGap.agda`, `gap`, `no-single`), though a composite of two does (`CohCaseGap.e`). `graySideV` accepts both directions, still accepts the interchanger βα → αβ, and still rejects the reverse and the horizontal composite (`Gray/CohCaseVar.agda`, by evaluation).

**Example (the Gray cube).** Δ = ΣD¹ ∨ ΣD¹ ∨ ΣD¹. The total cell is the top cell of the 3-cube, a 4-cell of 𝒦 between the two hexagons of whiskered interchangers. `hex⁻ ⇛ hex⁺` is accepted as one operation-case coherence over a pasting context, and the reverse is rejected (`Gray/Cube.agda`). No coherence over a non-pasting context is needed; the Gray molecules appear only inside the side-condition computation.

**Semantics.** Every strict Gray-enriched category models two-tier L (Theorem 1 of `notes/pseudo-vs-gray.md` §3.6), and every oriented (∞,ω)-category does (Theorem 2 there, whose hypotheses (D)–(F) are discharged by Campion, arXiv 2311.00205, and Chanavat, arXiv 2603.22242). The coherent-choice gap for interpreting a dependent type theory in an (∞,ω)-category is shared with CaTT (`notes/semantics-gaps.md`).

**Status.** Rule, checker and decidability: **Agda-checked** (`Gray/Support.agda`, `Gray/Typing.agda`, `Gray/Fast.agda`) for `graySide`; for §2.2's variable form, rule and decidability by explicit supports are Agda-checked (`Gray/SupportG.agda`, `Gray/CcV.agda`), and the fast symbolic decision procedure is **open** (ledger S77(t)). Soundness of every derivable term in the strict model: **Agda-checked** with no hypothesis (`Strict/Soundness.agda`; (B) and the total-cell fact are theorems, `Strict/Recon.agda`, `Strict/Bridge.agda`). Conservativity over CaTT on a single hom: **Agda-checked** (ledger E1). (∞,ω) soundness: **proved** from the literature. **Source:** `notes/pseudo-vs-gray.md` §3; `notes/agda-gray-findings.md`; ledger E1–E3, E9.

## 2.6 The generality ordering

**Statement.** If SC_𝔉(Γ, A) then SC_ν(Γ, A′) for the image A′ of A under the collapse 𝔉(Γ) → ν(λΓ). So every derivation of L is a CaTT derivation, up to the collapse of Gray molecules to cartesian composites.

**Status.**
- Every model of P is a model of L (change of base along X ⊗ Y → X × Y): **proved** (`notes/pseudo-vs-gray.md` §2.4).
- The converse direction (P = L + "every mixed cell invertible") is the subject of chapter 3, §3.5. The relative coherence lemma for 𝔉 → ν holds, and the syntactic half (Theorem 3.5.2: CaTT ≃ L⁺ through a translation) holds given SSC, verified and independently reviewed line by line (ledger E5; `notes/conjectures/answered/gray-catt-invertible-mixed-cells-r5-2026-12-15.md`). So P = L + invertibility of the mixed cells holds in both halves, given SSC.
- The studied refinement with directed interchange inside objects (uniform L) sits below L in the same ordering: every uniform derivation translates into an L derivation (`notes/lax-sc-completeness.md` Theorem 6.4), and L is uniform L with every object `ord` (`notes/archive/kernel-uniform-vs-two-tier.md` Proposition 1). It is not the kernel (`notes/archive/uniform-l-alternative.md`).

## 2.7 Dualities

CaTT has a duality D_J for every J ⊆ {1, 2, …}: reverse the cells whose dimension is in J (Benjamin–Markakis). L keeps four of them as symmetries, including op, and four more send it to its oplax mirror.

**Statement (Theorem D2).** D_J acts on homs by the shifted duality K = J − 1, and reverses the wedge (the factor order) iff 1 ∈ J. The result:

| J | effect on L |
|---|---|
| ∅, {2,3,4,…}, {1,3,5,…} (op), {1,2,4,6,…} | **symmetry** (lax ↦ lax) |
| {1}, all, {2,4,6,…}, {3,5,7,…} | **lax ↦ oplax** |
| any other J (e.g. {3}) | neither: lands in a mixed theory |

Restricted to dimension ≤ 3, reversing 1-cells alone swaps lax and oplax, while op (1- and 3-cells) is a symmetry.

**Example.** op = D_odd reverses 3-cells and keeps 2-cells and 4-cells. Over Σ(ΣD¹ ∨ ΣD¹) (§2.3 example (b)) the interchanger of two 2-cells of an object is accepted in the coherence case, and op sends it to its reverse, which is also accepted. So "prove once, get the op-dual free" holds in L.

**Status.**
- The sign arithmetic and classification: **Agda-checked** (`symmetry-classification`, `to-oplax-classification`, `J₃-not-symmetry`; `notes/closed-structure.md` §D.2). The reduction from D_J to (K, order reversal) is the argument there.

**Source.** `notes/closed-structure.md` §D.2; for uniform L, `notes/archive/closed-structure.md` §D.4; ledger D8.

## 2.8 Open surface questions

**Q2.2. How a horizontal composite across objects is written.** The kernel has no horizontal composite; there are two layerings, ∂⁻τ (later factor first) and ∂⁺τ (earlier factor first), related by the directed interchanger from ∂⁻ to ∂⁺.
- *Option A: no notation; the user writes the layering they mean.* Nothing hidden; every composite of transformations across objects is written twice as long.
- *Option B: one infix operator elaborating to the ∂⁻-layering.* From ∂⁻, every other layering is reachable by a derivable cell, so a user never needs the other layering's inverse. Proposed in `notes/invertibility-markings.md` §6.2.
- *Option C: one infix operator elaborating to the ∂⁺-layering.* Nothing is reachable from it without a pseudo hypothesis; matches the reading "earlier factor first".
- *Worked example.* For an element arrow f (earlier) and a transformation α (later), A writes `α_x ; Gf` or `Ff ; α_y` explicitly; B's `f ⋆ α` means `α_x ; Gf`, and the naturality cell goes out of it; C's `f ⋆ α` means `Ff ; α_y`, and the naturality cell comes into it.
- **Decision (evidence: `notes/surface-decisions.md`):** Option B (the ∂⁻-layering). From it every other layering is reached by a derivable cell with no hypothesis; under C the same step needs `ps` (`checker/vignettes/10-surface.ktt`). Explicit layerings stay writable.

**Q2.3. How a failed side condition is reported.** The kernel's answer is a boolean.
- *Option A: report "not admissible".* Cheapest; useless to a person.
- *Option B: report the two strict images and their supports.* Useful: supports are readable sets of tuples; Gray supports are integer chains, so a printer can show them directly.
- *Option C: report the nearest accepted type* (for example, "the reverse direction is accepted"). Most helpful for the common error of a reversed interchanger; needs a search over candidate types.
- **Decision (evidence: `notes/surface-decisions.md`):** B and C together, with definitions folded back to the names the author wrote (K6). The checker's report prints the type as written, both supports by their maximal cells, which clause failed, and whether the reversed type is accepted. The general "nearest accepted type" search is not adopted.
