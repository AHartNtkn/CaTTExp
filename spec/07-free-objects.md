# Chapter 7. Free objects

A free object makes a context into an object: ⟦Γ⟧ is the free ω-category on the computad Γ, and maps ⟦Γ⟧ → C are the same as Γ-shaped diagrams in C. The universal property is an equivalence stated as filler rules, one per dimension, with no definitional β or η. ⟦Γ⟧ is not a primitive: it is the initial model μ(Δ_Γ) (chapter 9, §9.3), and the rules of §7.2 are its derived forms.

**Notation.** Free objects are ordinary objects. Chapter 8's shapes ⟦Θ⟧ are these same free objects (one sort, §7.5).

## 7.1 How a universal property is stated

**Schema (LIFT).** A restriction R : X → Y between ω-categories is an equivalence when
```
 y an object of Y
──────────────────────────────────────────────    (LIFT₀)
 an object x of X,  and an invertible cell  R x ≅ y  in Y

 u, u′ parallel k-cells of X,   θ : R u → R u′  in Y
──────────────────────────────────────────────    (LIFT_{k+1})
 a cell v : u → u′ of X,  and an invertible cell  R v ≅ θ  in Y

 u, u′ parallel k-cells of X,   θ : R u ≡ R u′  in Y
──────────────────────────────────────────────    (LIFT≡_{k+1})
 a cell v : u ≡ u′ of X,  and an invertible cell  R v ≅ θ  in Y
```
The invertible cells have type ≡. The third form says that R reflects invertible cells. With it, the lift of an invertible θ is invertible.

This is the coinductive definition of equivalence written as filler rules, the same pattern as `uni` (chapter 6). No side conditions beyond well-typedness, and no equations. A former may state the schema for the θ it admits, instead of for all θ.

**Rows.** Limits are the instance of this schema; FULL and (G-abs), the former other rows, were removed (ledger E32). For a limit, R sends f to π ∘ f, every θ is admitted, and the lifts are Λ, u, and [φ, m] of the derived (lift→), iterated, with their comparisons (chapter 9, §9.3). The lift of an invertible θ is invertible, by (LIFT≡) (chapter 3, §3.3). (`notes/one-lifting-rule.md`.)

**Source.** `notes/free-objects.md` §1.3.

## 7.2 The free object on a context (A1 = R-A)

**Rule (derived, in the form a user writes).**
```
 Γ ⊢          (Γ a closed context)                Γ ⊢
───────────────────── (FREE)               ─────────────────────── (GEN)
 Θ ⊢ ⟦Γ⟧ : ⋆                                Θ ⊢ η_Γ : Γ ⇒ ⟦Γ⟧
```
η_Γ is the **generic diagram**: η_Γ(x) is the generator x, a cell of ⟦Γ⟧. The universal property is LIFT for the restriction
```
R : Hom(⟦Γ⟧, C) → Diag(Γ, C),    F ↦ η_Γ ; F
```
At dimension 0:
```
 Θ ⊢ σ : Γ ⇒ C
─────────────────────────────────────────────    (LIFT₀)
 Θ ⊢ ⟨σ⟩ : ⟦Γ⟧ → C
 Θ ⊢ β_σ : η_Γ ; ⟨σ⟩ ≅ σ      (invertible 1-cell of Diag(Γ, C))
```
At dimension 1: given F, G : ⟦Γ⟧ → C and a lax transformation of diagrams θ between their restrictions, a transformation ⟨θ⟩ : F → G with an invertible cell relating its restriction to θ. Higher dimensions follow the pattern, with Diag(Γ, C)'s higher cells shaped by the cylinders Γ ⊗ Dᵏ of chapter 5.

**Reading (`notes/design-decisions.md` §7; ledger S23).** ⟦Γ⟧ is the initial model μ(Δ_Γ) of chapter 9, §9.3, where Δ_Γ is X with Γ placed in the multimaps ( ▸ X): an object variable of Γ becomes an operation x : ( ▸ X), a cell variable a cell between composites with target X. By A1 (chapter 8) these are the elements ⊤ → X. Since Δ_Γ is unbased and its sources are empty, its structures may be taken in the multimaps (L, –, R ▸ C), so ⟦Γ⟧ has its universal property also with other inputs beside it (chapter 9, §9.3, "Structures in multimaps"). Δ_Γ is a first signature. (FREE) is INIT-form, (GEN) is the generic model, LIFT₀ is INIT-J1 with J2, and LIFT_n is INIT's level n through the cotensor [⟦Dⁿ⟧, C]: a Δ_Γ-model in that cotensor is an n-cell of Diag(Γ, C), shaped by the cylinder Γ ⊗ Dⁿ (`notes/unified-engine.md` Corollary U4.2 and Lemma U4.5, argument level). The rules of this section are the derived forms a user writes. This chapter comes before chapter 9 for exposition only. Agda: `Binder/FreeAsInit` (free objects as INIT terms), and INIT's formers as terms of the earlier binder, `Binder/BrepInit`.

**Side condition and decision procedure.** Γ ⊢ (decidable, chapter 1). No free-variable condition: the rule asserts nothing about Γ, it names its free object.

**Example.**
- ⟦Dⁿ⟧ is the n-disk, and its source and target maps ⟦Dⁿ⁻¹⟧ → ⟦Dⁿ⟧ are ⟦τ⟧ for the two face substitutions.
- A substitution Δ ⊢ τ : Γ gives ⟦τ⟧ := ⟨τ[η_Δ]⟩ : ⟦Γ⟧ → ⟦Δ⟧. For composable substitutions, ⟦τ⟧ ; ⟦τ′⟧ and ⟦τ′ ∘ τ⟧ are related by an invertible cell from LIFT₁, not by an equation.
- A CaTT operation over Γ becomes a map between free objects, and applying it to cells of C is precomposition.

**Semantics.** Strict model: the free strict ω-category on the polygraph Γ. Weak model: the free Grothendieck–Maltsiniotis ω-category on the computad Γ, i.e. Free(Γ) of chapter 4.

**Status.** Under the reading as an initial model, every LIFT_n is sound in Cat_ω by INIT's soundness theorem (chapter 9, §9.3). The items below concern the direct argument through decomposition of diagrams, and are kept as independent evidence and for the comparison maps they construct.
- **Decomposition of diagrams** (C3), Diag((Γ, x : A), C) ≃ Diag(Γ, C) ×_{Diag(∂D, C)} Diag(D, C): **proved** as an isomorphism onto the strict pullback at every level for every finite Γ (the cylinder contexts exist by chapter 5). For globular Γ it is an **isomorphism of CaTT models**, compatible on the nose with composition and every higher operation (Proposition D, `notes/free-objects-proofs.md` §2.4). For strong-Steiner Γ the compatibility holds up to coherent invertible cells. For other Γ each operation is compatible separately, and the higher coherences are open (ledger C3, item C3a-ng).
- **Lifting** (C3 (L)): unconditional at every level.
- **Invertibility of the lift** (C3 (I)): proved semantically (independently checked). Its kernel form, and with it boundary restriction as an ω-equifibration (C3b), is conditional only on the soundness of (LIFT≡) (ledger C3, not pursued because nothing uses it; `notes/limits-free-soundness.md` §11.6, §11.9).
- **Conservativity** (C5), cells of ⟦Γ⟧ between CaTT terms are exactly CaTT terms: non-collapse half **proved** under P (strict cartesian model) and under L (strict Gray model 𝔖, Prop. 5L, argument level, independently checked); weak half by Proposition C5w (argued, independently checked), conditional on the existence table of `notes/limits-free-soundness.md` §3.3 (ledger E11).
- Agda: cylinder contexts for globular Γ and the depth-2 left-unitor naturality cell (ledger C7).

**Source.** `notes/free-objects.md` §2; `notes/free-objects-proofs.md`; `notes/limits-representables.md` §5.2 (R-A); ledger C3, C5, C7.

## 7.3 Attaching a cell (A2), derived

**Rule (derived from 7.2 and the colimit rules of chapter 6).**
```
 Θ ⊢ C : ⋆      Θ ⊢ (a, b) : ∂Dⁿ ⇒ C
──────────────────────────────────────────    (ATTACH)
 Θ ⊢ C[x : a → b] : ⋆,   ι : C → C[x : a → b],   x : ι a → ι b
```
C[x : a → b] is the pseudo pushout of C ← ⟦∂Dⁿ⟧ → ⟦Dⁿ⟧, the left map being ⟨(a, b)⟩. Its universal property: maps out of C[x : a → b] are maps F out of C together with a cell F a → F b, i.e. LIFT for
```
R : Hom(C[x : a → b], D)  →  Hom(C, D) ×_{Diag(∂Dⁿ, D)} Diag(Dⁿ, D)
```
The initial object 0 is ⟦ε⟧.

**Why A1 is the form.** `notes/free-objects.md` §4.4 compares A1 (one object per context) and A2 (initial object plus one-cell attachment). The comparison turns on one structural fact: **A2 = A1 + pushouts along boundary inclusions**, and with general pseudo pushouts the two are interderivable, A1 being the smaller addition. The kernel has pseudo pushouts: the colimit of a span at the labels `inv` (chapter 6, §6.3). R-A in ordinary mathematics (chapter 9) also uses A1's form; there R-A and R-A⁺ are instances of the initial-model rule INIT (§9.3), and every free object ⟦Γ⟧ of A1 is one (§7.2, Reading). So the spec takes A1, itself an INIT instance, as the form and derives ATTACH. Chapter 8's shapes ⟦Δ⟧ are these free objects (§7.5). This is **stated here**, by that argument, and recorded in `notes/free-objects.md` §4.4 (ledger S10).

**Example.** ℤ in chapter 9 is a localisation of the loop ⟦x, s : x → x⟧, a finite pushout. Under A1 + pushouts it needs no further primitive.

**Status.** The interderivability: **proved** (`notes/free-objects.md` §4.1, §3.3, with the decomposition property C3). The choice of form: **stated here** (S10).

## 7.4 Free object as a lax colimit of the point

**Statement.** ⟦Γ⟧ ≃ laxcolim_Γ(const ⊤). It is a second route to (FREE), from the colimit rules.

**Status.** Semantically **proved** (`notes/limits-representables.md` §10.3). Syntactically, with the specified cocone: φ (family ⇒ cocone) exists in every dimension; the full equivalence is **proved** for graphs (machine-checked on 6 graphs) and in dimension 2 (ψ and one homotopy machine-checked on 9 shapes, the other on paper); level 0 holds for every globular Γ in every dimension (ledger B20, Lemma G); dimension ≥ 3 and the higher cocone morphisms are reduced by Proposition T (`notes/limits-free-soundness.md` §6) to argued steps, independently checked for globular Γ (`notes/limits-free-soundness.md` §11.8, §11.13; ledger B6, B20, B21). Since both sides are INIT instances (§7.2 Reading; chapter 6, §6.3 Reading), the statement reduces by the Morita lemma to an equivalence of the two contexts whose comparison cells are unitor coherences, which RC supplies (`notes/unified-engine.md` §5.3, "Consequence for §7.4"). The higher cocone morphisms disappear: they are INIT's levels on both sides. That context equivalence is not written out, and nothing uses it: (FREE) is an INIT instance and does not need this derivation. **Source:** `notes/specified-cones.md` §6.

## 7.5 Free objects and chapter 8's shapes

**One sort** (`notes/design-decisions.md` §10; ledger S40). The shapes ⟦Θ⟧ in chapter 8's multimap types are the free objects of §7.2, so maps out of ⟦Θ⟧ and shape diagrams (⟦Θ⟧ ▸ C) are the same judgment, and an element ⊤ → C (⊤ ≃ ⟦D⁰⟧) is a point ( ▸ C) by the unit row. No bridge rule is needed (chapter 8, §8.8).

**Why the identification matters.** With two sorts and no bridge, a graded countermodel satisfies every other rule and separates elements from points (`notes/ordinary-math.md` Theorem 6.4 (a)). One sort removes that gap by construction.

**Status.** Sound in Cat_ω (both are Θ). Exactness of chapter 8 with one sort: **proved** at argument level and independently checked, with amendment A1, the unit is terminal (`notes/one-sort-closed-structure.md` §7.2–7.3). Conservativity, including the exact criterion for hypothetical contexts: chapter 8, §8.5. The notation ⟦Θ⟧♭ in `notes/design-decisions.md` §4 means ⟦Θ⟧.

## 7.6 Open surface questions

**Q7.1. How free objects are named.**
- *Option A: by their context*, `⟦x : ⋆, s : x → x⟧`. Exactly the kernel; long names for common objects.
- *Option B: by declarations*, `object N := free (x : ⋆, s : x → x)`, elaborated to ⟦…⟧ and the generic diagram. Readable; the user must know that two declarations of the same context are equivalent but not equal objects.
- **Decision (evidence: `notes/surface-decisions.md`):** A, named by a user abbreviation (`let N := Mu{…}`). Two declarations of the same context, with different variable names, are the same kernel object, not merely equivalent ones (`10-surface`: `id(Nat1) : Nat1 -> Nat2`). So B's stated cost does not arise, and B's readable name is A with `let`.

**Q7.2. How lifts are written.** LIFT₀ produces ⟨σ⟩ and β_σ; higher LIFT produces cells with invertible comparisons.
- *Option A: explicit* `lift σ` and `lift-cell σ`. Nothing hidden; every use of a universal property writes both.
- *Option B: pattern-matching notation* (define a map out of ⟦Γ⟧ by giving its values on generators), elaborated to ⟨σ⟩, with β_σ inserted where a computation needs it. Reads like recursion; every elaborated β_σ is an invertible cell the user did not write, which matters when lax and pseudo comparisons are mixed.
- **Decision (evidence: `notes/surface-decisions.md`):** Option B (pattern matching, with β inserted); explicit `rec`/`beta` stay writable. Every β has type ≡, including β on a lax cell constructor (`10-surface`, the directed loop), so an inserted β never changes a statement, just as with Q0.3's inserted coherences. Built in `checker/` (`notes/surface-producers.md`): `match B { op => value | … }` elaborates to rec, and computation cells are holes filled by β on paths.
