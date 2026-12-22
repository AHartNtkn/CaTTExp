# Base-fixing equivalence of cocone decorations in Gray CaTT, over bases that are not coherent

*This problem is self-contained. Everything under "What is known" is proved and is not asked again. Earlier reports are cited by permanent link:*
- *[R1]* <https://github.com/AHartNtkn/CaTTExp/blob/3d6f058426f4140e46d572e1dde7d04640f585a9/notes/conjectures/answered/gray-catt-relative-coherence-steiner-2026-12-14.md>
- *[R2]* <https://github.com/AHartNtkn/CaTTExp/blob/3d6f058426f4140e46d572e1dde7d04640f585a9/notes/conjectures/answered/gray-catt-relative-coherence-steiner-r2-2026-12-14.md>
- *[R3]* the round-3 report, at the permanent link given in §5.

**What we are asking for.** Let Γ be a finite context of the Gray variant L of CaTT. Adjoin to Γ a fresh apex X and cocone-type data with a cylinder parameter. There are two standard ways to do this. They are syntactically different, and they agree in the free strict Gray model. Both are built by recursion on the syntax of Γ's terms, from fixed choices over pasting contexts.

We ask whether two such constructions are always equivalent **relative to Γ**, fixing Γ and X. The question is for every Γ, including Γ that are not coherent against their strict model. Earlier rounds showed that a proof through coherence of the whole extended context cannot work.

## 1. Setting

**CaTT** (Finster–Mimram, arXiv 1706.02866).
- Contexts are finite lists of typed variables. Types are ⋆ or t →_A u.
- Terms are variables or coh_{P, B}[σ], with P a pasting context, B a type over P and σ a substitution into P.

**L.** L has the same syntax. Every pasting context is a wedge P = ΣΘ₁ ∨ … ∨ ΣΘₙ. The model 𝔉(P) is the free strict Gray-enriched category (Ara–Maltsiniotis Gray tensor), with homs ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ). L allows coh_{P, t → u} in two cases:
- the coherence case, where ⟦t⟧ = ⟦u⟧ in 𝔉(P) and t, u are full;
- the operation case, where ⟦t⟧, ⟦u⟧ are the source and target of the total cell of 𝔉(P).

The operation case gives the directed interchanger and not its reverse. For a finite context Δ, 𝔉(Δ) is the free strict Gray-enriched category, and A_Δ is the free L-algebra. The term interpretation is η_Δ : A_Δ → 𝔉(Δ).

**Homotopy theory** ([R2] Parts III and X). L-algebras with a fixed object set carry a left semimodel structure. Its weak equivalences are the homwise ω-weak equivalences of Fujii–Hoshino–Maehara (arXiv 2406.13240, 2511.09849), and every object is fibrant. A finite context is **coherent** when η_Δ is a weak equivalence. Equivalently, prescribed-boundary FULL holds in every dimension, and ELid holds in every dimension (parallel terms with equal image are joined by a term of identity image).

**Sink extensions and decorations.**
- A *sink extension* of Γ at X is Γ, then X : ⋆, then variables whose 0-target is X.
- Fix a finite strong Steiner *parameter* complex P, for example (λDⁿ)°.
- A **decoration system** 𝒞 consists of the following data:
  - for each m ≥ 0 and each basis cell l of P, a type T_{m,l}, written over the decoration of the m-disk;
  - for each L-head coh_{Q,B} over a pasting context Q, and each l, a term H_{Q,B,l}.
- 𝒞(Γ) is then defined by recursion on Γ:
  - for each variable v of Γ of dimension m, and each l in a face-compatible order, a new variable N(v, l) : T_{m,l}[v, ∂v, 𝒟(∂v)];
  - 𝒟(x, l) := N(x, l) for a variable x;
  - 𝒟(coh_{Q,B}[δ], l) := H_{Q,B,l}[δ, 𝒟(δ)].

  The data must be such that every C(Q), for Q pasting, is a well-formed sink extension, and such that faces are compatible.
- Two decoration systems are **pasting-equivalent** when, for every pasting Q, there are substitutions σ_Q : 𝒞₁(Q) → 𝒞₂(Q) and τ_Q back, fixing Q and X, with invertible comparisons to the identities. These must be compatible with the generic heads, in the sense that substitution along δ carries σ_Q and τ_Q to σ_{Q′} and τ_{Q′}, up to the same kind of comparison.
- A **base-fixing equivalence** between 𝒞₁(Γ) and 𝒞₂(Γ) is a pair of substitutions σ, τ that are literally the identity on Γ and X, with invertible comparison cells τ[σ] ⇒ id and σ[τ] ⇒ id that are identities on Γ and X. Equivalently, after cofibrant replacement, A_Γ → A_{𝒞₁(Γ)} and A_Γ → A_{𝒞₂(Γ)} are weakly equivalent under A_Γ, by maps realised syntactically.

**The two instances.** The parameter is P = (λDⁿ)°.
- **(I) The cocone transfor shape.** coTr_n(Γ; c) is the odd dual of the iterated relative Gray cylinder Dⁿ ⊗ (c ⋆ Γ) relative to {c} ⊔ Γ. Its generic heads are chosen by FULL over coTr_n(Q) for pasting Q.
- **(II) The transposed cocone.** Here each entry t of the lax cocone context Cocone(Γ; X) (legs q_v : v → X, cells q_h : q_s ⇒ h ; q_t) is replaced by its Gray cylinder t ⊗ Dⁿ relative to t ⊗ ∂Dⁿ. Its generic heads are given by [R3] §7, by the canonical cocone-cylinder chain maps C(−) ⊗ D and Φ.

In the strict model the two are isomorphic: both present the cocone models in the cotensor by Dⁿ.

## 2. What is known

1. **Homwise strong Steiner contexts are coherent** ([R2] together with the lifted multitensor of [R2] Parts XII–XIV preserving weak equivalences and homotopy colimits). For a pasting Q, both 𝒞_I(Q) and 𝒞_II(Q) are homwise strong Steiner, by [R1] Part III. So both are coherent, and they are base-fixing equivalent for pasting Γ.
2. **The comparison context is coherent.** Let G(Q) be Q, then both decorations over Q and X, then comparison variables κ(q, l) of Leibniz-cylinder shape in the parameter (λDⁿ ⊗ λD¹)°. Then G(Q) is homwise strong Steiner, because R1 Part III uses only that the parameter is finite strong Steiner. So G(Q) is coherent.
3. **Coherence of Γ fails in general** ([R3]). There is a 25-variable context Γ whose strict quotient is strong Steiner but which first fails ELid₆ and FULL₇. Every sink extension of Γ, in particular every 𝒞_I(Γ) and 𝒞_II(Γ), contains the failing hom unchanged. Its hom (x, z) has two parallel 6-cells with the same strict image and no 7-cell between them.
4. **Strict images do not suffice.** By item 3, two sink extensions of that Γ that attach a new variable along the two different 6-cells have equal strict images. They are probably not equivalent under A_Γ. So any proof must use that both contexts decorate the **same** terms of Γ.
5. **Where the naive proof breaks.** Build σ, τ, κ by generic choices in G(Q), then substitute along Γ's terms. This fails at the top entries. σ(N₁(v, l)) must be a term of 𝒞₂(Γ) whose boundary has the first shape. Getting it from N₂(v, l) means transporting against κ, and κ is directed in G(Q). In the smallest generic instance (m = 1, n = 0), the hom (x, X) of G(Q) is the free category on N₁x → N₂x → f;N₂y ← f;N₁y, and it has no arrow N₁x → f;N₁y.
6. **Invertibility.** In L, a cell with identity strict image is invertible, by an exact invertibility test at the free strict Gray model.

## 3. Questions

**Q1 (main).** Let 𝒞₁ and 𝒞₂ be pasting-equivalent decoration systems. Are 𝒞₁(Γ) and 𝒞₂(Γ) base-fixing equivalent for **every** finite L-context Γ, coherent or not? In homotopical terms: is the extension A_Γ ↦ A_{𝒞(Γ)} invariant, up to weak equivalence under A_Γ, under a pasting-level equivalence of the generic data? Prove it, or give a counterexample. In particular, settle instances (I) and (II) for every Γ and every n.

**Q2 (main, the expected key step).** Prove either of the following, for every pasting Q and every n.
- **(a)** G(Q) with every κ marked invertible has ELid and FULL in every dimension relative to the model in which κ is collapsed to identities. Possible sources: the inverse-package trivial cofibration A → A⁺ and its preservation by the lifted multitensor; or reversible-cylinder operations on raw L-algebras.
- **(b)** A Morita lemma for invertible-horn extensions. If Δ₁ and Δ₂ embed in a common context, each by adding pairs (N, κ) in which N is a free face of an invertible κ, then μΔ₁ ≃ μΔ₂ (initial models), together with its contravariant form for representing objects.

Then show that this suffices for Q1.

**Q3 (fallback).** Instances (I) and (II) for the round-3 context Γ of item 3 and n = 0, 1.

## 4. What counts as a solution

A proof or disproof of Q1 for all finite Γ and every n, or a proof of Q2 together with the reduction of Q1 to it. Constructive σ, τ and κ are preferred but not required.

## 5. Literature (searched 2026-12-22)

- Finster–Mimram arXiv 1706.02866; Benjamin–Markakis–Sarti arXiv 2405.00398; Benjamin–Markakis arXiv 2406.12127.
- Steiner, HHA 6 (2004); Ara–Maltsiniotis arXiv 1607.00668.
- Fujii–Hoshino–Maehara arXiv 2406.13240, 2511.09849; Batanin–Cisinski–Weber arXiv 1106.1979.
- Dugger–Spivak arXiv 0910.0814 (necklaces).
- [R1], [R2] (above). [R3]: <https://github.com/AHartNtkn/CaTTExp/blob/5e2182671e64c89881b485a6437933e5b7fd9238/notes/conjectures/answered/gray-catt-relative-coherence-steiner-r3-2026-12-22.md>

No published result was found on base-relative coherence for Gray or lax CaTT variants over non-coherent bases.
