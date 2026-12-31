# The complete Rocq formalization of the CaTTExp kernel: what has to be defined and proved

This document says when the formalization is finished. It lists every definition to encode and every theorem to prove, the only facts that may be assumed, what to do with the code that exists, and how completion is checked. It describes the end state only.

**The subject.** The *kernel* is a type theory for (∞,ω)-categories in the style of CaTT (Finster–Mimram). Its objects are read as (∞,ω)-categories, its maps as functors, and its higher cells as lax transformations. It has one coherence rule, one contraction rule, invertible cells, and first and last structures (initial and terminal models of finite signatures). Equality of terms is syntactic identity.

**The normative text** is §§1–10 of `spec/kernel-summary.md` at commit `7e881b5ad` of <https://github.com/ahartntkn/cattexp>, called *the sheet* below. The notes and the code in `rocq/` are cited at the same commit. The paragraph *What is implemented* in §10 is a status report and no part of the requirement. "§6" without a file name is a section of the sheet. If a chapter in `spec/`, a note, or existing code differs from the sheet, the sheet wins. Where Part A says that it replaces a wording of the sheet (ω in Def 14, and the initial parts at (mor) in Defs 11 and 14), Part A wins. Where the sheet leaves something open, Part A of this document fixes it. §11 of the sheet lists derived rules. They are not part of the kernel. Of these, and of the statements that §§1–10 mark as derived, only those named in Part E are required.

**What the result is for.**
1. *Soundness* (Part C) is the most important theorem. It shows that everything proved in the kernel is true of (∞,ω)-categories.
2. *Metatheory* (Part B) shows that the rules are a type theory: they can be used at every signature, they are stable under substitution, and a program can check them.
3. *Canonicity* (Part D) shows that closed terms are what one expects, so the kernel proves nothing unintended about free objects and closed numbers are numerals.
4. *Derived results* (Part E) show that the defined notions (fibration, core, image, product) have the properties for which they are defined.

**Contents.** [Part A: definitions](#part-a-definitions) · [Part B: metatheory](#part-b-metatheory) · [Part C: soundness](#part-c-soundness-in-ω-categories) · [Part D: canonicity](#part-d-canonicity) · [Part E: derived results](#part-e-derived-results) · [Part F: known gaps](#part-f-known-gaps-in-the-paper-proofs) · [Part G: existing code](#part-g-the-existing-rocq-code) · [Part H: standards](#part-h-standards) · [Part I: checking completion](#part-i-how-completion-is-checked) · [Part J: order of dependence](#part-j-order-of-dependence)

**Status of the mathematics.** Every theorem below has an argument on paper unless Part F says otherwise. These arguments are informal, and some were written for an earlier form of the rules. Part F lists the known gaps. If a statement here turns out to be false or not provable as written, the finding is a counterexample or the exact failing case, in writing. The project then corrects the sheet or this document. A weaker statement is never substituted silently.

---

## Part A: definitions

Each item is complete when the Rocq definition expresses exactly the cited text, for every instance the text allows, with the clarifications given here. A restriction to a dimension, a gap, a number of inputs, a number of carriers or a nesting depth is not acceptable anywhere.

### A.1 Syntax and judgments

**Def 1. Raw syntax (§1).** Contexts, types, terms and substitutions as inductive types, with the formers of §1 and no others. Terms are taken up to renaming of bound variables. Every former carries the data that the paragraph *Displayed boundaries* of §1 asks for.
- Signatures and the expressions `F ::= K | X | μΔ′ | ∀Δ′` have their own inductive type. The context of a signature is computed from it by one function. No definition or proof recognizes a signature by inspecting a raw context.
- The syntax has no object standing for a list of objects, and no separate former for planar substitution. Multimaps are a type (Def 3), and a planar composite is a coherence (§5).
- No term stores a part that can be computed from its other parts without typing, such as Θ₀ or κ in a coherence.

**Def 2. Substitution.** Capture-avoiding substitution on all of Def 1, identity substitutions and composition.

**Def 3. Multimap types and gaps (§§1, 5).** The type (X₁, …, Xₙ ▸ Z) for every n ≥ 0, with X → Z for n = 1. The type of a cell between multimaps with n inputs records its gap g, 0 ≤ g ≤ n. Gap g is the place after exactly g inputs, so 0 is the first gap and n the last. All higher cells over it are in the same gap. Cells of type ≡ between maps record a gap in the same way. Cells between objects have none. The type t →_A u is formed only if no level of A is of type ≡.

**Def 4. The judgments (§1).** All judgments of the table in §1 (five rows, eight judgments), and "Δ is a first signature over Γ" and "Δ is a last signature over Γ", as inductively defined relations. Each rule is one constructor, or one entry of a table that gives its premises, arity and result. No rule has a premise that its own conclusion is well typed. That this follows is Thm 6. Boolean functions occur in the decision procedures of Part B and nowhere in the definition of the judgments.

### A.2 Coherence

**Def 5. Pasting contexts (§§1, 5).** Globular pasting contexts by (pss), (pse), (psd), (ps). Planar trees as in §5, for any number of vertices and inputs, with a globular context of any dimension at each vertex and its cells in any one gap. The entries may be listed in any order in which each follows the variables of its type. The input word w(T) is defined for every tree. The total cell τ_T is a cell in gap g if the shapes stand together in w(T) after g objects, and a multimap if there are no shapes. Otherwise T has no total cell.

**Def 6. The free structure 𝔉(Δ) (§2).** Defined by augmented directed complexes with basis (Steiner):
- λΘ, the complex of a globular pasting context Θ; the tensor, with differential d(a ⊗ b) = da ⊗ b + (−1)^{|a|} a ⊗ db; and the strict ω-category νK of a complex K;
- for globular Δ = ΣΘ₁ ∨ … ∨ ΣΘₙ with objects a₀, …, aₙ and all its cells in the last gap, the homs in that gap are 𝔉(Δ)(aᵢ, aⱼ) = ν(λΘᵢ₊₁ ⊗ … ⊗ λΘⱼ) for i ≤ j. If all its cells are in the first gap, the homs in that gap have the factors in the opposite order. For i > j the hom is empty. Composition across an object is the tensor;
- for a planar tree T, the *pieces* 𝔉(T)(S)_g. Here S is a connected subtree of T, possibly a single edge, with inputs X₁, …, Xₙ and output Z, and 0 ≤ g ≤ n. Take each choice of a 0-cell of Θ_v at every vertex v of S whose shape does not stand in gap g of w(S). The piece is the disjoint union, over these choices, of ν(⊗ λΘ_v), with v over the other vertices of S in the order of w(S). A vertex without cells has one 0-cell and contributes no factor. A map (X⃗ ▸ Z) is a subtree with these inputs and this output and a choice of 0-cell at each of its vertices. A cell type in gap g over (X⃗ ▸ Z) is read in the piece of the subtree with these inputs and output. If there is no such subtree, there is no cell;
- the globular case is the tree with one input, in which a subtree is a pair i ≤ j. A chain may have some vertices with cells in the first gap and some with cells in the last. The definition by pieces covers this case.

*Orientation test.* For α : f → f′ and β : g → g′ across an object in the last gap, there is exactly one cell (f ◃ β) ; (α ▹ g′) → (α ▹ g) ; (f′ ◃ β) and no cell in the reverse direction. In the first gap it is the other way round.

**Def 7. Values.** The value ⟦t⟧ in 𝔉(Δ) of an operation-free term t over a pasting context Δ. A variable has the value of its generator. A coherence coh_{Θ,A}[σ] has the image under σ of the one cell that SC provides for (Θ₀, A[κ]). A term of type ≡, and its arrow, have the value of an identity.

**Def 8. The side condition SC (§2),** as a proposition about 𝔉(Δ): SC(Δ, t →_A u) says that 𝔉(Δ) has exactly one cell from ⟦t⟧ to ⟦u⟧. SC(Δ, t ≡_A u) says that ⟦t⟧ = ⟦u⟧. For maps, SC(Δ, (X⃗ ▸ Z)) says that 𝔉(Δ) has exactly one map with inputs X⃗ and output Z. This includes X → Z. For objects, SC(Δ, X ≡ Y) says that X and Y have the same value. No case distinction and no program occurs in this definition.

**Def 9. Contraction of contexts, Θ ⊢ct Θ₀ by κ (§4).** A relation given by single steps, followed by a reordering of the remaining entries into a pasting context. Each step takes an entry c : u ≡ y or c : y ≡ u of the highest dimension that is left, with y a variable that u does not mention. If both ends are variables, the later one is removed.

**Def 10. The rule (coh) (§§2, 4, 5):** one former and one rule, for globular contexts and planar trees, with or without entries of type ≡. *Operation-free* is as in §2, at every depth.

### A.3 Contraction and invertible cells

**Def 11. Γ ⊢ E ▷ δ, (con) and (con-β) (§§4, 6),** with the three forms of E, and nothing else:
- (≡), at both orientations of c, for objects, multimaps and cells, in every gap;
- (lift), for first and last structures, and the two forms with inputs beside the carrier (Def 16);
- (mor), with the condition on C of §6: all sources are over Γ, and the target is a covariant expression in the carriers B (the same notion as for the sources and targets of entries, Def 13), or C is a type of cells ≡ between families: w ≡ w′, or a type of cells ≡ of any dimension over it. Here w and w′ are terms of ⋆ (Def 14), or such terms after a map, with the same list of sources S⃗ over Γ, the same variance and the same side. A term U(Ψ) → Core(Z) counts as having every variance and side, since Core(Z) is a groupoid. If a source of w and w′ could contain a carrier, (nat) would be inconsistent. Such a type is several entries: an equivalence or a cell ≡ of total objects, and the cell that says that it lies over S⃗ (Def 14). (con) gives one term for each, and each of these terms also carries w and w′ with all the data of Def 14 and Def 18, because C shows only the total objects (*Displayed boundaries*, §1). A later type mentions the earlier terms, and at the point it is moved along their (con-β). A type w → w′ is not allowed. It was until 2026-12-29. It is not needed for the types of morphisms, and (nat) at it is derived from the case w ≡ w′ (`notes/rules-typed-at-every-signature.md` §4.6, Lemma 2).

At (mor) the signature is any initial part Δ′ of a signature. It may also end with the first part alone of a cell o over ⋆ or of a cell between families, which is a map or a cell of total objects. The types of the later components use this. No other incomplete entry is allowed.

E is always the last part of the context. Later entries are handled by Thm 20. C is displayed and may contain any former. At (≡) it is any type but ⋆. At (lift) and (mor) it is a type of multimaps, or of cells → or ≡ of any dimension between multimaps, apart from the types between families at (mor). The type (con-β) is con(p)[δ] ≡ p, with p itself on the right.

**Def 12. (eqv) and (eqv°) (§4),** for t between objects, between parallel multimaps in any gap, and between cells of any dimension. Refl, |c| and Inv(t) are definitions, not formers.

### A.4 First and last structures

**Def 13. Signatures (§6):** carriers, operations with any number of sources, cells → and ≡ of every dimension in every gap between multimaps, and the three-line table that defines *first* and *last*, with nested signatures to any depth. Δ′ is first or last by itself. So it may be a signature over Core(Z′) (§8) with Z′ over Γ, whether Δ is over the same Core, over another one or over none. This holds for the sources and targets of entries and for the target of C in (nat). Inside a term U(Ψ), and in a signature over Core(Z) and ⋆, a source also needs its projection to Core(Z) (§8). The expressions X.N are included for every base P, every n : N → P, every term x : X → P over the earlier entries, both directions N ↓ X and X ↓ N, and both gaps of r. *`lim` targets*, *tensor sources* and the object data of Def 17 are notations. Each has an explicit translation into entries, and the rules see only the result. A signature records with each source S the initial part of Δ over which S is typed, or that S is over Γ. This record is data of the signature, and nothing is computed from which entries S mentions. It is a choice and is not determined by the rest of the signature. An elaborator would choose the shortest part.

**Def 14. Bases and terms of ⋆ (§§6, 8):**
- a base is an object over Γ, or ⋆ with a variance v ∈ {+, −} and a side ◁ or ▷. ⋆ without a mark is ⋆⁺ at ◁. A family (S⃗ ▸ ⋆ᵛ) is a context of the form Fib of this variance and side (Def 18), cocartesian for + and cartesian for −. A cell F → G is a map of the total objects over S⃗, from F to G at ⋆⁺ and from G to F at ⋆⁻. Every place that takes ⋆ takes each of the four bases: under a carrier, as the test object in (lift), as P in X.N, and for the values of entries. The carriers of one signature may have different variances and sides. The variance and the side are data of the base, and the rules are stated once. In the rest of this document ⋆ in such a place stands for any of the four. Cells between families, ≡ between families and pullback of families are as in §6. A cell of type ≡ between two cells m, m′ : F → G of families, with their cells o, o′ over S⃗, is a cell θ : m ≡ m′ of total objects together with a cell (θ ▹ p_G) · o′ ≡ o (at ⋆⁻, with p_F for p_G), and the same in every dimension. So it lies over the identity of S⃗. Without the second part the kernel is inconsistent (`notes/reviews/sheet-hypotheses-audit-2026-12-28.md` §1);
- carriers over a base in a first signature, with p and the cells o_d : d ; p ≡ w and o_r. The value of an entry d (the w of o_d, the ω of o_r, and over ⋆ also the cells and the inverse data that belong to it) is a term over the entries before d. It uses neither d nor o_d. A cell entry r : u → v is declared with ω : u ; p → v ; p, and o_r is r ▹ p ≡ ω. If u and v are cells, ω is u ▹ p → v ▹ p, and for r : u ≡ v it has type ≡. Over ⋆ the ω of an entry r : u ≡ v between multimaps is then an equivalence over S⃗, given with its inverse data. A map without them is refused, since otherwise the kernel is inconsistent. The sheet writes ω : w_u → w_v, where w_u is u ; p moved along the cells o. That is notation for the ω here, moved along these cells. It is not part of the rule, because w_u depends on the body of u, and then unfolding an opaque definition would change the type of o_r. For the entry e of "full over" (Def 19), ω is the composite (h ◃ d) ▹ p ≡ h ◃ (d ▹ p) ≡ h ◃ g ≡ r ▹ p of associativity, h ◃ o_d and κ, with the moves along associativity that the types of h ◃ g and r ▹ p need. For B = ⋆, t ; p stands for the pullback t ; El and r ▹ p for transport of El along r (from El_u to El_v at ⋆⁺, from El_v to El_u at ⋆⁻), and the first step is the derived cell of §8 that says that transport commutes with base change along h. Over ⋆ an entry → goes between multimaps, and an entry ≡ between multimaps, arrows, or cells ≡. So transport of El is needed along arrows and cells ≡ only. A directed cell of dimension k ≥ 2 over ⋆ is refused. It is written as an arrow with the further input ⟦Dᵏ⁻¹⟧ after S⃗ (before S⃗ at ▷, with its two ends exchanged) and entries ≡ for its boundary. Without this condition the kernel is inconsistent (`notes/directed-cells-over-the-sort.md` §2). An entry → or ≡ over ⋆ between multimaps, and every cell over it, stands in the gap after S⃗, or before S⃗ at ▷. In any other gap it is refused. An entry → there is written as an operation with the further input ⟦D¹⟧ in that gap, over a family over the source with this input, and with entries ≡ for its two ends. The same condition holds for the cells of a cone that lie in ⋆. The family El, with all its lift data, is **one** entry of the signature. Each cell o with its inverse data is one entry too. An initial part of a signature never cuts such an entry, with the one exception at (mor) in Def 11. An entry may use part of the data, for example the lift map of El in one of its sources. The total object E of El stands for ⊤ ↓ X at ⋆⁺ and for X ↓ ⊤ at ⋆⁻, up to ≡, and may be written for it in a source. In Hom_⋆ and ∫_F G at ⋆⁻ the cells go in the other direction, r : G → F and b : a ; G → ⊤. The map of total objects that is the first part of a cell between families ends in a covariant expression, as every entry does: W_v at ⋆⁺ and W_u at ⋆⁻ for a cell from u to v. This is a premise of the entry, and in a last signature it always holds. Inside a Ψ over Core(Z) the carriers around Ψ count as fixed for it. No entry of a signature ends in the total object E of the same signature. A last signature nested in it may have entries that end in E, as it may with ⊤ ↓ X. So E and the pullback S ×_X E along a map S → X are covariant expressions, and may be the target of C in (con) at (mor);
- the two forms of terms of ⋆ of §8: t ; G and U(Ψ) → Core(Z). A term of ⋆ of any other form is refused. In t ; G with G over Γ, it is a premise that G : Fib(N) holds, with all its data and with the variance and side of the base. The same premise stands wherever a family over Γ is used. In U(Ψ) → Core(Z), Ψ is a signature in the objects over Core(Z), as the three clauses *Places*, *Sources* and *Entries* of §8 say. A place holds K × Core(Z), the total object of a term of ⋆ over Core(Z), or a carrier of Ψ. Every source is a fibre product of these over Core(Z), possibly followed by a disk, or an expression of §6 formed over Core(Z). Every operation is declared over the projection of its source, and every cell lies over the identity of that projection. No entry compares the projection with another map. A map w : S → Core(Z) over Γ, displayed in the entry, is a projection of its source S too. No fibration data are asked for w, and none are read. Then Z is over Γ as well, no morphism moves w, and w is a family over the groupoid Core(Z) up to ≡. A w that mentions an entry, of Ψ or around it, is refused here. In the same way a fibre product S ×_N E, with N, E and E → N over Γ, reads only E and its map to N, not the lifts. This is a condition on the signature and is checked by its judgment. In particular "constantly X" for a carrier X is refused. A carrier has at most one base. Only the carrier of a first Ψ may lie over ⋆ in addition to Core(Z), with p : X → Core(Z) and El : (X ▸ ⋆). Its entries are then declared over a pair. Such a Ψ is a first signature over Γ for all rules, (form), (lift) and (mor) included, since they give the total object of U(Ψ). A carrier over an object that is not a Core(Z), and over ⋆ too, is refused. A universe inside a value is an example;
- ⋆ is never a source, and no entry of a last signature ends in ⋆.

**Def 15. Structures and morphisms (§6).** A structure of Δ. The type of each component h_X and h_e of a morphism, by recursion on the length of Δ. The expressions S(1) and S(h) and the morphism 1_σ. S(h) is h_X at a carrier X, is left out if S is recorded as over Γ, and is (nat) over the recorded initial part otherwise. Over ⋆ a morphism has at El an equivalence El_σ ≡ h_X ; El_τ over σ_X, components at the cells o as at entries between total objects, and none at lifts and inverse data. For a value w = U(Ψ), W(h) is w[σ] ≡ S(h) ; w[τ], given by (nat), followed by the projection. A cell r between families is a map m of total objects, from W_u to W_v at ⋆⁺, and a cell q that says that it lies over S⃗. Both have a component of the general form, as two entries between total objects: (W_u(1) ; m_σ)⟨h⟩ ≡ W_u(h) ; m_τ and (W_u(1) ◃ q_σ)⟨h⟩ ≡ W_u(h) ◃ q_τ. At ⋆⁻ u and v are exchanged. The two parts of a cell ≡ between such cells have the same form, with cells in place of m and q. The ends of such a cell may be any terms over the earlier entries, and no component at an end is used. The details are in `notes/rules-typed-at-every-signature.md` §4. No part of this reads the body of a term in Δ.

**Def 16. The rules (form) and (lift) (§6),** for every signature of Def 13 and 14, including the two cases *inputs beside the carrier*:
- (arrow), for every j ≥ 0, with X⃗ and Y⃗ of any length, the displayed type ∂ᵢ, the cells e₀, e₁, eᵢ and the move mv, which is one coherence at every j. At j ≥ 1 its type is ∂ᵢ(s, t; a′, b′) over (S⃗, T, the sphere s, t, c, a, b, e : a → b, a′, k : c[a] ≡ a′, b′, l : c[b] ≡ b′), and it moves c[e];
- the residuals A\C and C/A on lists W₁, …, Wₙ, n ≥ 0.

Each conclusion that is a structure or a morphism is one term for each carrier and each entry.

### A.5 Defined notions and operation symbols

**Def 17. Object data (§§6, 9).** `grpd_k` for every k ≥ 1 and `trunc n` for every n ≥ −2, as data on an object and as entries at a carrier of a first signature, with the relative (vertical) form of `grpd_k` over a base and the relative form of `trunc n` of §9. Pseudo cells, mix(P|Q), and the labels `inv`, `ps`, `mix` as the abbreviations of §6. Neither `grpd_k` nor `trunc n` is allowed at a carrier of a last signature.

**Def 18. Fibrations (§7).** χ(a), "a is cocartesian", T E, Fib(X), lifts of a cell, maps of fibrations; in the cocartesian and the cartesian form and at both sides ◁ and ▷.

**Def 19. Core, image and lifting (§8).** Core(Y), |W|, "X is full over B" (the entries d, e with o_d, o_e), Img(g), Q, [Q, X], Cube, S, Lifts, gap, Im. In e, the cell κ compares r ▹ p with h ◃ g after one explicit move along associativity, and the source E is a structure over X, B and p only.

**Def 20. Operation symbols (§§6, 8, 10).** (prod) in its two cases, (img), (fill), and opaque definitions. Inv(–) has two components. So (prod) gives four symbols, two for each case, and (img) and (fill) give two each. An opaque definition has an arity, a type, and a body that is checked once and is not a single variable. No rule reads the body.

**Def 21. Terms named in the rules.** The rules refer to certain terms by name: identities and composites in every gap, whiskerings, the moves mv, ∂ᵢ, the squares □, the map can, projections and comparison maps in (prod), pullback of a family with its Fib data, and the canonical maps in §§7–8. Each is one explicit definition, used wherever the sheet names it.

**Def 22. The instances (§6).** The table *Instances*, lim_Θ and colim_Θ, and the example universe of §8, as definitions. They are used to state theorems and to test the encoding.

### A.6 Two operations on syntax

**Def 23. The dual D.** D keeps object variables, the types (X⃗ ▸ Z) and ≡ between objects, the order of inputs, and gaps. It exchanges the ends of every other type: D(t →_A u) = Du →_{DA} Dt, and the same with ≡. On terms it commutes with substitution, D(t[σ]) = (Dt)[Dσ], and it sends μΔ to μ(DΔ) and ∀Δ to ∀(DΔ), up to the choices that Thm 15 describes. It exchanges the two variances of ⋆ and keeps its side, D(⋆ᵛ) = ⋆⁻ᵛ, and it exchanges the cocartesian and the cartesian form of Fib. It is defined on the whole kernel.

**Def 24. The mirror M.** M reverses the list of inputs of every multimap, sends gap g of n inputs to gap n − g, and exchanges A\C with C/A and the side ◁ with ▷. It keeps objects, maps and ≡ between objects. Count the dimension of a cell inside its target object: an arrow between multimaps has dimension 1, a cell between such arrows dimension 2, and so on. M exchanges the two ends of a type t → u or t ≡ u whose elements are cells of even dimension, and keeps the order of the ends if the dimension is odd. It is defined on the whole kernel and commutes with substitution.

*Test.* M sends the interchanger of Def 6 for the last gap to the one for the first gap.

---

## Part B: metatheory

Here Γ, t, A, σ range over all raw expressions, and ⊢ is derivability in the full kernel of Part A, with an arbitrary checked list of opaque definitions.

**Thm 1. Renaming and weakening.** All judgments are preserved by well-typed renamings. For ⊢ps and ⊢ct, which are properties of a whole context, a renaming here is a bijection between the entries of the two contexts that preserves types. (Weakening does not preserve them: two objects with nothing between them are not a pasting context.)

**Thm 2. Laws of substitution.** A[1] = A, A[σ][τ] = A[σ ∘ τ], and the same for terms and substitutions, as syntactic identities on well-scoped expressions.

**Thm 3. Substitution.** If Δ ⊢ σ : Γ and Γ ⊢ J, then Δ ⊢ J[σ], for J one of: A is a type, t : A, t is a multimap, τ is a substitution, E ▷ δ, "Σ is a first signature", "Σ is a last signature". (⊢ps and ⊢ct are properties of a context by itself and are not substituted into.)

**Thm 4. Presupposition.** If Γ ⊢ t : A then Γ ⊢ and Γ ⊢ A. The parts of a derivable judgment are derivable, and every expression displayed in a typed term is typed in its own context.

**Thm 5. Uniqueness of types.** If Γ ⊢ t : A and Γ ⊢ t : B then A = B.

**Thm 6. Every rule is well typed at every instance.** For every rule and every instance whose premises hold, the type in the conclusion is a type. In particular, for **every** signature Δ over Γ, first or last:
1. (form) and (lift) have well-formed types at every carrier and entry;
2. the type of h_e is a type, for every entry e and all structures σ, τ;
3. 1_σ is a morphism σ → σ, and τ and the lifts [τ] give points of the contexts at (lift);
4. Γ ⊢ E ▷ δ implies that Γ, E is a context and δ a point of it, in all three forms;
5. the type ∂ᵢ and the moves of (arrow) are well formed for every j, X⃗, Y⃗;
6. the arities and types of (prod), (img) and (fill) are well formed.

*For:* without it a rule might be unusable at some signatures, and examples do not reveal this. It includes operations and cells with several sources, nested signatures, X.N, and carriers over ⋆.

**Thm 7. Contraction does not depend on choices.** Let Θ be a context. If Θ ⊢ct Θ₀ by κ and Θ ⊢ct Θ₀′ by κ′, then Θ₀ and Θ₀′ have the same entries, in the same order if they are globular, and κ and κ′ agree at each. For each contraction Θ ⊢ct Θ₀ by κ, κ is a typed substitution Θ₀ → Θ. If Θ has no entry of type ≡, then Θ ⊢ct Θ₀ holds iff Θ₀ is a pasting context with the entries of Θ.

**Thm 8. 𝔉(Δ) is free.** A *map* 𝔉(Θ) → 𝔉(Δ) sends objects to objects, maps to maps with the corresponding inputs and output, and each piece to the piece at the image, by functors of strict ω-categories. It preserves identities (the single edges) and commutes with plugging S into an input of S′. Plugging is defined on a cell of 𝔉(S)_g and a cell of 𝔉(S′)_{g′} if one of the two is a 0-cell, or if the two groups of shapes are neighbours in the word of the composite tree. Two groups of shapes are neighbours if no input of the composite tree stands between them. A vertex whose 0-cell is fixed and which stands in the gap of the composite is inserted as a tensor factor of degree 0. In the second case plugging is the map from the Gray tensor of the two pieces to the piece of the composite that is given by the tensor of complexes, in the order of the word. A *Θ-diagram* in 𝔉(Δ) is a choice, for each entry of Θ in turn, of an object, map or cell of 𝔉(Δ) of the type that the earlier choices give, in the same gap. For pasting contexts Θ and Δ, globular or planar, every Θ-diagram in 𝔉(Δ) extends to exactly one map. Here "exactly one" means that two such maps agree at every cell. So values (Def 7) are defined, and ⟦t[σ]⟧ is the image of ⟦t⟧ under ⟦σ⟧.

**Thm 9. Terms have values.** If t is an operation-free term over an operation-free context Θ with Θ ⊢ct Θ₀, and t : A, then ⟦t[κ]⟧ is a cell of 𝔉(Θ₀) with the boundary that A[κ] names.

**Thm 10. Named cases and refusals of SC.**
1. If ⟦t⟧ = ⟦u⟧, then SC(Δ, t → u) holds with the identity as its cell. If ⟦t⟧ = ∂⁻τ_Δ and ⟦u⟧ = ∂⁺τ_Δ, then it holds with the cell τ_Δ.
2. For α, β as in the orientation test of Def 6, no operation-free term has the type of the reverse interchanger, in either gap.

**Thm 11. SC is decidable:** a program on pasting contexts and types, with a proof that it returns true iff SC holds.

**Thm 12. Checking is decidable.** There is one program for each judgment, total on raw input, that returns true iff the judgment is derivable, and one that computes the type of a term if it has one. The programs run inside Rocq on the test set of Part H.
*For:* the claim of §1 that every judgment is decidable. The program is the reference for every other implementation.

**Thm 13. Opaque definitions add no power.** Replacing every opaque symbol by its body, for a checked list of definitions, sends derivable judgments to derivable judgments. So a judgment that mentions no opaque symbol is derivable with definitions iff it is derivable without them.

**Thm 14. The kernel is one theory.** Thms 1–13 are proved for the one kernel that has all rules together, and not for separate fragments.

**Thm 15. The dual D preserves derivability.** There is a function D as in Def 23, on the whole kernel, such that:
1. Γ ⊢ t : A implies DΓ ⊢ Dt : DA, and the same for contexts, types and substitutions;
2. D(t[σ]) = (Dt)[Dσ] literally;
3. at each former, Dt is either the same former at the dual data, or an explicitly written term. The second case is needed where the ends of a cell of type ≡ are exchanged ((eqv), (con-β), lift cells, components of morphisms, the cells o_d and o_r), and at ⟦D¹⟧, whose two points are exchanged: at (arrow), and at the definitions and operation symbols that contain ⟦D¹⟧. It may also use the dual order of a pasting context.

It is not required that DDt = t.
*For:* a statement in Part E that is dual to one proved needs no second proof.

**Thm 16. The mirror M preserves derivability.** The same as Thm 15 for M and the whole kernel. The explicitly written terms are needed at the places named in Thm 15.3, since M also exchanges ends, at (arrow), where the free arrow stands on the other side of the gap of the cell, and where §8 refers to a definition that has a side.
In Thms 15 and 16 the list of opaque definitions is replaced by its image.
*For:* every result proved at the side ◁ holds at ▷. Thms 23 and 30, and everything their proofs use, are proved without Thm 16.

**Sources.** Thm 6: `notes/rules-typed-at-every-signature.md`. Thms 1–5, 7, 11–14: `notes/decidability-new-kernel.md`, `notes/opaque-definitions.md` §4, `notes/contraction-without-display.md`, `notes/three-simplifications.md` §1. Thms 8–10: `notes/lax-sc-completeness.md`, `notes/pseudo-vs-gray.md`, `notes/one-pasting-rule.md`, `notes/three-simplifications.md` §§1.2–1.5. Thm 15: `notes/kernel-soundness.md` §S.3, `notes/duality-over-the-sort.md` §3 with its reading, `notes/reviews/self-duality-check-2026-12-23.md`, `notes/reviews/self-duality-new-rules-check-2026-12-23.md`. Thm 16: `notes/kernel-soundness.md` §S.6 with its review, `notes/reviews/coherence-rule-mirror-check-2026-12-23.md`. (This review uses the dual X^op, which exchanges the ends in the other dimensions. Def 24 has the convention to use.)

---

## Part C: soundness in ω-categories

### C.1 The model

**C** is the ∞-category of (∞,ω)-categories in the inductive sense: the limit of the (∞,n)-categories along the cores, as in Loubaton, arXiv:2307.11931. A cell in it is invertible iff it is so at a finite level. ⊗ is the Gray tensor product of Campion, arXiv:2311.00205. It is not required to construct C in Rocq. C enters as a record `StandardModel`, whose fields are the facts in C.2 and nothing else. Soundness is a theorem about every inhabitant of that record.

**Diagram shapes.** Soundness at single points is not enough. (con) at (mor) gives a cell at every morphism h : σ → τ from a cell at the identity of σ. That is sound because every term over a signature is natural, also a term with an unknown body. So terms are interpreted at diagrams of every *shape*. A shape is an object J = Λᵐ × 𝔼ⁿ of the category □ (`notes/theorem-r-proof.md` §1), with Λ the span (e⁻ ← r → e⁺) and 𝔼 the contractible groupoid with two objects. The maps of □ are generated by end faces and projections. C^(J) is the ∞-category of J-diagrams in C whose naturality squares are invertible. The one-point shape gives C itself.

### C.2 What may be assumed

The record has the three groups of fields below. **A field is admissible only if it passes all three tests:**
1. it states one fact of the tables, no stronger than its source or, in group 3, than the wording here;
2. it does not mention the kernel's syntax: no contexts, terms, signatures, derivations or interpretation function;
3. it is not the meaning of a kernel rule. No field may say that structures of a signature have an initial or terminal object, that a space of extensions from the point is contractible, that a term or family is natural, or that a map in the conclusion of (prod), (img) or (fill) is an equivalence. The two facts closest to this line are P2 (completeness) and P6 (products), and they are to be stated exactly as below.

**Group 1: data.** A presentation of the ∞-category C, its mapping spaces, limits and colimits; ⊗ with its unit; the globes Dᵏ with their boundaries; the free objects on Steiner complexes; and the ∞-categories C^(J), with restriction along the maps of □.

**Group 2: published facts.**

| | Fact | Source |
|---|---|---|
| P1 | C is presentable and cartesian closed | Loubaton 2307.11931; Goldthorpe 2307.00442 |
| P2 | C is complete: an invertible cell between two cells or two objects is the same as a path between them. Invertibility of a cell is tested at a finite level | Loubaton 2307.11931 |
| P3 | ⊗ is associative and unital, its unit is the point, it preserves colimits in each variable, and on strongly loop-free Steiner complexes it is the strict Gray tensor | Campion 2311.00205, Thm A, Cors. 3.5, 3.15, 4.6 |
| P4 | The tensor of complexes with strongly loop-free unital bases has such a basis, the pairs of basis elements, and ν of such a complex is free on its atoms | Steiner, *Omega-categories and chain complexes*, 2004 |
| P5 | Globular pasting shapes are free on their cells in C and gaunt | Loubaton 2307.11931; Campion 2311.00205 |
| P6 | For A, W in C, the comparison A ⊗ W → A × W is the localization at the cells x ⊗ y with x a cell of A and y a cell of W, both of positive dimension | Campion, *Cubes are dense*, 2209.09376; derivation `notes/conjectures/gray-vs-cartesian.md`, (C1′) |
| P7 | A map in C is an equivalence iff it is essentially surjective and fully faithful, iff it induces equivalences on spaces of k-cells for every k | Loubaton 2307.11931 |
| P8 | The groupoids in C are the spaces. Their inclusion has a left and a right adjoint. Whitehead's theorem holds for spaces | Loubaton 2307.11931; HTT |
| P9 | Straightening: small cocartesian fibrations over X are the maps from X to a classifying object V. Lax cells F → G between maps X → V, in the gap after X, are the maps of total objects F → G over X. All this is natural in X, by pullback of one universal family. For cartesian fibrations the same holds with its own classifying object, and a cell F → G is a map of total objects G → F. At the side ▷ the cells stand in the gap before X | Loubaton, *Categorical theory of (∞,ω)-categories*, 2406.05425, Thm 4.1.4.2, Prop. 4.1.3.28, Cor. 4.1.3.30; Gepner–Heine 2608.02592 |
| P10 | Pullback along a cocartesian fibration preserves colimits, and the same for cartesian ones | Loubaton 2406.05425, Thm 3.2.3.15, Prop. 3.2.5.9 |
| P11 | Accessible ∞-categories are closed under limits along accessible functors, and under inserters and equifiers of accessible functors. An accessible ∞-category with small limits has an initial object. One with small colimits has a terminal object | Lurie, HTT §§5.4–5.5; Nguyen–Raptis–Schrade 1803.01664, Prop. 2.3.2, with `notes/accessible-with-limits.md` for the initial object. For ∞-categories, inserters and equifiers are pullbacks of functor categories, so HTT 5.4.4.3 and 5.4.6.6 cover them |
| P12 | In a presentable ∞-category a small set of maps generates a factorization system | HTT Prop. 5.5.5.7 |
| P13 | The dualities: X° reverses all cells of positive dimension and (A ⊗ B)° ≃ A° ⊗ B°. X^co reverses the cells of even dimension and (A ⊗ B)^co ≃ B^co ⊗ A^co, both on Steiner complexes | Ara–Maltsiniotis 1607.00668, Prop. A.20; Loubaton 2203.11845 |
| P14 | Sizes. For every finite d there is a d-good cardinal above any given one. 0-good means inaccessible, and (d+1)-good means inaccessible and a limit of d-good cardinals | an axiom of the metatheory, used only for signatures over ⋆: `notes/reviews/structures-over-the-sort-strength-reading-2026-12-27.md` §3 |

**Group 3: two facts about the presentation of C.** Our notes prove them. No publication states them in this form.

| | Fact | Argument |
|---|---|---|
| O1 | *Cells as elements of sets.* For each shape J there are: a set of objects; for all objects X₁, …, Xₙ, Z and each gap g, sets of multimaps and of k-cells in gap g, with source and target functions; and for parallel cells, or two objects, a set of paths. Each of these sets, over a fixed boundary, is the set of points of a Kan complex that presents the corresponding mapping space of C^(J). The k-cells in gap g present the maps X₁ ⊗ … ⊗ X_g ⊗ Dᵏ ⊗ X_{g+1} ⊗ … ⊗ Xₙ → Z | `notes/multimap-presentation.md`, Corollary 3, with its reading `notes/reviews/multimap-presentation-reading-2026-12-28.md`. The model category to use is 𝓜_pl of §3 there, on a site of planar trees. Theorem 4 there gives strict substitution for coherences |
| O2 | *Diagrams.* J ↦ C^(J) is functorial on □, with C^(J×K) ≃ (C^(J))^(K), and restriction acts strictly on the sets of O1. The map from data over J to data over the proper end faces of J is a Kan fibration. C^(J) is presentable. Colimits, ⊗ and finite limits in it are computed at each vertex, and the value of A\C at a vertex j is the limit of A_k\C_{k′} over the arrows k → k′ of j/J, that is, over the twisted arrow category Tw(j/J). The same holds for C/A. A map in C^(J) is an equivalence iff it is one at each vertex. Restriction along an end face has a right adjoint, and restriction along a projection has both adjoints. Evaluation C^(𝔼) → C is an equivalence | `notes/multimap-presentation.md`, Theorem 5, for the first two sentences; for the rest `notes/diagram-models.md` §§3–6, with its reading `notes/reviews/diagram-models-independent-reading-2026-12-28.md`; `notes/theorem-r-proof.md` §1 |

For O1 and O2 a complete written proof has to be delivered with the library, at the level of a research paper and checked by a reader who did not write it, or they are proved in Rocq. This is the only place where a written proof counts.

### C.3 The interpretation

The statement has to fix what each former means. "The kernel has a model" is worthless by itself, since the model with one object and one cell of each type satisfies every rule. The interpretation is a function ⟦–⟧ on raw syntax at every shape J, and it satisfies:

| Syntax | Meaning at a point of the context |
|---|---|
| Γ | the set of tuples of values, one for each entry, of the types given |
| ⋆, (X⃗ ▸ Z), t →_A u in gap g, t ≡ u | an object; a map X₁ ⊗ … ⊗ Xₙ → Z; a cell in gap g with these ends, by O1; a path from t to u |
| a family (S⃗ ▸ ⋆) | the data Fib of §7 over S₁ ⊗ … ⊗ Sₙ, that is, by S5 of C.5, a fibration of the variance and side of the family |
| coh_{Θ,A}[σ] | S3 gives a diagram ρ of Θ₀, chosen by S1, with a path from κ ∘ ρ to σ. The value is the image under ρ of the one cell of 𝔉(Θ₀) that SC gives, moved along this path to the type A[σ]. If Θ has no entries of type ≡, ρ is σ |
| con_{E,C}(p)[e] | a value of C at e, as follows. At (≡) and (lift), a value chosen from the contractible space of values with a path to p over the path from δ to e. At (mor), the target of the cocartesian lift, starting at p, of the arrow h from (σ, 1_σ) to (τ, h), in the left fibration of values of C (S8). conβ is the path to p at δ |
| eqv, eqv° | the path that corresponds to the equivalence t, and the cell that joins its arrow to t |
| U_X(μΔ), υ, [σ] | an initial object of the ∞-category of ⟦Δ⟧-structures and strong morphisms, its structure, and the morphism to σ. Its carriers may lie over an object or over ⋆ |
| U_X(∀Δ), υ, [σ] | the same with a terminal object |
| [p, q, r] at (arrow), [σ] at a residual | the cell given by the two ends and the cell between them; the curried map |
| (prod), (img), (fill) | the inverse data of the map that each names, read in C |
| opaque definitions | the value of the body |

*Strong* means that the squares at all operations are invertible. ⟦Δ⟧-structures and their ∞-category are defined semantically, by recursion on the signature (Def 1).

### C.4 The theorem

> **Thm S (soundness).** For every `StandardModel` there is an interpretation ⟦–⟧ with the meanings of C.3 at every shape J of □, for the full kernel of Part A with any checked list of opaque definitions, such that:
> 1. *(typing)* if Γ ⊢ t : A and x is a point of ⟦Γ⟧ at J, then ⟦t⟧(x) is defined and is an element of ⟦A⟧(x). The same holds for contexts, types, substitutions and Γ ⊢ E ▷ δ;
> 2. *(substitution)* ⟦t[σ]⟧(x) = ⟦t⟧(⟦σ⟧(x)), as an equality of elements, and the same for types and substitutions;
> 3. *(naturality)* ⟦t⟧ commutes, as an equality of elements, with restriction along every map of □.

> **Corollary S′ (consistency).** Assuming a `StandardModel`:
> 1. there is no closed term ⊤ → μ(X);
> 2. over (x : ⋆, y : ⋆, f : y → x) there is no term x → y;
> 3. over (x, y : ⋆, f, g : x → y, α : f → g), for either gap of α, there is no term g → f;
> 4. over α : f → f′, β : g → g′ across an object, in the last gap, there is no term (α ▹ g) ; (f′ ◃ β) → (f ◃ β) ; (α ▹ g′). In the first gap there is none in the other direction.

The corollary is about all terms of the kernel, not only operation-free ones. It also shows that the hypotheses are not satisfied by a trivial model.

### C.5 What has to be proved on the way

None of these may be an assumption, in the record or elsewhere. Each is proved at every shape J.

| | To be proved | From |
|---|---|---|
| S1 | *Strict sections.* A family of contractible solution spaces over the data at all shapes, stable under faces and projections, has a section that commutes strictly with both. This turns "exists up to contractible choice" into a function on elements | O1, O2; `notes/theorem-r-proof.md` §§1–3 |
| S2 | *Diagrams.* Diagrams of a pasting context Δ, globular or a planar tree, in C^(J) are the maps out of 𝔉(Δ), so each cell of 𝔉(Δ) has an image in every diagram. This gives (coh) without cells ≡ | P3–P5; `notes/pseudo-vs-gray.md` Thm 2; `notes/one-pasting-rule.md` |
| S3 | *Contraction.* If Θ ⊢ct Θ₀ by κ, then restriction along κ is an equivalence between spaces of diagrams. (con) at (≡): the space of pairs (y, c : u ≡ y) is contractible. (eqv): two one-sided inverses give an equivalence, and having them is a property, in every gap | P2; `notes/kernel-soundness.md` §S.2 |
| S4 | *Size and form of structures.* For every first signature the ∞-category of structures is accessible, with limits computed on carriers. For every last one it is accessible, with colimits computed on carriers. This includes nested signatures, X.N in both directions and gaps, cells of every dimension, and carriers over an object. So the initial and terminal structures exist, and (form), (lift) and (con) at (lift) hold | P1, P3, P10, P11; `notes/reviews/section-6-and-last-structures-check-2026-12-23.md` §4, `notes/reviews/first-and-last-comparison-check-2026-12-23.md`, `notes/extension-by-comma.md`, `notes/contraction-unit-metatheory.md` |
| S5 | *Families.* The data Fib(X) on a map p : E → X form a contractible space if p is a cocartesian fibration, and an empty one otherwise. The cartesian form and the side ▷ likewise | P7, P9, P13; `notes/fib-by-a-cocartesian-arrow.md` |
| S6 | *Structures over ⋆,* for the signatures that Def 14 allows. A small full part of ⋆ closed under the values of the entries exists. The first structure over it is initial among all structures, whatever their size. This covers carriers full over ⋆ and universes, and signatures whose carriers have different variances, with one classifying object for each variance and side. It holds when the objects over Γ vary along J | S4, S5, P9, P14; `notes/structures-over-the-sort.md` §4, `notes/structures-over-the-sort-canonicity.md` §3; `notes/duality-over-the-sort.md` §4; for cells of dimension ≥ 2 `notes/reviews/cells-over-the-sort-soundness-recheck-2026-12-28.md` with its reading |
| S7 | *Morphisms mean what they should.* The syntactic data of a morphism of Def 15 correspond exactly to strong morphisms of structures, for every signature | Thm S at shorter signatures; `notes/morphisms-by-contraction.md` |
| S8 | *(con) at (mor).* For C as in Def 11, the values of C form a left fibration over the structures under σ, in which 1_σ is initial | S7, O2; `notes/contraction-nat-metatheory.md`, `notes/reviews/morphisms-by-contraction-soundness-2026-12-23.md` |
| S9 | *(arrow).* For every j, a map out of Dʲ ⊗ D¹ is the same as its values at the two ends and at the cell between them, relative to the boundary of Dʲ. *Residuals:* currying on lists | P3, P4; `notes/conjectures/answered/free-arrow-proof-2026-12-23.md`, `notes/theorem-r-proof.md` S.3 and §4.12 (a) |
| S10 | *(prod).* The first structures in (prod) are the point and the localization of A ⊗ B, so the two maps are equivalences | S4, P3, P6 |
| S11 | *(img).* Core(L) means the space of objects of L, and Img(g) the full subobject on the objects in the image of g. For a monic g₀ out of a groupoid, that subobject has exactly the given objects | S4, P7, P8, P12; `notes/kernel-soundness.md` §S.2 |
| S12 | *(fill).* Cube(X) means the groupoid of cubes of all dimensions in X. A map that lifts every cube with a sphere of lifts is an equivalence | P7, P8; `notes/reviews/whitehead-by-coinduction-reading-2026-12-23.md` |
| S13 | *The side ▷ and the first gap,* by transport along co, or directly | P13; `notes/kernel-soundness.md` §S.6 |

**Meaning of the defined notions.** The following are also required, since a reader interprets kernel theorems through them:

> **Thm S″ (adequacy).** In every `StandardModel`: Core(Y) means the largest groupoid with a map to Y that is monic; Img(g) the full subobject on the image; Fib(X), for each variance and side, the fibrations over X of this variance and side; `grpd_k` the property that all cells of dimension ≥ k are invertible; `trunc n` the property that the map δ_n of §9 is an equivalence, that is: for n ≥ 0, every cell of dimension > n is invertible and the space of cells between two parallel cells of dimension n is empty or contractible; for n = −1, C is empty or the point; for n = −2, C is the point; and the instances of §6 (products, pullbacks, commas, Hom, residuals, tensors, coproducts, pushouts, free objects, ℕ) the constructions of C with these names.

---

## Part D: canonicity

**Def 25. Free shapes.** Let Θ be a globular pasting context. T_Θ is the planar tree with one output Y, one vertex without inputs, and Θ at that vertex: each point of Θ is a multimap ( ▸ Y). ⟦Θ⟧ is the free object on Θ (§6, *Diagrams as inputs*), and e_Θ : T_Θ → ⟦Θ⟧ is the closed substitution that sends Y to ⟦Θ⟧ and each entry to its component of υ.

> **Thm K (canonicity).** Assuming a `StandardModel`, let Θ be a globular pasting context, and let w, w′ be operation-free terms over T_Θ of the same type, where this type is ( ▸ Y) or a type of cells → of any dimension over it.
> 1. Every closed term ( ▸ ⟦Θ⟧) is joined by a closed cell of type ≡ to e_Θ(v) for an entry v : ( ▸ Y) of T_Θ.
> 2. Every closed term w[e_Θ] → w′[e_Θ] is joined by a closed cell of type ≡ to v[e_Θ] for an operation-free term v : w → w′ over T_Θ.
> 3. If there is a closed term c : w[e_Θ] ≡ w′[e_Θ], then ⟦w⟧ = ⟦w′⟧, and c is joined by a closed cell of type ≡ to the coherence w ≡ w′ at e_Θ.
> 4. Every closed term ⊤ → ℕ is joined by a closed cell of type ≡ to a numeral z ; s ; … ; s.

> **Corollary K′ (conservativity).** With w, w′ as above, there is a closed term w[e_Θ] → w′[e_Θ] in the kernel iff there is an operation-free term w → w′ over T_Θ.

"Closed term" ranges over the full kernel, with opaque definitions. Thm 13 reduces that case to terms without them.

**Method and sources.** The proof glues the model C with the closed syntax: Gl is the comma ∞-category C ↓ G, where G sends an object of the syntax to its closed points and cells. Thm S has to hold in Gl in a relative form, in which the syntactic component of a term is the term itself. The arguments are in `notes/canonicity-new-kernel-assembled.md`, `notes/canonicity-one-coherence-rule.md`, `notes/canonicity-descent-and-image.md`, `notes/structures-over-the-sort-canonicity.md` §§4–5, `notes/three-simplifications.md` §5, `notes/theorem-r-proof.md` §S.6, `notes/syn-pair-algebraic-gluing.md`, `notes/kernel-soundness.md` §62, and `notes/multimap-presentation.md` §7 for the gluing over lists of inputs. Any other proof of the theorem is equally acceptable. No assumption beyond `StandardModel` is allowed. A verified evaluation program is not required.

*Not claimed, and false:* that G preserves last structures. A closed point of a coinductive object need not have a finite normal form.

---

## Part E: derived results

These are theorems about derivability in the kernel, so they need neither the model nor Part C. "There is a term of type A over Γ" means a term given by a Rocq function of the parameters, with a typing proof that covers all values of the parameters. The maps and objects that a statement names are fixed terms (Def 21). A statement that some other map of the same type exists does not count. A *property* is a telescope P over Γ such that for two elements of it there are terms of type ≡ that join them entry by entry, each moved along the earlier ones.

Statements about fibrations are required in the cocartesian and the cartesian form and at both sides, Thm 27.1 included. Thm 15 transfers a statement from one variance to the other, and Thm 16 from one side to the other. The image of a term named in Def 21 is joined by a cell of type ≡, or by a canonical equivalence, to the term that the dual statement names. This comparison is part of the transfer.

**Thm 17. Calculus of ≡.** In every gap and dimension, and between objects: inverses, composites, whiskerings and their laws, as terms. |c| is invertible. Inv(t) is a property, and it holds iff t has the inverse data of (eqv). If t ≡ t′ and t is invertible, so is t′. (§11, *Closure*: (DES), (DES-inv), (COMP), (S-conj).)

**Thm 18. (OP-inv) and pseudo cells.** A coherence of type a → b, between objects, multimaps or cells, is invertible if every generator in its cell is sent to an invertible cell. An invertible cell t with hd(t) ≥ 1 is pseudo.

**Thm 19. The data are properties:** `grpd_k` for k ≥ 1, `trunc n` for n ≥ −2, and Fib(X) at a fixed map p : E → X. If C has `grpd_k`, every cell into C of dimension ≥ k is invertible.

**Thm 20. Contraction with later entries.** (ind-Φ) of §11: (con) at (≡) with any telescope of later entries over y and c, in every gap, and the cell that relates the result at the point to the given term.

**Thm 21. Uniqueness for universal structures (§11).** Two morphisms υ → σ (first), or σ → υ (last), are joined at every carrier and entry, and so on at every level. Morphisms compose, 1_σ is a unit, and [σ] ; h ≡ [τ] for h : σ → τ, with the dual for last structures.

**Thm 22. Naturality and determination (§11).** nat_c(h) for every term c over a signature whose type is a type of multimaps, or of cells between them, with covariant expressions as sources and target. Two terms of a type C as in (con) at (mor) that agree at 1_σ agree at every h.

**Thm 23. Shapes as inputs (§11).** (shape) for every k ≥ 0. (tensor) for all n ≥ 1 and all globular Θ₁, …, Θₙ. The description of cells on the other side of I. Structures in multimaps, for diagrams ⟦Θ⟧ as inputs.

**Thm 24. Cells into limits (§11).** (lift→) and (unit→) for every cone (Δ₀, r) whose last entry r is a cell (→ or ≡) of dimension j ≥ 1 with the carrier itself as source. (higher) for every cone and every k ≥ 1, for directed cells and for ≡. If r has fixed inputs beside its carrier, or starts from X.N, arrows into the limit are the case k = 1 of (higher), and no separate statement is required.

**Thm 25. Fibrations (§11).** Transport and its lifting property (tr), (tr-lift), (tr-cc). Fib data are stable under base change along every map f : Y → X, and the map f*E → E is then a map of fibrations over f. They are stable under composition. The free fibration T Y with (DJ-sec_L) and (DJ-uni_L). Every map into a groupoid is a fibration.

**Thm 26. Sources N ×_P X.** (ext) of §11, for fibrations N → P of both variances and at both sides.

**Thm 27. Descent (§§7, 11).** 2 and 3 are for the bases B ⊔_A C (at ≡), and A ⊗ I, or I ⊗ A at ▷ (at →):
1. (lift) into ⋆, for every first signature with all sources over Γ whose cells are of the kinds allowed over ⋆ (Def 14): gluing of families, with the restrictions and transport stated in §7, and uniqueness up to ≡. For ⋆⁻ the cell h : F₀ → F₁ is a map of total objects F₁ → F₀;
2. (universal): for every family F over the base, the canonical map G_∼(t) → E is invertible. No other fibration data are assumed;
3. (effective), and (effective⁻).

**Thm 28. The core (§§8, 11).** (core-grpd): can : X ⊗ ⟦D¹⟧ → X × ⟦D¹⟧ is invertible iff X has `grpd_1`. Core(Y) is a groupoid, ι is monic, and every map from a groupoid to Y factors through ι, uniquely up to ≡.

**Thm 29. Full image (§8).** The entries (d, o_d, e, o_e) are a property, and they exist iff [⟦D¹⟧, X] → H is invertible, for an object B and for B = ⋆. Img(g) → L is fully faithful. The map G → Core(Img(ι ∘ g₀)) is invertible under the premise of (img). (E′): a fully faithful map with a section over the core is invertible. (gen): Img(ι_B) → B is invertible.

**Thm 30. Equivalences on cubes and cells (§11).** (cubes) from (fill). Whitehead's theorem in this form: if f : X → Y is a map of groupoids and Inv(Im(gap(f)) → Lifts(f)), with gap, Lifts and Im as in Def 19, then Inv(f). In words: if every sphere in a fibre of f, of every dimension, merely has a filling, then f is invertible. (This replaces the wording of §11 with homotopy groups, which the sheet does not define. The passage from homotopy groups to this form is not required.) (cells), in both gaps, and (ff-side).

**Thm 31. Products of n factors.** For every n ≥ 0, the tensor A₁ ⊗ … ⊗ Aₙ with its mixed cells inverted at every cut is the product.

**Why these.** §§7–8 rely on Thms 25–30 for the meaning of their definitions and for the shape of the rules (img) and (fill). Thm 16 uses 23 and 30. The others are what these proofs use. §11 of the sheet has more. The rest is mathematics done inside the kernel, and it is **not required**: k-cores for k ≥ 2, (DESC) and (DESC-maps) for general spans, the Grothendieck construction, homs of suspensions, loop spaces of the circle, h-level closure rules, lax functors, and the constructions of `spec/` chs. 5–9.

**Sources.** §11 gives the note for each. The main ones are `notes/morphisms-by-contraction.md` (21, 22), `notes/conjectures/answered/free-arrow-proof-2026-12-23.md` and `notes/tensor-as-lift.md` (23), `notes/arrows-into-limits-as-shapes.md` and `notes/higher-from-lemma-u.md` (24), `notes/fibrations-from-cells.md`, `notes/descent-from-algebras.md` §2 and `notes/fib-by-a-cocartesian-arrow.md` (25), `notes/extension-by-comma.md` (26), `notes/structures-over-a-base.md` §§2, 7, `notes/universality-from-last-structures.md`, `notes/descent-is-effectivity.md` (27, 29), `notes/signature-places.md` §3 and `notes/groupoid-on-the-left.md` (28), `notes/whitehead-and-cells.md` and `notes/cubes-in-place-of-disks.md` (30), `notes/what-could-still-go.md` §3a (31).

---

## Part F: known gaps in the paper proofs

| | Gap | Concerns |
|---|---|---|
| F1 | No single paper proof covers all rules in one text. `notes/kernel-soundness.md` §S.2 and `notes/theorem-r-proof.md` §S.3 have one row for each rule, and each row points to the note with the argument | Thm S |
| F2 | P6 and P10 are used in a slightly different form than the source has: the localization is derived from the density of cubes, and the pullback theorem is stated for marked slices. P13 passes from Steiner complexes to C by density | P6, P10, P13 |
| F3 | Later entries (Thm 20) were proved in the earlier Rocq code (G.4) for one orientation of c, with later entries in the last gap. Other gaps have not been written out | Thm 20 |
| F4 | The decidability argument is for the sheet of 2026-12-23. The condition "exactly one cell" needs a finite search in some cases (`notes/three-simplifications.md` §1.5), and its cost is unknown. The test for terms of ⋆ is described in `notes/structures-over-a-base.md` §4 | Thms 11, 12 |
| F5 | Duality D: the images of the components of morphisms, (con), lift cells, (arrow), and the symbols (prod), (img) and (fill) are not written out in general. The argument is rule by rule and does not give these terms | Thm 15 |
| F6 | Canonicity: (arrow) for j ≥ 1 and structures over ⋆ were added after the main proof was read, and their arguments are relative to it. The proof uses a finite list of overlapping cases that was checked by a script (`scripts/lemma-p/critical_pairs.py`), and it needs a proof in Rocq. Signatures with carriers at both sides are not treated separately | Thm K |
| F7 | The proof of Thm 6 is written for cocartesian families at ◁. For the other three bases the clauses have to be read with the cells reversed or in the other gap. The recursion for ∂ᵢ is taken from `spec/05-derived-constructions.md` §5.3.1 and not proved again | Thm 6 |

---

## Part G: the existing Rocq code

`rocq/` has about 11,400 lines for Rocq 9.3.1 with standard library 9.2.0, pinned in `rocq/cattexp.opam`. It is axiom-free. The default build takes about 15 seconds. `rocq/README.md` explains the layout and the build.

**In short.** The kernel is defined, in `rocq/Kernel/` (about 1,780 lines), with every rule of §§1–10 in one table. Of its theorems only uniqueness of types (Thm 5) is proved. There is no soundness or canonicity proof. The team may keep this code or start again. What counts is Parts A–E and the standards of Part H.

### G.1 The definitions of Part A in the current kernel

`notes/rocq-kernel-against-sheet.md` compares the kernel with the sheet rule by rule and gives the file and the name for each rule.

| Def | Where, in `rocq/Kernel/` | State |
|---|---|---|
| 1, 2 | `Syntax.v` | written |
| 3, 4 | `Syntax.v`, `Rules.v` (`rule_tm`, `rule`, `derivable`) | written |
| 5–8 | `Coherence.v` (`globular`, `planar`, `pasting`, `the_cell`, `SC`) | in part, see G.2 |
| 9–12 | `Coherence.v` (`ct`), `Rules.v` (`contracts_to`, cases `coh`, `con`, `conb`, `inv`), `Places.v` (`natural`) | written |
| 13 | `Syntax.v` (`sg`, `entry`), `Places.v` | written, without the notations, see G.2 |
| 14 | `Syntax.v` (`value`, `family`), `Places.v` (`star_term`, `lies_over`, `sliced`), `Rules.v` (`families_ok`) | written, with the differences in G.2 |
| 15, 16 | `Morphisms.v`, `Structures.v`, `SelfPull.v`, `Cones.v`, `Rules.v` | written |
| 17 | `Notions.v` (`grpd`, `grpd_over`, `trunc`, `trunc_over`, `pseudo`) | in part, see G.2 |
| 18 | `Limits.v`, section `Fib`; `Notions.v` (`fib_map`) | written |
| 19 | `Core.v`, `Operations.v`, `Notions.v` (`free_groupoid_sg`) | "full over" is written over an object only |
| 20 | `Operations.v`, `Rules.v` (`symbol`, `opaque`, `definitions_ok`) | written |
| 21 | `Named.v`, `Limits.v`, `Operations.v` | in part, see G.2 |
| 22 | `Notions.v`, `Tests/` | in part, see G.2 |
| 23, 24, 25 | | missing |

### G.2 What differs from Part A, or is missing

This list was made by reading. It is no proof that nothing else differs.

1. **Defs 5 and 6.** The input word w(T) and the total cell τ_T are not defined. Neither are the complexes λΘ, their tensor and ν(K) as objects. The code has chains of generators instead: a cell between given ends is a list of generators z with ∂z = b − a. That these are the cells of ν(K) has to be proved with Thms 8–10.
2. **Def 13.** `lim` targets and tensor sources have no translation into entries. A first entry must end in a carrier.
3. **Def 11, C at (mor).** The code checks the type of each entry by itself. So a map W → W′ between the total objects of terms of ⋆ is accepted without the cell that says that it lies over S⃗. This adds no strength, by the proof of Lemma F in `notes/morphisms-by-contraction.md` §8a, which applies to such maps as it stands.
4. **Def 14, cones in ⋆.** A cell ≡ between two cells F ≡ G is written between their maps, since inverse data are a property. The sign of a cell between two terms U(Ψ) is read as ⋆⁺, so at ⋆⁻ it is written with its ends exchanged.
5. **Def 14, sources over ⋆.** An entry over ⋆ has one source S. A list S₁, …, Sₙ is written as S₁ ⊗ … ⊗ Sₙ. Part A allows the list.
6. **Def 14, terms of ⋆.** There is a third form, `itself N F`, for t ; F with t the identity of N. Its total object is that of F and not a pullback.
7. **Def 14, values U(Ψ).** "Is a fibre product over Core(Z)" is a relation `lies_over` on expressions, which accepts a fixed list of forms and compares projections by syntactic equality. The team has to show that it accepts every form that Def 14 allows, or extend it.
8. **Def 17.** The relative form of `grpd_k` for p : S → T is stated by k-cells a of S with a cell u ▹ p ≡ v ▹ p that is a ▹ p, in place of a pullback. As entries of a signature, `grpd_k` exists for a carrier without a base only, and `trunc n` not at all. mix(P|Q) is written for two inputs only, and *pseudo* for cells in the first gap only. The labels `inv` and `ps` are missing.
9. **Def 19.** "X is full over ⋆" is missing.
10. **Def 20.** The second symbol of (prod) at two factors states its equation for the composite with the universal multimap of A ⊗ B, and not for the two projections. By (unit) this is the same up to ≡.
11. **Def 21.** Pullback of a family gives the total object and its map, without the rest of the Fib data. The comparison of lifts and the canonical map of descent (§7) are missing.
12. **Def 22.** lim_Θ and colim_Θ are missing. ⟦Θ⟧ is right only for contexts Θ in which the ends of cells are variables. The example universe has El, one point and function objects. It has no sums and is not full.
13. **Data in the syntax.** The entries over ⋆ carry the number of their parts, which is constant in every signature that a rule accepts. This has no effect on what is derivable. It has to be removed if Def 1 is read strictly.

Where the current code and Part A differ, Part A is the requirement. A different but equivalent form is acceptable only with a proof of the equivalence in the library, or if Part A leaves the choice open.

### G.3 Other files in the current tree

| Files | What they are | At completion |
|---|---|---|
| `rocq/Checker/` | a program that decides the side conditions and runs the table. It is **not proved correct**, and only the tests use it. It is not the decision procedure of Thm 12 | proved correct and complete, or replaced |
| `rocq/Tests/` | tests of accepted and refused terms, among them many of the list in H.6. `Tests/run.sh` runs them in about one minute | extended to H.6, behind `make tests` |
| `rocq/FreeStructure/` | theorems on the strict ω-categories of globular pasting contexts: the complex of a context, chains, tensors, values of terms, and duality. They cover much of the globular case of Thms 8–11. They use a syntax of their own (`FreeStructure/Syntax.v`), which still has invertibility marks that the sheet does not have | moved to the kernel's syntax, or removed (H.4) |
| `rocq/Facts/` | uniqueness of types (Thm 5), and two single results | Thm 5 kept. The other two are used by no item here, so they are removed |

### G.4 Earlier code that a proof can follow

An earlier development, about 98,000 lines, was removed on 2026-12-28. Its last commit is `ead440351`, and `git show ead440351:rocq/Core/Typing.v` shows a file. It is about an earlier form of the kernel, so its theorems do not count for Parts B–E. The methods carry over.

| Files at `ead440351`, in `rocq/` | Use |
|---|---|
| `Core/Typing.v`, `Core/Subst.v` | substitution, presupposition and uniqueness of types for *any* table of rules. A rule is a function from a name and closed data to its premises, arity and result. Adding a rule needs no new proof (Thms 1–5) |
| `Core/CheckerComplete.v`, `Core/RuleDecidable.v`, `Core/KernelDecidable.v` | the checker is correct and total for any table with a decreasing rank (Thm 12) |
| `Core/ContractRun.v`, `Core/ContractOrder.v`, `Core/ContractComplete.v`, `Core/KernelContraction.v` | contraction does not depend on the order (Thm 7) |
| `Core/Definitions.v`, `Core/Registry.v` | unfolding of opaque definitions (Thm 13) |
| `Core/MorphismTyped.v`, `Core/RowsTyped.v`, `Core/RowsTypedData.v` | Thm 6 for signatures without lists of sources and without carriers over ⋆. The method (induction on the signature) is right, and `notes/rules-typed-at-every-signature.md` extends it to all signatures |
| `Core/InductionEvery.v`, `Core/LaterEntries.v`, `Core/ContractLater.v`, `Core/ArrowProperty.v`, `Core/PropertyEvery.v`, `Core/SameArrow.v` | much of Thms 17 and 20 |
| `Core/FibData.v`, `Core/FullOver.v`, `Core/Image.v`, `Core/CoreCan.v`, `Core/FillFormers.v`, `Core/FillGap.v`, `Core/ImageSource.v`, `Core/ImgRows.v`, `Core/FillRows.v`, `Core/FillCubes.v`, `Core/Universal.v`, `Core/CocartesianEquiv.v`, `Core/TransportBaseChange.v` | constructions of §§7–8, and parts of Thms 25, 27 and 30 |

Some unfinished work is in the history and may also be copied from. The last commit is on the branch `claude/project-thread-nqvw83`, the others are in the history of `main`.

| Commit | Content |
|---|---|
| `f46ad8177` | "exactly one cell" as the side condition, with a certificate that finds it. Not everything compiles |
| `966bf5604` | `Core/Model.v`: interpretation at points for any table, with one obligation for each rule. It is a template for J = one point only, which is not enough for Thm S |
| `2a0fc6ae3` | steps of Thm 6 for carriers over ⋆ |
| `b0994fa69` | directed cells with a list of sources |
| `e28070261` | base change of fibrations (Thm 25), against an earlier version of the kernel |

### G.5 Lessons

- Test cases at chosen signatures missed three defects that a general proof found. A first version whose cells did not record their gap was unsound: it typed the interchanger in both directions.
- Four side conditions of the current kernel were too weak in its first versions, and each made the rules inconsistent: a family over Γ was not required to be a fibration, a signature could contain a part of El, a value U(Ψ) was not required to lie over Core(Z), and the value of an entry r : u ≡ v over ⋆ was not required to be invertible. Readers found them, not the tests. The refused tests of H.6 contain all of them.
- In (arrow), the type of κᵢ was no type when I was not the last input, because one named term had its cells in the wrong gap. The tests had checked that a term has the type that is asked for, and not that this type is a type. Thm 6 excludes such errors.
- Checking large closed terms by computation took from minutes to hours. Lemmas in a small generic context, instantiated by typed substitution, are fast.
- For Part E a tactic that finds the coherence between two composites of the same cells is worth having first, since associativity and units are not definitional.
- Each construction needs its lemmas on renaming, substitution, duality and typing together.

---

## Part H: standards

1. **No gaps.** No `Admitted`, `admit`, `Axiom`, `Parameter`, `Conjecture`, unproved section hypothesis, disabled guard or universe check, or trusted plugin.
2. **Axioms.** Parts A, B and E use none. Parts C and D may use functional and propositional extensionality, proof irrelevance or uniqueness of identity proofs, excluded middle and indefinite description, from Rocq's standard library, and the record `StandardModel` as an explicit hypothesis of the theorem. A published Rocq library is allowed if `Print Assumptions` shows nothing else.
3. **General theorems.** Each theorem is proved for all parameters that its statement names. A finite table of cases checked by computation is not a proof of a statement with infinitely many instances. Computation is fine in a proof by reflection whose checker is proved correct.
4. **One kernel.** There is one definition of the syntax and one of the judgments. All theorems are about it. There is no second version, compatibility layer, superseded file or unused rule.
5. **No examples in the library.** The default build has definitions and theorems only, and no library file imports a test.
6. **Tests.** A separate target `make tests` runs the checker of Thm 12 on terms and signatures. *Accepted:* every row of the table *Instances* in §6, streams, the universe of §8, Img, Core, (prod), (img), (fill), the interchangers of cells at two inputs of a map with three inputs, (nat) at an entry with source T ×_E T along the lift map of El, for a carrier over ⋆, (lift) at m for X over ⋆, Y : ⋆ and m : (Y, Y ▸ Y), the component of a morphism at the entry `fun` of the universe, the signature (T full over ⋆⁻; a : ⊤ → T over ⊤; c : Core(T) → T over x ↦ El_x ⊗ I), a signature with one carrier over ⋆⁺ and one over ⋆⁻, a cell entry in a middle gap between multimaps with three sources, one over Γ and two with carriers, unfolding of o(x, y) := x ; 1_X in the signature (X; a, b : ⊤ → X; e : F → X) with F := ∀(W; r : ! ; o(a, b) ≡ ! ; a), (arrow) at j = 0, 1, 2 with I as the first, a middle and the last input, where the type of every part has to be a type, (lift) and (con) at (lift) for ⊤ ↓ X with X over ⋆⁺ and for X ↓ ⊤ with X over ⋆⁻. *Refused:* the reverse interchangers; a coherence f ; g → f′ ; g′ over two horizontally composable 2-cells; a last entry with source X ⊗ X; a first entry p : X → A outside a base declaration; a first entry with a coinductive target; (con) at (mor) with target B\A, and with C := (const ∅ ≡ const ⊤) over Core(Z), for a carrier Z and ∅ the empty object, where only the source is at fault; c : p → q for p, q : x ≡ y; `trunc n` or `grpd_k` at a last carrier; "constantly X" as a value over ⋆; the signature (X over ⋆; x : ⊤ → X over ⟦D¹⟧; y : ⊤ → X over ⟦D¹⟧ ⊗ ⟦D¹⟧; s, t : x → y over the two ends; r : s → t over the universal multimap (⟦D¹⟧, ⟦D¹⟧ ▸ ⟦D¹⟧ ⊗ ⟦D¹⟧)), because r is a directed 2-cell over ⋆; d : S → X over (E, p) for a map p : E → S without Fib data; (con) at (mor) over a part of the entry El, such as E, p and α without the rest; (con) at (mor) for the signature (X : ⋆; c : ⊤ → Core(X)), which is neither first nor last, at C := (w ≡ w) with w = U(Ψ) → Core(X), for Ψ = (W over Core(X); k : ⊤ → W over c) and for Ψ = (W; p : W → Core(X); r : p ≡ ! ; c), where the same with k and r left out is accepted; an entry d : S → E into the total object of El; over the circle S¹ with loop ℓ and its identity family G, the signature (X over ⋆; a : S¹ → X over 1 ; G; r : a → a over 1_G; s : r ≡ 1_a over (θ, c)), where θ : 1_G ≡ 1_G is ℓ at every point and c is the cell that belongs to the value 1 in place of θ, while the same signature with 1 in place of θ is accepted; a carrier over an object and over ⋆ at once outside a value U(Ψ); the signature (X over ⋆; a : ⊤ → X over ⊤; b : ⊤ → X over ⊤ ⊔ ⊤; r : a ≡ b over a map ⊤ → ⊤ ⊔ ⊤), while the same signature with r : a → b is accepted; a coherence f → f′ in the gap 0 over α : f → f′ in the gap 1; an opaque definition whose body is a variable.
7. **Build.** Fast builds are a requirement of the project, and slow files are defects.
   - No proof in the library rests on evaluating a large closed term. `vm_compute` and `native_compute` occur only in tests and in proofs by reflection (H.3) that stay within the limits below.
<<<<<<< Updated upstream
   - All times are wall times of a clean build with `make -j4` on 4 cores and 16 GB of memory, without the pinned published libraries. Parts A and B have a 5-minute build guideline. Report aggregate overruns as advisories. Keep the existing file organization when an aggregate overrun is the only concern. Parts C and D together take at most 2 minutes more, and Part E at most 2 minutes more. Each of the three is a target of its own, and the default target builds all three.
   - In these targets no file takes more than 10 seconds, and no single command (a definition, a tactic step or a `Qed`) more than 2 seconds. `make timing` prints both, and fails if a limit is exceeded.
=======
   - All times are wall times of a clean build with `make -j4` on 4 cores and 16 GB of memory, without the pinned published libraries. Parts A and B have a guideline of 5 minutes. A longer build is a reason to look for the cause, not a failure, and files are not to be restructured only to meet it. Parts C and D together take at most 2 minutes more, and Part E at most 2 minutes more. Each of the three is a target of its own, and the default target builds all three.
   - In these targets no file takes more than 10 seconds, and no single command (a definition, a tactic step or a `Qed`) more than 2 seconds. `make timing` prints both, and fails if a limit is exceeded. For the guideline of Parts A and B it prints the total and does not fail.
>>>>>>> Stashed changes
   - `make tests` takes at most 2 minutes more.
   - The Rocq version and all libraries are pinned.

   *Why these limits are attainable.* General lemmas about an inductive syntax are checked in milliseconds. The current definitions of the whole kernel, with the files of Part G, build in about 15 seconds. An earlier development became slow, up to an hour, through tables of examples, computed closed terms, and case analysis over large tables of rules. This document rules out the first two, and the third is avoided by general lemmas about all rules.
8. **Readable statements.** One file, `Statements.v`, states every theorem of Parts B–E as a definition of type `Prop` or `Type`, under its number in this document. It imports definitions only. Each definition of Part A has a comment with its number and the section of the sheet. Each field of `StandardModel` has its label (P1–P14, O1, O2) and its source.

---

## Part I: how completion is checked

The formalization is complete when all of the following hold for one commit.

1. A clean checkout builds within the limits of H.7, and the tests pass. The guideline for Parts A and B is not a limit.
2. A file `Audit.v` checks, for each statement T of `Statements.v`, that a proof of exactly T exists, and runs `Print Assumptions` on it. The output has only what H.2 allows. `rocqchk` accepts the compiled library.
3. A search of the sources finds none of the words excluded by H.1.
4. Two reviewers who did not write the code compare, independently:
   - every definition of Part A with the sheet, clause by clause, looking for a missing case, an extra premise and an extra rule;
   - `Statements.v` with Parts B–E;
   - every field of `StandardModel` with its source, and with the three tests of C.2;
   - the meanings in C.3 with the definition of ⟦–⟧ in Rocq.
5. The written proofs of O1 and O2 are in the repository with a reader's report, unless O1 and O2 are proved in Rocq.
6. A table in the repository gives the file and name of each Def and Thm of this document.
7. Nothing is left of code that no definition or theorem of this document uses. `rocq/FreeStructure/` in particular is about the kernel's own syntax, or is gone.

A definition or theorem that is present in a restricted form counts as missing.

---

## Part J: order of dependence

This is the order in which the items use each other. It is not a plan of work.

```
Def 1–4  syntax, judgments
  ├─ Def 5–8  pasting contexts, 𝔉, values, SC ── Thm 8–11
  ├─ Def 9–12  contraction, (coh), (con), (eqv) ── Thm 7
  └─ Def 13–22  signatures, structures, operation symbols
        │
        ├─ Thm 1–5 ── Thm 6 ── Thm 12, 13, 14
        │              │
        │              ├─ Thm 17–24 ── Thm 25–27 ── Thm 28 ── Thm 29–31
        │              └─ Def 23–24, Thm 23, 30 ── Thm 15, 16
        │
        └─ StandardModel (P1–P14, O1, O2)
              S1–S3 ── S4 ── S5 ── S6
              S7, S8 use Thm S at shorter signatures, in one induction
              S9–S13
                 └─ Thm S ─┬─ Corollary S′, Thm S″
                           └─ Def 25, Thm K   (in the notes' proof also Thm 15, 16)
```

- Def 14 uses Def 18 and the pullback of a family (Def 21), and Def 18 uses the last structures of Def 16. These definitions are mutually recursive on the size of the signature. A universe inside a value of another universe is an example.
- Def 7, 9 and 10 are mutually recursive as well, since a coherence may contain coherences over smaller contexts.
- Thm S uses Thms 1–9 and 13, and nothing from Part E. So Part C and Part E can be done independently.
- Thm K uses Thm S and Thms 9–11 and 13. The proof in the notes also uses Thms 15 and 16, for carriers over ⋆⁻ and at ▷, and through them part of Part E. A proof that treats the four bases directly does not need them.
