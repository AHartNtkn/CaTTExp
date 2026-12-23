# Chapter 3. Invertible cells

The lax core makes every interchanger across objects directed. Pseudo transformations, groupoids and equivalences need invertible cells. So beside the arrow type t → u there is a type **t ≡ u** of invertible cells from t to u.

There is one rule for them, and it is the coherence rule of chapter 1. In CaTT, a coherence is a term over a pasting context. Here the context may also contain invertible cells. An invertible cell c : u ≡ y says that y is another name for u. So replace y by u and c by an identity. If the coherence rule accepts what is left, it accepts the original.

- With no invertible cells in the context, this is CaTT's rule.
- With only invertible cells, it is Brunerie's rule for weak ω-groupoids.

One operation, (eqv), turns an arrow with an inverse into an invertible cell. Everything else in this chapter is defined or derived.

**Why the type is there.** Every universal property is stated with it: a limit, a free object or a function object has comparison cells, and they are invertible. So are the cells that say two things are the same. That is the wanted result. (Chapter 0, §0.7. The older reason, that no finite context of arrows presents an invertible cell, is true but is no reason to add a rule.)

## 3.1 Notation

- For a term t whose iterated 0-source and 0-target are objects a and b, **hd(t) := dim t − 1** is its dimension in the hom 𝒦(a, b).
- U(Γ) = Θ₁ ⊗ … ⊗ Θₙ is the unfolding of chapter 2, §2.5. A generator of U(Γ) is g = x₁ ⊗ … ⊗ xₙ with xᵢ a cell of Θᵢ of dimension dᵢ. It is **mixed** if at least two dᵢ ≥ 1.
- For a substitution γ out of Γ, the **Gray cell** g[γ] is the operation-case coherence over ΣD^{d₁} ∨ … ∨ ΣD^{dₙ} with its canonical ∂⁻ → ∂⁺ type, substituted by (x₁[γ], …, xₙ[γ]). For one positive factor it is a whiskering; for a mixed g it is an interchanger.
- "Before" means earlier in execution order: in g, xᵢ is before xⱼ when i < j.

## 3.2 The type of invertible cells

```
A, B ::= ⋆ | t →_A u | t ≡_B u           For →, A is ⋆ or an arrow type.
                                         For ≡, B is any type of cells, or t and u are parallel multimaps.
```

### Contraction

Let Δ be a context, and let c : u ≡_B y or c : y ≡_B u be an entry of it, where y is a variable and u does not mention y. **Contracting** c removes y and c from Δ, and puts u for y and refl_u for c in the later entries. A set C of cells of Δ is contracted by doing this for each of them, one after the other, in any order. If both ends of a cell are variables, the one declared later is removed, unless it is itself a cell of C that has not been contracted yet; then the other one is. The result is a substitution κ and the context Γ₀ of the variables that are left, listed in the order of Δ, each after the variables that its type needs. κ is then always a substitution from Γ₀ to Δ.

*The order does not matter.* Contracting c solves the equations u = y and c = refl_u, and κ is the most general solution of the equations for all cells of C. So if one order succeeds, every order does, with the same result (`notes/reviews/contraction-and-descent-terms-check-2026-12-23.md` §§A1, A3).

**Contracting to a pasting context.** Θ ⊢ct Θ₀ holds if some contraction of Θ leaves no cell of type ≡, and the variables that are left can be listed as a pasting context Θ₀. This is a judgment on Θ, like ⊢ps:
- *Θ₀ and κ are determined by Θ.* Different contractions are possible, since a cell can also be removed as the end of a cell one dimension higher, but they give the same result. The reason is that a pasting context has no symmetry: its order can be read off the sources and targets (Rocq, `contraction_unique` in `rocq/Core/ContractOrder.v`, for globular Θ₀; `notes/reviews/planar-rigidity-2026-12-23.md` for planar trees).
- *It is decided without search.* Contract a cell of the highest dimension among those that are left, whichever, until none is left. If any contraction succeeds, this one does. Without "of the highest dimension" that is false (`notes/contraction-without-display.md` §3).
- For Θ without cells of type ≡ it is ⊢ps.

*Example.* Take f, f′ : x → y, c : f ≡ f′ and g : y → z. Contracting c gives f : x → y and g : y → z.

*Example (objects in a planar context).* In a planar context (chapter 8, §8.1) the cell may be an equivalence c : x ≡ y between objects, with y an edge of the tree. Contracting it puts x for y in every later entry, including the input lists and outputs of multimap types. Take x, z, y, c : x ≡ y, w, f : (y, w ▸ z). Contracting c, removing y, gives x, z, w, f : (x, w ▸ z). This is the contraction that the cylinder of a tree context uses (T_r, T_{r′}, e_x : x_r ≡ x_{r′} contracts to T).

A loop c : x ≡ x cannot be contracted, since both ends are the same variable.

### The rule

Call Θ, with a type A₀ of cells over it, a **pattern** if
1. Θ ⊢ct Θ₀, where Θ₀ is a globular pasting context (chapter 1, §1.3) or a planar tree (chapter 8, §8.1);
2. the types in Θ and A₀ are built from variables and from coherences whose own contexts and types are patterns;
3. A₀, after contraction, satisfies the side condition SC of chapter 1 over Θ₀ (for a tree, the side condition of chapter 8, §8.1, which is chapter 2's when every vertex has one input). If A₀ is a type t ≡ u, it has to be the coherence case.

Over a pattern there is a coherence coh_{Θ, A₀}[σ] : A₀[σ] for each σ : Θ. This is the case (coh) of the rule below.

So the term is CaTT's, and nothing about the contraction is written in it. *Example.* In (x, z, f : x → z, y, c : y ≡ x) one may remove y, which leaves x, z, f, or remove x, which leaves y, z, f once y is moved to the front. Both are the context of one arrow.

*Example.* From the context above, f ; g ≡ f′ ; g. After contraction it says f ; g ≡ f ; g, which is in the coherence case. So whiskering takes invertible cells to invertible cells.

**Types with other formers.** The type of a coherence in CaTT contains only variables and coherences. Moving a cell along c : a ≡ b needs more, since its type may contain any former of the kernel. So the rule asks for the pattern only after the contraction, up to a substitution:
```
(coh′)   Δ contracts along the set C to Γ₀ by κ,   Δ ⊢ A a type of cells,
         (Θ, A₀) a pattern,   Γ₀ ⊢ ρ : Θ,   A[κ] = A₀[ρ],   Γ ⊢ σ : Δ     ⟹  coh_{Δ, A; C; Θ, A₀, ρ}[σ] : A[σ]
(coh-β)  the same premises,   Γ ⊢ γ : Γ₀                                  ⟹  a cell  coh_{Δ, A; C; Θ, A₀, ρ}[κ][γ] ≡ coh_{Θ, A₀}[ρ][γ]
```
Here A[κ] and A₀[ρ] are the same expression, so both sides of (coh-β) have the same type. (coh-β) says that the new term is the pattern's term when the contracted cells are identities. (coh) is the case Δ = Θ, A = A₀, with C empty and ρ the identity. So there is one coherence rule. Cells of type ≡ that are not in C stay in Γ₀, where they are treated like any other entry. C has to be written: to move a cell d : p ≡ q along c, with q a variable, contract c and not d. If d were contracted too, (coh-β) would say nothing about d. Nor is there a best choice. Over x, c₁ : x ≡ g ; 1, c₂ : x ≡ 1 ; g, with x and g arrows, only one of the two cells can be contracted, and each choice accepts a type that the other refuses, the transport along that cell (§A2 of the same check).

*Example.* Let L(y) be an object built from y by any formers, and c : x ≡ y. The type L(x) ≡ L(y) contracts to L(x) ≡ L(x). That is z ≡ z with z := L(x). So L(x) ≡ L(y) has a term, and at y := x, c := refl it is joined to refl.

**Why (coh-β) is there.** Take a loop w : x ≡ x and a cell c : x ≡ y. Contracting c shows that x ≡ y has a term. Without (coh-β) that term could be c, or w · c, and no rule would say which. So a circle would have closed loops that are not joined to any power of its generator (`notes/canonicity-one-coherence-rule.md` §1). At a pattern no such cell is needed, since there it is itself a coherence.

### Definitions
```
refl_a   :=  the coherence x ≡ x over one generic cell x : B, at a : B
|c|      :=  the coherence x → y over (x, y, c : x ≡ y)
Inv(t)   :=  (c : a ≡ b,  d : |c| ≡ t)                                    for t : a → b
```
|c| is the arrow that underlies c. An element of Inv(t) says that t is invertible. It is two entries, not one.

### The operation (eqv)
```
(eqv)    t : a → b,   s, s′ : b → a,   l : s ; t ≡ 1_b,   r : t ; s′ ≡ 1_a      ⟹  eqv(t; s, s′; l, r) : a ≡ b
                                                                                   eqv°(t; s, s′; l, r) : |eqv(t; s, s′; l, r)| ≡ t
```
An arrow with an inverse on each side comes from an invertible cell. a and b are objects, arrows, or parallel multimaps, with t in any gap (chapter 8, §8.1). A user who has proved that t is an equivalence can then use it wherever an invertible cell is asked for. The rule is an assumption. It does not follow from (coh), because contraction starts from a cell of type ≡ and never from an arrow. l and r have type ≡. With arrows in their place, every adjunction would be an equivalence.

### Conditions

- **The value of a term in SC.** SC compares terms in the free device 𝔉(Θ₀). There a term of type t ≡ u has the value of the identity on t, and so has its arrow |c|. A coherence over a context with cells of type ≡ has the value of the coherence over the contracted context.
- **Multimaps.** In chapter 8 the contexts are planar, and Θ₀ is a planar pasting context, a planar tree with the side condition of kernel-summary §8. For cells in a gap between the inputs, one more kind of Θ₀ is accepted: the cells of a single multimap, all in one gap g, with A₀ in the same gap. This gives the identity of a multimap and |c| in every gap.
- **Where cells of type ≡ may occur.** In contexts, in patterns, and as entries of signatures and cones (chapter 9, §9.3), between parallel maps or cells. A signature has no entry S ≡ T between objects, since that would give A ≡ B for all A and B. A **label** in the text is an abbreviation for such entries.
- **Terms of (coh′)** outside the case (coh) are not allowed inside a pattern. In a signature they may occur, and may mention a sort: the cell that moves them along a morphism is a case of (nat) (chapter 9, §9.3).
- **No infinite towers.** No rule concludes a cell of type ≡ from a certificate or from infinitely many cells. This is also a condition on rules added later. It is why the kernel is sound in the inductive model as well as in the coinductive one (§3.10).

**Decidability.** A term displays Δ, A, C, Θ, A₀ and ρ, and in the case (coh) only Θ and A₀. The checker contracts Δ along C and Θ from the highest dimension down, compares two expressions, and decides SC. It searches for nothing, and nothing computes.

**What is refused.** These have no term, as they should:

| Type | Reason |
|---|---|
| y → x from an arrow f : x → y | SC fails |
| x ≡ y from an arrow f : x → y | SC fails |
| c ≡ refl for a loop c : x ≡ x | nothing to contract |
| c ≡ d for c, d : x ≡ y | after contracting c, d is a loop |
| the reverse interchanger of two directed cells | its sides have different values in 𝔉 |

**The duality.** Cells of type ≡ are reversed with the arrows of their dimension: where D reverses t → u, D(t ≡ u) := (Du ≡ Dt), and otherwise D(t ≡ u) := (Dt ≡ Du). So D(|c|) is |Dc|. D of a coherence is the coherence over the dual context and type. D(eqv(t; …)) is eqv(Dt; …), with the images of the inverse data, replaced by their inverses where D has reversed them. So D is an involution up to a cell of type ≡ (`notes/kernel-soundness.md` S.3).

**How invertibility is written in this spec.** "t is `inv`" means that an element of Inv(t) is given. An entry (x : a → b)^{inv} of a context stands for three entries: x : a → b, c : a ≡ b, d : |c| ≡ x. A substitution into such an entry supplies a term t and an element of Inv(t). A cell written t ≅ u is one of type t ≡ u, or its arrow, whichever the place asks for.

### Objects with data

There are two standard kinds of data on an object. Each is a telescope of ordinary entries, and the notation (C : ⋆)^{…} stands for it.
- `(C : ⋆)^{grpd_k}` (k ≥ 1) is `C : ⋆, c : u_k ≡ v_k, d : |c| ≡ ev_k`, that is Inv(ev_k), where ev_k : u_k → v_k is the universal k-cell of C. *An equivalent form,* used in the lemmas below, is a pair s_C : C_kC → C_{k−1}C, ε_C : d_C ∘ s_C ≡ 1_{C_kC}. From c, put s_C := u_k and contract c. From s_C, ev_k is degenerate, so it is |c| for some c. Here C_jC := [⟦Dʲ⟧, C] is the lax cotensor, and d_C := C(σ_k) : C_{k−1}C → C_kC sends a cell to its degenerate cell, with σ_k : Dᵏ → Dᵏ⁻¹ the collapse. At k = 1 it reads s_C : [⟦D¹⟧, C] → C (`notes/grpd-k-cotensor.md` §§1, 9). It says that every cell of hom-dimension ≥ k into C is invertible.
- `⋆^{≤n}` (`trunc n`, n ≥ −2) is the datum that the map δ_n, from n-cells to parallel pairs of (n+1)-cells, is invertible (chapter 9, §9.1). It gives the `grpd_{max(n+1,1)}` datum and a filler.

*In a signature* the same entries are used, over the sort (chapter 9, §9.3).

- **Property.** The `grpd_k` datum exists exactly when C ∈ Cat_{k−1}, and any two data for C are joined (`notes/grpd-datum.md` §5, sketch; `notes/object-mark-certificates.md`).
- **Data for constructed objects** are given by library definitions, one per former: (T-lim), (T-hom), (T-hom⁻), (T-exp), (T-unit), (O-init), the shape case and (GRPD-intro) (`notes/grpd-datum.md` §4, `notes/grpd-k-cotensor.md` §§3–7, 9). So are the passages between them: grpd_k to grpd_{k′} for k ≤ k′, trunc n to trunc n′ for n ≤ n′, and trunc n to grpd_k. The elaborator writes these terms, and the kernel checks them. (T-coprod), (T-init), (T-hom-pt) over the core, and (O-init-g) and (O-colim) at k = 1 are theorems of descent (chapter 9, §9.1).
- **As one cell.** Where a single invertible cell has to express it, "C is `grpd_k`" is Inv(κ_C) (Lemma U (c) of `notes/grpd-k-cotensor.md` §2). For `trunc n` see chapter 6, §6.8.

## 3.3 What is derived

Each line of the first table is one coherence. The context is given, and the type after contraction shows why it is accepted.

| Statement | Context | After contraction | Old name |
|---|---|---|---|
| the inverse c⁻¹ : y ≡ x | x, y, c : x ≡ y | x ≡ x | (DES) |
| the composite c · d : x ≡ z | x, y, c, z, d : y ≡ z | x ≡ x | |
| c⁻¹ · c ≡ refl, and c · c⁻¹ ≡ refl | x, y, c | both sides are cells over a point | λ, ρ |
| \|c · d\| ≡ \|c\| ; \|d\| | x, y, c, z, d | 1 ≡ 1 ; 1 | (OP-inv) |
| f ; g ≡ f′ ; g | f, f′, c : f ≡ f′, g | f ; g ≡ f ; g | (OP-inv), whiskering |
| the interchanger of c with a directed β, as a cell of type ≡ | c : f ≡ f′, β : g → g′ | f ▷ β on both sides, up to units | (INV-fac) |
| a coherence of the coherence case, as a cell of type ≡ | a pasting context | itself | (COH-inv) |
| t ≡ t′ and Inv(t) give Inv(t′) | x, y, c, t, d : \|c\| ≡ t, t′, q : t ≡ t′ | x ≡ x, and 1 ≡ 1 | (S-conj) |

More generally, let t be a coherence of the operation case over a pasting context, with cells of type ≡ among its top cells. If all top cells are of type ≡, contraction gives an identity, so t comes from a cell of type ≡.

**Induction.** Moving structure along an invertible cell is a theorem, for every type of cells.

> **Proposition 3.3.1.** Let Γ, y : B, c : a ≡_B y ⊢ A be a type of cells, with any formers in it, and d : A[a, refl_a]. There are terms
> ind(A; d) : A over Γ, y, c, and comp(A; d) : ind(A; d)[a, refl_a] ≡ d.

*Proof.* Contract c in the context (Γ, d, y, c). The type A becomes A[a, refl_a], which is the type of d. The type of a generic cell, over that cell and its boundary, is a pattern. So (coh′) applies, with ρ sending the generic cell to d. By (coh-β), ind(A; d)[a, refl_a] is the coherence "x has the type of x" at d, that is, the composite of the single cell d. This is ≡ d by one more coherence. ∎

So induction is a single instance of the rule in every dimension. (`tools/contractible-contexts/canonical.py` runs dimensions 1 to 3.) Without (coh-β) one can still build an ind and a comp, by recursion on the dimension of A (`notes/invertible-cells-by-coherence.md` §4), but other terms stay undetermined.

For a multimap type, the pattern is a generic multimap with its own type (not run). Induction into a telescope, and with later variables that depend on y and c, are derived as before (`notes/ind-without-marks.md` §§1.2, 1.3). Later chapters call the general case **(CYL-ind)**.

**What needs (eqv).** Let ê be (eqv) corrected so that ê at an identity is joined to refl.

| Statement | Old name |
|---|---|
| Inv(t) has an element iff t has an inverse on each side | inv-intro |
| the inverse of eqv(t; s, s′; l, r) is joined to s and to s′ | computation of projections |
| \|c\| ≡ \|c′\| gives c ≡ c′ (Lemma E of `notes/invertible-cells-by-coherence.md`) | |
| Inv(t), and the data of (eqv) for t, are properties: any two elements are joined | comparison of evidence |

- **Inverses.** For e : Inv(t) we write t⁻ˡ, t⁻ʳ for the inverses, and λ_t : t⁻ˡ ; t ≡ 1, ρ_t : t ; t⁻ʳ ≡ 1 for the cancellations, all of them coherences over the entries of e. They depend on e. At two elements of Inv(t) they are joined by a cell, and they are not the same term.
- **How to say in a signature that a cell or map t is invertible.** No rule restricts this, and it matters what is written.
  - An element of Inv(t), or two one-sided inverses with one cell each, s with t ∘ s ≡ 1 and s′ with s′ ∘ t ≡ 1, as in (eqv). Both are properties for every t.
  - One section s with t ∘ s ≡ 1 is enough when t has a retraction ρ. Then s ≡ ρ ∘ t ∘ s ≡ ρ, so t is invertible, and sections of an invertible map form a contractible object. The degeneracy d_C of the `grpd_k` datum has a source face as its retraction. Relative to p : X → B the map is ⟨d_X, C_{k−1}p⟩, with the source face of the first component. δ_n (chapter 9, §9.1) has one too.
  - One map s with both cells t ∘ s ≡ 1 and s ∘ t ≡ 1 is a legitimate signature, but it is not a property. An initial model then gets a free cell that is not there in the intended object (`notes/reviews/linear-signatures-and-groupoid-clause-check-2026-12-23.md`, P3). The derived inverse c⁻¹ of (DES-inv) with its two cancellations is not an entry, so it is not affected.
- **The names in the table stay in use** in this spec for the lemmas. So "by (OP-inv)" means that the element of Inv is the one that this lemma builds.
- **Induction into a telescope, and with later variables.** For A = (A₁, A₂) take ind for A₁. Its value at refl is joined to d₁ by comp. Move d₂ along that cell, and take ind for A₂. Goals with further variables that depend on b and c, and entries that are telescopes, are derived too (`notes/ind-without-marks.md` §§1.2–1.4, Prop. 1; `notes/cylinder-induction.md` Proposition 0). So the rule needs one entry only. Moving any term along a ≡-cylinder of its parameters δ ⇝ δ′ is the case used most, and it is called **(CYL-ind)** in later chapters.
- **Lifts.** (LIFT≡) of chapter 7, §7.1, is what was called (LIFT-inv), and (LAM-inv) at a limit. It gives the lift of an invertible cell θ as an invertible cell. The rows of (LIFT) are those of chapter 7, §7.1: Λ on cells. (FULL and (G-abs), whose lifts were rows too, were removed, ledger E32.) If θ is a cell of a category of cones or of diagrams, it is a tuple, with a cell of type ≡ for every component, naturality components included.

  *Soundness.* `notes/marks-soundness.md` §§11, 12. If the comparison R is an equivalence on homs, as for limits, an inverse of θ and its witnesses lift. A cell of a category of cones is invertible iff its components at the entries are, naturality components included (`notes/conjectures/answered/lax-functor-invertibility-2026-12-14.md`, Q1).

  *Examples* (ledger S67(a)). With Δ empty, swap ; swap ⇒ id on A × B is η⁻ ; Λ(β-composites) ; η, which is invertible because each part is. For a cell variable c : h ⇒ k of maps out of ℕ there is no element of Inv(Λc).

**use_k(C; s_C, ε_C; θ)**, a library lemma: a cell θ of hom-dimension ≥ k whose 0-target is C is `inv`, given the `grpd_k` datum of C.
- At level k it is θ ≅ u_C ∘ (θ̂ ⊗ 1) by lim's β, with u_C invertible by Lemma U (a ⇒ b), whiskering and (S-conj). At levels above k it was T0 (`notes/k-core-theorem.md` §1), which used the k-cores and is **not derived** now (ledger S108). In a gap of a multimap with left inputs or a free shape on the right it is `notes/grpd-k-cotensor.md` §4. In a gap with a general object on the right it was GT′ and its corollary (`notes/reviews/globe-test-gt-check-2026-12-22.md` §2), whose proof used (EQ-pt), so it is **not derived** now (ledger S108). At k = 1 it is the statement D¹ ⊗ U ≃ D¹ × U for a groupoid U.
- *A segment into a groupoid.* If a generator g = x₁ ⊗ … ⊗ xₙ has a segment x_{p+1}, …, x_m of total dimension ≥ k into a `grpd_k` object, then g[γ] is invertible: regroup it as x₁ ⊗ … ⊗ y ⊗ … with y := x_{p+1} ⊗ … ⊗ x_m by a coherence, take y by use_k, the coarse Gray cell by (INV-fac), and finish by (S-conj). For example α ⊗ β ⊗ δ with middle object `grpd_2` is invertible.
- *Soundness.* C ∈ Cat_{k−1} implies C/Z′ ∈ Cat_{k−1}, since τ_{k−1}(X ⊗ Z′) ≃ τX ⊗ τZ′ (Campion Thm 3.14; ledger S51(b)(2)).

**Tests at points (not derived).** (INV-pt), a pseudo cell between maps that is `inv` at a generic point is `inv`, and (EQ-pt), a fully faithful map through which a generic point lifts is invertible, were derived from transport, (tr-cc) and descent (`notes/eq-pt-derivation.md`, `notes/collage-rule.md` §5). They are **not derived** since the removal of the fibration types, and they cannot come back from the remaining rules: in the model of `notes/without-fibration-types.md` §3 (functors X₀ → X₁, points taken in X₀) both fail (checked, `notes/reviews/without-fibration-types-check-2026-12-23.md`). Whether the kernel should have a test at points is an open question (ledger S108). When W is presented by points and cells (μΔ, INIT), the conclusion of (INV-pt) still follows by (LIFT≡) (`notes/rule-replacements.md` Part A; ledger E26).

**Example: a ring object.** R with + and ·, and its equation witnesses as 2-cells between maps R³ → R. Declaring `(R : ⋆)^{grpd_1}` makes every equation witness, every naturality cell landing in a hom 𝒦(X, R) and every higher cell into R invertible by use_1, with no declaration per witness.

**Non-collapse.** Nothing makes an interchanger of unmarked variables invertible. By conservativity (§3.7) an element of Inv(t), for t a term over a context with no ≡ and no labels, exists only if t was `inv` in the kernel with marks, where every derivation of `inv` ends in a coherence or a marked premise. So L is still strictly more general than P.

## 3.4 Pseudo

Let t be a cell between maps B → C with hd(t) ≥ 1. Let ev_B be the universal arrow of B, over the lax cotensor [⟦D¹⟧, B], and

    □_t := ev_B ⊗ t.

**Definition.** t is **pseudo**, written `t ps`, when an element of Inv(□_t) is given. An entry (x : A)^{ps} stands for x with the two entries of Inv(□_x).

> **Proposition 3.4.1.** If □_t is invertible, then y ⊗ t is invertible for every cell y with hd(y) ≥ 1 composed before t. Conversely ev_B is such a cell.

*Proof* [argued, read: `notes/reviews/kernel-without-marks-check-2026-12-23.md` §2, `notes/reviews/ps-as-inverse-step-3-reading-2026-12-23.md`]. `notes/kernel-without-marks.md` Proposition 4.1. A d-cell y into B, over W, is an arrow between maps W ⊗ Dᵈ⁻¹ → B through the collapse Dᵈ⁻¹ ⊗ D¹ → Dᵈ. So it is ev_B restricted along a map, and y ⊗ t is a restriction of □_t, up to the shape-pair row of chapter 8 and a coherence over a disk. ∎

So the rules for `ps` are lemmas:
```
(PS-fac)    some dⱼ ≥ 1 with xⱼ[γ] ps, and some i < j with dᵢ ≥ 1      ⇒  g[γ] inv
(OP-ps)     operation case, hd(coh_{Γ,A}[γ]) ≥ 1, and for every top g:
              g[γ] inv, or some xⱼ in g has dⱼ ≥ 1 and xⱼ[γ] ps         ⇒  coh_{Γ,A}[γ] ps
(INV⇒PS)    t inv and hd(t) ≥ 1                                         ⇒  t ps
conj        t ps and t ≡ t′                                             ⇒  t′ ps
```
Pseudo is **one-sided**: (PS-fac) needs the *later* factor to be pseudo. (INV-fac) and (INV-obj) are symmetric.

- *Example: naturality of a pseudo transformation.* Let α : F ⇒ G : B → C and f : x → y an arrow of B, f before α. The naturality cell is the Gray cell of f ⊗ α, from α_x ; Gf to Ff ; α_y. With α alone it is directed, and no term has the reverse type (chapter 2, §2.4). With α pseudo it is invertible by (PS-fac), and its inverse is a term. If f is invertible, it is invertible for every α, by (INV-fac).
- *Example: one-sidedness.* With α : F ⇒ G : B → C pseudo and β : H ⇒ K : C → D not, the interchanger of α (earlier) with β (later) is not invertible in general. With B = ⊤ it is β's naturality cell at the arrow α of C.
- *Example: composites stay pseudo.* For α, α′ pseudo in 𝒦(B, C), the composite α ; α′ and the whiskerings are pseudo by (OP-ps), and the identity on F by (INV⇒PS).

**Pseudo is a hypothesis, never the conclusion of data about t alone.** Freely attaching a generic cell y before t makes y ⊗ t invertible iff t is invertible (Ara–Maltsiniotis B.6.5–6; `notes/conjectures/answered/invertibility-certificates-2026-11-23.md`). So in a context without such hypotheses, a term that is pseudo in every model is invertible in every model (`notes/marking-alternatives.md` Prop. 8.2). In the core without cotensors □_t cannot be written, and pseudo is a label on variables there.

**Adequacy (Theorem 2.2′ of `notes/invertibility-markings.md`).** In the canonical model, where homs are Fun^lax, t is pseudo exactly when it is pseudo at the top: its adjunct C ⊗ Dʳ → D inverts c ⊗ τ_r for every positive cell c.

**Recursively pseudo.** "Pseudo" in the sense of P asks this of every boundary: t ps* holds when hd(t) = 0, or t ps and, if hd(t) ≥ 2, both boundaries of t are ps*. An r-cell of Fun^lax(B, C) is strong iff its adjunct Dʳ ⊗ B → C inverts **all** mixed cells, those on boundary faces included (C1″, `notes/conjectures/gray-vs-cartesian.md`). ps* is a definition. No rule reads it, and top-only `ps` is enough for the lemmas above (ledger S47). There is a modification between two strong transformations that is not strong (B = D¹, C = D³), so ps* on the boundary does not give ps on the cell.

## 3.5 Pseudo = L + invertibility of mixed cells

**Theorem 3.5.1 (semantic half).** The ∞-category of oriented (∞,ω)-categories whose composition maps invert all mixed cells is equivalent to the ∞-category of Cat_ω-enriched ∞-categories, by change of base along the comparison A ⊗ B → A × B.

*Proof outline.* Precomposition with A₁ ⊗ … ⊗ Aₙ → A₁ × … × Aₙ is a monomorphism on mapping spaces whose image is the maps inverting all mixed cells (induction with Gray and cartesian currying, and Fun → Fun^lax an inclusion, Gepner–Heine Thm 4.1.9). So the cartesian ∞-operad is a sub-∞-operad of the Gray one, and enriched categories are algebras (Gepner–Haugseng).

**Theorem 3.5.2 (syntactic half, given SSC).** Let L⁺ be L in which every variable x of hom-dimension ≥ 1 is pseudo, that is, comes with Inv(□_x). There is a translation of CaTT terms into L⁺ that preserves types, commutes with substitution up to an invertible cell, and is essentially surjective up to invertible cells. Composites translate to the ∂⁻-layering, and CaTT's interchanger to the inverse of L's (available by (PS-fac)). The key step is a relative coherence lemma: two parallel L⁺ terms whose strict images agree after collapsing U(Γ) → Θ₁ × … × Θₙ are connected by an invertible L⁺ term. SSC is prescribed-boundary fullness of ordinary CaTT on finite strong-Steiner contexts, which is RC_id(∞) of chapter 5, §5.1.

So the kernel does not need a separate pseudo core.

**Status.** Theorem 3.5.1 **proved**. Theorem 3.5.2: **proved** given SSC, for L⁺ with marks (verified researcher answer; two independent reviews checked every appendix line by line; ledger E5; `notes/conjectures/answered/gray-catt-invertible-mixed-cells-r5-2026-12-15.md`). The statement with Inv(□_x) follows by the conservativity theorem of §3.7, whose translation keeps arrow terms. **Source:** `notes/invertibility-markings.md` §3.

## 3.6 Nothing is needed for inner interchange

Interchange inside an object is an equation of the strict device in L already (chapter 2), so no data is needed for it. The object marks that a core with directed inner interchange needs (`iord`, `split_F`, `ord`) belong to the studied alternative, `notes/archive/uniform-l-alternative.md`.

## 3.7 Why this form

**Alternatives.** Compared in `notes/kernel-without-marks.md` §5: a mark judgment (the former kernel), displayed evidence for a mark, a walking equivalence, and the type ≡. In short:
- *A mark judgment* needs about ten closure rules, a grammar of evidence, and projections that compute. It cannot be decidable, sound and closed under inverse data at once (`notes/marking-alternatives.md` Theorem 3.3, by reduction from the unit problem of finitely presented monoids).
- *Displayed evidence* works, and is this design with evidence that is not a cell. It needs a rule to compare two pieces of evidence, and a condition against infinite towers.
- *A walking equivalence* built from other formers is circular, because their universal properties are stated with invertible cells. As a primitive it is the type ≡.
- *The type ≡ with its own rules* (the kernel of 2026-12-23, ledger S101): reflexivity, induction with a comparison cell, and cells from a list of five witnesses. That is seven pieces where the coherence rule and (eqv) are two, and the list grew with every former. A composite with several invertible cells needed one induction for each, and is now one coherence. The first form of the rule, with (ind) and comp added, proves the same as the rule with (coh-β) (`notes/canonicity-one-coherence-rule.md` Prop. 3).

**Nothing is gained or lost for statements without invertibility.** The kernel with ≡ and the kernel in which marks display their evidence prove the same plain statements, and the same statements over marked hypotheses (`notes/kernel-without-marks-rules.md` Theorem 5.1, checked). Against the former kernel, where t⁻ˡ depended on t only: nothing new is provable, and nothing is lost by derivations without a nested binder in which two reasons for one invertible cell disagree (`notes/marks-to-equiv.md`, with `notes/reviews/marks-to-equiv-check-2026-12-23.md`). That last case is open. It is a question about t⁻ˡ, and it arises for marks with displayed evidence too.

**Provable invertibility is incomplete.** Invertibility in free L-models is not recursively enumerable, and a finite computad has an invertible 3-cell that no finite certificate reaches (`notes/conjectures/answered/invertibility-certificates-r2-2026-11-23.md`, `-r3-2026-11-23.md`). So some cells that are invertible in every model have no element of Inv. A development that needs one takes it as a hypothesis.

## 3.8 Open surface questions

**Q3.1. Where marks are written.** *(The surface keeps marks as attributes on declarations. The elaborator turns `inv`, `ps` and `grpd_k` on a declaration into the entries of §3.2 and §3.4, and writes an element of Inv at each use, by the lemmas of §3.3. The user never has to write ≡; `notes/kernel-without-marks-rules.md` §6.)* The kernel has no defaults: every hypothesis of invertibility is an entry of the context, and everything else is derived by §3.3.
- *Option M0: the user writes every mark the rules need,* including `inv` on derived cells. Nothing is inferred; far more annotation (≥ 6 marks for an adjunction).
- *Option M1: marks only on declarations* (`ps`, `inv`, `grpd_k`), everything else derived by §3.3. One mark per pseudo structure cell. Forgetting a mark makes a proof fail to check, which is visible.
- *Option M2: pseudo by default.* Every declared 2-cell is ps* unless written `lax`. Saves one mark per pseudo structure cell and costs one per lax cell. Forgetting `lax` silently proves a weaker theorem, about pseudo transformations only.
- *Counts from `notes/invertibility-markings.md` §6.1* (annotations written by the user):

| Example | P | M0 | M1 | M2 |
|---|---|---|---|---|
| Lax transformation and naturality | ~5 steps | 0 | 0 | 1 |
| Pseudo transformation and naturality | 0 | ≥ 2 | 1 | 0 |
| Composite of 3 pseudo transformations | 0 | ≥ 5 | 3 | 0 |
| Adjunction (η, ε, two triangles) | 2 | ≥ 6 | 4 | 2 |
| Monad (η, μ, three coherences) | 3 | ≥ 8 | 5 | 3 |
| Ring object (+, ·, ~8 witnesses) | 8 | 8+ | 1 | 1 |
| Lax colimit / Grothendieck construction | heavy | 0 | 0 | one per transformation |

- **Decision (evidence: `notes/surface-decisions.md`):** M1. Simulating M2 over the vignettes (`kcheck --pseudo-default`) accepts 6 negative controls and silently turns 15 lax theorems into pseudo ones, to save 11 of 51 marks. M0 would add a mark for 38 of the 44 uses of (DES), which are on derived cells.

**Q3.2. Whether the surface offers a `pseudo` abbreviation.** The kernel has `ps` as data, and ps* is defined from it (§3.4).
- *Option A: offer `pseudo` as notation for ps on a cell and on the cell variables of its iterated boundaries.* Matches the meaning in P and saves writing the boundary marks; elaborates to the entries for `ps`.
- *Option B: no abbreviation; the user writes `ps` on each variable.* Nothing hidden. Worked example: a pseudo modification m : β ⇛ β′ between lax transformations is declared `ps` in either option, and its naturality cells α ⊗ m are derivably invertible (ledger S47). Under A, `pseudo` on m would also mark β and β′, which is a stronger hypothesis and a weaker theorem.
- **Decision (evidence: `notes/surface-decisions.md`):** Option B (no abbreviation). No vignette needs boundary marks beside a top `ps`, and the lemmas read `ps` on the top cell only (S47), so A would only weaken statements.

**Q3.3. How object marks are supplied.** The object marks are `grpd_k` and `trunc n`. Whatever the surface does, the kernel context it produces has the data of every mark as entries, so a mark is always a hypothesis of the statement proved. Files carry no meaning, so no option is a per-file default (chapter 0, §0.1).
- *Option A: per object declaration* (`(C : ⋆)^{grpd_1}`). Precise.
- *Option B: the surface infers the weakest marks a proof needs* (§0.5 allows inferring marks). It writes each inferred mark into the elaborated context, and the user can ask to see it. Nothing is assumed that the proof does not use. Inference has to be decidable; it needs no conservativity proof, since the kernel checks the declaration in the elaborated context with the inferred marks (§0.5). An error appears only when a needed mark contradicts a declared one.
- *Option D: sections.* A delimited block `begin S … end S` declares assumptions (variables with their marks) once. Each declaration inside is elaborated with those assumptions prepended to its context, and after `end S` it is stated with them as ordinary hypotheses. A section is explicit syntax with a visible scope, so it is compatible with files carrying no meaning (§0.1), and its elaboration is context extension, so conservativity is immediate. Design point: whether a declaration receives every section assumption or only those its statement and proof use (the Coq-style choice, more general by §0.4). With used-only scoping, D composes with B, which can further weaken the marks of the variables used.
- *Worked example.* A lemma that a lax transformation into C is pseudo needs C `grpd_2` (by use_k). Under A, the author writes `(C : ⋆)^{grpd_2}` in the lemma. Under B, the surface infers it and shows it in the elaborated statement. Under D, the author writes it once in a section, and a second lemma in the same section that uses no invertibility at C is still discharged with the mark unless D is combined with B.
- *Comparison by generality (§0.4).* A statement is more general the fewer marks its context carries. A is as general as the author's care. B is the most general by construction. D with used-only scoping drops unused assumptions but keeps every declared mark on the ones used, so on its own it sits with A.
- *What B needs.* The object marks form a lattice ordered by the passages of §3.2, and every lemma is monotone in the marks, so the assignments that make a proof check form an up-closed set and its minimal elements are computable, though naively exponential in the number of objects.
- **Decision (evidence: `notes/surface-decisions.md`):** A plus D with used-only scoping, with B used only as a lint and an on-request report, not as inference. Measured with `kcheck --infer-marks`: 15 of the 20 vignette checks that need marks have between 2 and 6 incomparable minimal assignments, so there is no weakest marking for B to infer, and the choice among them would be the author's theorem. `kcheck --lint-marks` finds no written mark in the vignettes that can be dropped or weakened. Sections are implemented in the checker (`section S (…) … end S`).

## 3.9 Fibration structures (removed)

The five fibration types (Cocart, Cart, Dist, DistPres, CC), their projections πᵢ and instances inst, and the certificate rule (fib) were removed on 2026-12-23, with the clause of (ind) that moved fibration structures along ≡ and the fibration types in FULL's list (ledger S108). They had been added because a cocartesian fibration has a clause at every level of homs and no finite list of entries states it. That is not accepted as a reason for a primitive: the open question is a finite definition. The candidate states p : E → X cocartesian by an algebra α : p ↓ X → E over X, with α ∘ η ≡ 1 and the canonical cell α · ρ invertible (`descent-from-algebras.md` §1). The former text is `git show ace1cb4a:spec/03-invertibility-markings.md`.

### Data tested at a generic cell

**(GRPD-intro) and (TRUNC-intro)** are substitutions.
```
(GRPD-intro)   Γ ⊢ C : ⋆,     Γ, X : ⋆, α : a generic level-k cell of 𝒦(X, C) ⊢ an element of Inv(α)
               ⟹  the grpd_k datum of C,  at α := ev_k
(TRUNC-intro)  the grpd_{max(n+1,1)} datum of C, and an invertible filler for generic parallel level-(n+1) cells of 𝒦(X, C)
               ⟹  the trunc n datum of C      (n ≥ −1)
(GRPD-intro-rel)   p : S → T,  S, T not mentioning X, α;
         Γ, X : ⋆, α : a generic level-k cell of 𝒦(X, S),  β : (fp ⇒ gp)^{inv},  γ : (α ▹ p ⇛ β)^{inv}
           ⊢ inverse data for α
         ⟹  p has the relative grpd_k datum (§9.3)
```
- r_C := C(∂⁻) takes source faces. (GRPD-intro) is the substitution X := C_kC, α := u_C, the universal level-k cell, followed by Lemma U of `notes/grpd-k-cotensor.md` §2. (GRPD-intro-rel) is X := V, α := u_V in the relative Lemma U, with V := C_kS ×_{C_kT} C_{k−1}T (`notes/object-marks-as-data.md`). (TRUNC-intro) takes the filler of the universal parallel pair (`notes/trunc-definable.md`; chapter 9, §9.1).
- *Collapse is avoided:* p := D² → D¹ collapsing the 2-cell has no relative datum at k = 1. The absolute datum follows from the relative one only when the base has it, so ledger S82 D3 does not return.

**A family tested at points and arrows** (formerly the primitive rule (GLB), then a lemma). If θ ▹ a is invertible for a generic a : ⊤ → W and for a generic a : ΣA → W, then θ is invertible. Its proof used (tr-lift), (tr-cc) and (fib), so it is **not derived** now, and the model of `notes/without-fibration-types.md` §3 refutes it from the remaining rules (ledger S108).

## 3.10 Soundness and canonicity

- **Soundness in the two models: argued, independently checked** (`notes/kernel-without-marks-soundness.md` §§1–3; `notes/reviews/kernel-without-marks-soundness-check-2026-12-23.md`). t ≡ u is read as the space of paths from t to u in the space of cells, both in the coinductively complete model and in C, the inductive (∞,ω)-categories. Then contracting an invertible cell is restriction along an equivalence, since a based path space is contractible. SC is sound over what is left, as in chapter 2. (eqv) is sound because the models are complete (`notes/reviews/invertible-cells-by-coherence-s6-check-2026-12-23.md`). The first two references are about the rules of ledger S101, which the present ones derive. The models are complete at every level, so a path is the same thing as an invertible cell. There is one statement for both models, because no rule concludes ≡ from an infinite tower.
- **Canonicity: argued** (`notes/canonicity-one-coherence-rule.md`, on top of `notes/canonicity-without-marks.md` for the rules of ledger S101). The older proof is checked, and so is the step that is new, that (coh-β) is sound and enough (`notes/reviews/canonicity-one-coherence-rule-check-2026-12-23.md`). Every closed cell of ⟦Θ⟧ between CaTT terms is joined by a cell of type ≡ to a CaTT term. **Dependency:** the proof is conditional on (Syn-Pair) clause 1, the open step about (SLOT-coh) in the gluing (`notes/kernel-soundness.md` §57; ledger S102, S103). The proof for the kernel with marks had the same condition. A second route, algebraic gluing (`notes/syn-pair-algebraic-gluing.md`), reduces it to its case of free probes and does not remove it.

**Status.** Rocq: the lemmas of §3.3, over one level of cells and from the rules of ledger S101 (`rocq/Design/InvertibleCells.v`, no axioms). The present rules (coh), (coh′), (coh-β) and (eqv) are rows in `rocq/Core/Contract.v`. Proposition 3.3.1 is proved from them for every type of cells over any context, in every dimension (`rocq/Core/InductionEvery.v`, `J_ok` and `J_comp_ok`, no axioms). Lemma E, |c| ≡ |c′| gives c ≡ c′, is proved for every type of cells that arrows live over (`rocq/Core/SameArrow.v`). `rocq/Core/ContractEvery.v` states these results for the kernel's own table. Lemma E⁺ is proved in the same generality (`rocq/Core/ArrowProperty.v`): any two elements of Inv(t) are joined (`inverse_property`), and every q : |c| ≡ |c′| lifts to c ≡ c′ (`arrow_cell_onto`). The map |·| from the type c ≡ c′ to the type |c| ≡ |c′| has an inverse on both sides, naturally in c′ (`rocq/Core/ArrowInverse.v`, `arrow_cell_inverse`). The rest is on paper: the joins of two elements of Inv(t) are a fibre of this map, and a map with an inverse on both sides has contractible fibres at every level, by the usual argument. So the joins are again joined at every level, and Inv(t) is a property. Multimap types are not covered (ledger S105). The rules of ledger S101, that is, (coh) at arrows, refl, (ind) with comp, (path) with the witnesses `coh` and `data`, are encoded in `rocq/Equiv/` with a checker that is proved sound (on the branch of "Settle the kernel mark judgment", not merged yet). The Agda and Rocq developments of the mark judgment (`Gray/Marks*`, `Schemes/*`, `Binder/LamInvMark`, `rocq/Kernel/Evidence.v` and others) are about the former kernel. The propagation lemmas they check, such as the exactness of the clauses for `inv` at 𝔉, are statements about which elements of Inv the elaborator can find. **Source:** `notes/invertible-cells-by-coherence.md` and `notes/canonicity-one-coherence-rule.md` for the rule; `notes/kernel-without-marks.md`, `notes/kernel-without-marks-rules.md` and `notes/ind-without-marks.md` for the type ≡ and the earlier rules.
