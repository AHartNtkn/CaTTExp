# Chapter 3. Invertible cells

The lax core makes every interchanger across objects directed. Pseudo transformations, groupoids and equivalences need a notion of *invertible* cell. The kernel has a type for it. Beside the arrow type t → u there is **t ≡ u**, the type of invertible cells from t to u, with an induction rule. "t is invertible" is then a short piece of ordinary data about t, and the kernel has **no judgment for marks**.

*Changed 2026-12-23 (ledger S101).* Until then invertibility was a mark judgment `t inv` with closure rules, evidence and projections. The old text is `notes/archive/spec-chapter-3-marks-2026-12-23.md`, and notes that cite its rules by name mean that text. §3.3 lists what became of each name. The comparison of designs is `notes/kernel-without-marks.md`, and the rule-by-rule translation with the conservativity theorem is `notes/kernel-without-marks-rules.md`.

**Something has to be primitive.** No finite context of arrows presents an invertible cell: if a cell of a finite context of arrow types is invertible in every model, its image in the free strict ω-category on that context is an identity (`notes/kernel-without-marks.md` Theorem 2.1). As a context of arrows, the walking equivalence is an infinite tower.

## 3.1 Notation

- For a term t whose iterated 0-source and 0-target are objects a and b, **hd(t) := dim t − 1** is its dimension in the hom 𝒦(a, b).
- U(Γ) = Θ₁ ⊗ … ⊗ Θₙ is the unfolding of chapter 2, §2.5. A generator of U(Γ) is g = x₁ ⊗ … ⊗ xₙ with xᵢ a cell of Θᵢ of dimension dᵢ. It is **mixed** if at least two dᵢ ≥ 1.
- For a substitution γ out of Γ, the **Gray cell** g[γ] is the operation-case coherence over ΣD^{d₁} ∨ … ∨ ΣD^{dₙ} with its canonical ∂⁻ → ∂⁺ type, substituted by (x₁[γ], …, xₙ[γ]). For one positive factor it is a whiskering; for a mixed g it is an interchanger.
- "Before" means earlier in execution order: in g, xᵢ is before xⱼ when i < j.

## 3.2 The type of invertible cells

### Rules

```
A, B ::= ⋆ | t →_A u | t ≡_B u           For →, A is ⋆ or an arrow type.
                                         For ≡, B is ⋆, an arrow type or a type ≡, or t and u are parallel multimaps.

(refl)   a : B                                                       ⟹  refl_a : a ≡_B a
(ind)    Γ, b : B, q : Q(b), c : a ≡_B b ⊢ A,   q₁ : Q(a),   d : A[a, q₁, refl_a],
         b₀ : B,   q₀ : Q(b₀),   c₀ : a ≡_B b₀                       ⟹  ind(A; d; b₀, q₀, c₀) : A[b₀, q₀, c₀],
                                                                         comp(A; d) : ind(A; d; a, q₁, refl_a) ≡ d
(path)   t : a → b,   w a witness for t                              ⟹  path(t; w) : a ≡ b,    path°(t; w) : |path(t; w)| ≡ t
```

**Two definitions.**
```
|c|    := ind(a → b; 1_a; b, c)              for c : a ≡ b between objects, arrows or multimaps
Inv(t) := (c : a ≡ b, d : |c| ≡ t)           for t : a → b
```
|c| is the arrow that underlies c, and 1_a is CaTT's identity coherence. Between multimaps the arrow and the identity are taken at a gap g, and |c|_g is defined at every g (chapter 8, §8.1). An element of Inv(t) says that t is invertible. It is a telescope of two entries.

**How invertibility is written in this spec.** "t is `inv`", "t inv" and "t inv by e" mean that an element e of Inv(t) is given. An entry (x : a → b)^{inv} of a context stands for three entries: x : a → b, c : a ≡ b, d : |c| ≡ x. A substitution into such an entry supplies a term t **and** an element of Inv(t). A comparison cell written t ≅ u, or "t → u `inv`", is an arrow with an element of Inv, or a cell of type ≡, whichever the place asks for. The two are interchangeable by |·| and (path).

A **witness** says why t is invertible. There is one form for each primitive source of invertible cells. Composites, inverses and whiskers have none, because their invertibility is a theorem (§3.3).

| Witness | For t |
|---|---|
| `coh` | a coherence κ : t → u of the coherence case (chapter 2), (SLOT-coh) of chapter 8 included |
| `cmp` | a comparison cell of a former, that is, a cell by which the former states that its universal property holds: the comparison cmp θ of (LIFT) at every row and level (β, ε, E and β_t among them; chapter 7, §7.1), the cells cone_h, u and w of BREP (chapter 9, §9.3), and the comparisons of (DESC₀) and (DESC-univ), under the premises of those rules (chapter 9, §9.2). **Not** included, because they are not invertible in general: the lift of (tr-lift) at k = 0, the cell λ_c of (FIB-tr), and the counit of a fibration |
| `lift(i)` | the lift of θ at a row of (LIFT), at level k ≥ 1, with i : Inv(θ), componentwise if θ is a tuple |
| `data(s, s′; l, r)` | any arrow t : a → b, with s, s′ : b → a, l : s ; t ≡ 1_b and r : t ; s′ ≡ 1_a, over the arrow types of the composites. Between multimaps, t is an arrow in the last gap; the other gaps are derived (chapter 8, §8.1) |
| `const` | the maps of (A1) and (C1′), and the squares of the two connections, (CONN) (chapter 8) |

- **(coh≡)** abbreviates path(κ; coh), for a coherence κ : t → u of the coherence case.
- *Nothing computes.* comp and path° are cells.

### Conditions

- **(coh)** is chapter 1's rule, at arrow types only. The context Δ has arrow variables only, and no ≡, refl, ind, comp or path occurs in its type.
- **(ind)** b, q and c are fresh, and a and B do not mention them. With both ends fixed, every c : a ≡ a would be refl. ind binds b and c in A. Like the other binding formers it may occur in the substitution of a coherence, and never in its context or type.
- **The motive A** is a cell type (→ or ≡), a multimap type, or a fibration type (§3.9). It is not ⋆. Nothing is lost by that: the constant object d with comp := refl satisfies the rule at ⋆, and any other value would be ≡ to d (`notes/canonicity-without-marks.md` Prop. 4).
- **Formers with labels in the motive** are allowed. Maps W → A\ᵐC are the maps z with □_z invertible, naturally in W, and that test is invariant under equivalence (`notes/reviews/core-at-label-mix-check-2026-12-23.md`).
- **Entries with a fibration structure.** Q(b) is a list of fibration types about b (§3.9). It is usually empty, and then we write ind(A; d; b₀, c₀). If b carries elements of fibration types, they move with it: the premise gives d at one choice q₁ of them, and ind gives the conclusion at any choice q₀ at the end b₀. This clause is primitive. It says that the five fibration types are properties, and it rests on Theorem P (§3.9). When A is a fibration type there is no comp, since its type cannot be written.
- **(path)** In `data`, l and r are ≡-cells, and s and s′ need not be equal. With arrows in their place every adjunction would be an equivalence.
- **Labels, not types, in signatures and indices.** No entry of a signature (chapter 9, §9.3), of an index (chapter 6) or of a pasting context has type ≡. An entry that should be invertible is an arrow with a **label** `inv`, `ps` or `mix`, at the places that the rule in question allows. The context that the former works in is *computed* to contain the entries of Inv(x), Inv(□_x) or Inv(□_x) at the gap (§3.4, chapter 8). In an index, labels are on variables of positive dimension: on an object variable a label would make any two objects ≡. In a signature an entry S ≡ T between objects would give A ≡ B for all A and B.
- **One labelled context is read by a side condition.** In the planar pasting contexts of (SLOT-coh) a cell variable may have the label `inv`, and the side condition collapses it (chapter 8, §8.1). A substitution supplies an element of Inv(x[σ]) for each such x. This is the only place where a rule reads a label about a variable.
- **No coinduction.** No rule concludes a cell of type ≡ from a certificate, and no rule presents the walking ≡-cell by an infinite tower. This is also a condition on every rule added later. It is why the kernel is sound in the inductive model as well as in the coinductive one (§3.10).

**Decidability.** Checking is structural. Every term displays the reason why a cell is invertible, and nothing is searched for.

**The duality.** D(t ≡ u) := (Dt ≡ Du). Then refl, (ind) and comp go to themselves, and |c| to ind(b → a; 1_a; b, c). D(path(t; w)) is the inverse of path(Dt; Dw) at dimension ≥ 2.

### Objects with data

There are three standard kinds of data on an object. Each is a telescope of ordinary entries, and the notation (C : ⋆)^{…} stands for it.
- `(C : ⋆)^{grpd_k}` (k ≥ 1) is `C : ⋆, s_C : C_kC → C_{k−1}C, ε_C : d_C ∘ s_C ≡ 1_{C_kC}`. Here C_jC := [⟦Dʲ⟧, C] is the lax cotensor, and d_C := C(σ_k) : C_{k−1}C → C_kC sends a cell to its degenerate cell, with σ_k : Dᵏ → Dᵏ⁻¹ the collapse. At k = 1 it reads s_C : [⟦D¹⟧, C] → C (`notes/grpd-k-cotensor.md` §§1, 9). It says that every cell of hom-dimension ≥ k into C is invertible.
- `(C : ⋆)^{linv_p}` (p ≥ 1) says that every cell of C of dimension d with 1 ≤ d < p is invertible. It is, for each such d, `s_d : [⟦Dᵈ⟧, C] → V_d(C), ε_d : ι ∘ s_d ≡ 1`, over the full sub-object V_d(C) := Full([⟦Dᵈ⟧, C]; θ. Inv(λ ∘ θ)) of the invertible d-cells (chapter 6, §6.8). It is read on C's own cells and not on every hom 𝒦(X, C), because lax homs raise dimensions.
- `⋆^{≤n}` (`trunc n`, n ≥ −2) is a `grpd` datum with a filler (chapter 9, §9.1). It is the telescope `(C : ⋆)^{grpd_{max(n+1,1)}}, fill_C`, plus a point at n = −2 (`notes/trunc-definable.md`).

*In a signature or an index* the cell ε is an arrow with the label `inv`, by the condition on labels.

- **Property.** The `grpd_k` and `linv_p` data exist exactly when C ∈ Cat_{k−1}, resp. when C's cells of dimension < p are invertible, and any two data for C are joined (`notes/grpd-datum.md` §5, sketch; `notes/object-mark-certificates.md`).
- **Data for constructed objects** are given by library definitions, one per former: (T-lim), (T-hom), (T-hom⁻), (T-exp), (T-unit), (T-coprod), (T-hom-pt), (T-init), (O-init), (O-init-g), (O-colim), the shape case, (GRPD-intro), (CORE-grpd) and T_k(Y)'s (tail) (`notes/grpd-datum.md` §4, `notes/grpd-k-cotensor.md` §§3–7, 9). So are the passages between them: grpd_k to grpd_{k′} for k ≤ k′, grpd_1 to linv_p, linv_p to linv_{p′} for p′ ≤ p, trunc n to trunc n′ for n ≤ n′, and trunc n to grpd_k. The elaborator writes these terms, and the kernel checks them.
- **As one cell.** Where a single invertible cell has to express it, "C is `grpd_k`" is Inv(κ_C) (Lemma U (c) of `notes/grpd-k-cotensor.md` §2). For `linv_p` and `trunc n` see chapter 6, §6.8.

## 3.3 What is derived

The lemmas in this table are proved in `rocq/Design/InvertibleCells.v` from the rules above, over one level of cells with units and associativity up to ≡. Two steps from there to the kernel are made by hand (`notes/kernel-without-marks.md` §3).

| Statement | Rocq | Old name |
|---|---|---|
| Finite inverse data for t, and Inv(t), are properties: any two elements are joined | `data_prop`, `Inv_prop` | comparison of evidence |
| \|p\| ≡ \|q\| lifts to p ≡ q | `co_lift_full` | |
| Inv(t) has an element iff t has finite inverse data | `Inv_of_data`, `data_of_Inv` | inv-intro, (DES) |
| An inverse is invertible | `Inv_inverse` | (DES-inv) |
| A composite of invertible cells is invertible: an operation-case coherence is, if g[γ] is for every top generator g | `Inv_comp` | (OP-inv) |
| A Gray cell g[γ] is invertible if some factor of positive dimension is, or if all factors have dimension 0 and all of them are | `Inv_factor` | (INV-fac), (INV-obj) |
| t ≡ t′ carries Inv(t) to Inv(t′) | `Inv_conj` | (S-conj) |
| An inverse that was supplied is ≡ to the derived one | `supplied_inverse` | the computation of projections |

- **Inverses.** For e : Inv(t) we write t⁻ˡ, t⁻ʳ for the inverses, and λ_t : t⁻ˡ ; t ≡ 1, ρ_t : t ; t⁻ʳ ≡ 1 for the cancellations, all built from e by (ind). They depend on e. At two elements of Inv(t) they are joined by a cell, and they are not the same term.
- **The names in the table stay in use** in this spec for the lemmas. So "by (OP-inv)" means that the element of Inv is the one that this lemma builds.
- **Induction into a telescope, and with later variables.** For A = (A₁, A₂) take ind for A₁. Its value at refl is joined to d₁ by comp. Move d₂ along that cell, and take ind for A₂. Goals with further variables that depend on b and c, and entries that are telescopes, are derived too (`notes/ind-without-marks.md` §§1.2–1.4, Prop. 1; `notes/cylinder-induction.md` Proposition 0). So the rule needs one entry only. Moving any term along a ≡-cylinder of its parameters δ ⇝ δ′ is the case used most, and it is called **(CYL-ind)** in later chapters.
- **Lifts.** The witness `lift(i)` is what was called (LIFT-inv), and (LAM-inv) at BREP. The rows of (LIFT) are those of chapter 7, §7.1: BREP's Λ on cells, FULL's ᾱ, the fillers of DESC_{k+1} at every μ, the lifts of (G-abs) at levels ≥ 1, and the fillers of (tr-lift) at levels ≥ 1. If θ is a cell of a category of cones, of diagrams or of descent data, it is a tuple, and i gives an element for every component, naturality components included. *Lifts of ≡-cells* are derived: the lift of c is path(lift |c|; lift(c, refl)).

  *Soundness.* `notes/marks-soundness.md` §§11, 12. If the comparison R is an equivalence on homs (BREP, FULL, DESC at full μ), an inverse of θ and its witnesses lift. If R is an equivalence followed by a replete sub-object (DESC at partial μ), the inverse data lie in the sub-object. A cell of a category of cones is invertible iff its components at the entries are, naturality components included (`notes/conjectures/answered/lax-functor-invertibility-2026-12-14.md`, Q1).

  *Examples* (ledger S67(a)). With Δ empty, swap ; swap ⇒ id on A × B is η⁻ ; Λ(β-composites) ; η, which is invertible because each part is. For a cell variable c : h ⇒ k of maps out of ℕ there is no element of Inv(Λc).

**use_k(C; s_C, ε_C; θ)**, a library lemma: a cell θ of hom-dimension ≥ k whose 0-target is C is `inv`, given the `grpd_k` datum of C.
- At level k it is θ ≅ u_C ∘ (θ̂ ⊗ 1) by lim's β, with u_C invertible by Lemma U (a ⇒ b), whiskering and (S-conj). At levels above k it is T0 (`notes/k-core-theorem.md` §1). In a gap of a multimap with left inputs or a free shape on the right it is `notes/grpd-k-cotensor.md` §4. In a gap with a general object on the right it is GT′ and its corollary (`notes/reviews/globe-test-gt-check-2026-12-22.md` §2, second reading `notes/reviews/gt-prime-second-reading-2026-12-22.md`).
- *A segment into a groupoid.* If a generator g = x₁ ⊗ … ⊗ xₙ has a segment x_{p+1}, …, x_m of total dimension ≥ k into a `grpd_k` object, then g[γ] is invertible: regroup it as x₁ ⊗ … ⊗ y ⊗ … with y := x_{p+1} ⊗ … ⊗ x_m by a coherence, take y by use_k, the coarse Gray cell by (INV-fac), and finish by (S-conj). For example α ⊗ β ⊗ δ with middle object `grpd_2` is invertible.
- *Soundness.* C ∈ Cat_{k−1} implies C/Z′ ∈ Cat_{k−1}, since τ_{k−1}(X ⊗ Z′) ≃ τX ⊗ τZ′ (Campion Thm 3.14; ledger S51(b)(2)).

**Pointwise detection.** A pseudo cell between maps is `inv` when it is `inv` at a generic point. This is a derived rule:
```
(INV-pt)    α : f ⇒ g a k-cell of 𝒦(W, Z), k ≥ 1, as a cell between maps, with W, Z, α not mentioning w;
            α ps;   Γ, w : ⊤ → W ⊢ (w ; α) inv                               ⇒  α inv
```
It comes from (EQ-pt) below, without FULL (`notes/collage-rule.md` §5, Proposition 3; checked in `notes/reviews/collage-rule-check-2026-12-22.md` §6). Write α̂ : W → [Dᵏ, Z] for the transpose and σ* : [Dᵏ⁻¹, Z] → [Dᵏ, Z] for the degenerate cells, and put v : J := W ×_{[Dᵏ, Z]} [Dᵏ⁻¹, Z] → W.
- A map h : V → W lifts to J exactly when h ; α is `inv` (by (S-conj) one way, by (LIFT-inv) the other).
- v is monic, since σ* is.
- v is fully faithful: at the generic arrow a of Q := (J × J) ×_{W × W} [⟦D¹⟧, W], the cell ã ; α is `inv` by (LIFT-inv), because its restrictions are a₀ ; α and a₁ ; α, `inv` since the ends lie in J, and the interchanger a ⊗ α, `inv` by (PS-fac) since α is ps. This is the only use of α ps. So ã lifts to J, which gives a section of the comparison [⟦D¹⟧, J] → Q. The comparison is monic, since v and Q → [⟦D¹⟧, W] are, so it is `inv`.
- A generic point lifts, by the hypothesis.
- (EQ-pt) makes v `inv`, so 1_W lifts to J and α is `inv`.
The faces of α may be lax. The derivation uses limits, cotensors, (LIFT-inv), (S-conj), (PS-fac) and (EQ-pt), and neither FULL nor Lemmas D^±.

**Equivalences tested at points (EQ-pt), a derived rule** (ledger S90; derivation `notes/eq-pt-derivation.md`, from the researchers' answer `notes/conjectures/answered/invertibility-cores-exactness-r6-eq-pt-2026-12-22.md`, checked twice: `notes/reviews/eq-pt-derivation-check-first-reader-2026-12-22.md`, `notes/reviews/eq-pt-derivation-check-a-2026-12-22.md`). It was a primitive rule until 2026-12-23 (`notes/collage-rule.md` §§0, 5; `notes/reviews/eq-pt-check-2026-12-22.md`).
```
(EQ-pt)   Γ ⊢ v : J → W,     J, W, v not mentioning w
          Γ ⊢ the comparison [⟦D¹⟧, J] → (J × J) ×_{W × W} [⟦D¹⟧, W]  inv     (v fully faithful; LAX cotensor)
          Γ, w : ⊤ → W ⊢ j : ⊤ → J,   e : v ∘ j ⇒ w  inv                     (a generic point lifts)
          ⟹  v inv,  by the inverse data that `notes/eq-pt-derivation.md` builds
```
A fully faithful functor through which a generic point lifts is an equivalence. This is a lemma, not a rule: the checker does not implement it.
- *The cotensor is the lax one (F2).* With the pseudo cotensor [⟦D¹⟧, –]^♮ in the first premise the rule is false: ∂D² → D² is pseudo fully faithful, and every point lifts. In the lax cotensor the 2-cell of D² is an arrow with constant ends that does not lift.
- *Soundness.* It follows from the rules the derivation uses. It holds in the coinductive model and in C, as do the rules it uses. A rule that concluded invertibility from an infinite tower would make it fail in C (the walking coinductive isomorphism, Ozornova–Rovelli–Walde arXiv:2603.11005, Def. 5.14, at {0} → ℰ). The kernel has none (§3.2, *No coinduction*).
- *Canonicity.* That of the rules the derivation uses; no row of its own.
- *What it gives.* The term is (path) with the witness `data`, at the inverse a : W → J that the derivation builds.
- *What the inverse computes to.* v⁻ is a (the derivation's a), with v a ≅ 1_W by transport along the lax cell of ΣW, and a v ≅ 1_J by monicity of v. At a closed point the lift is unique up to contractible choice, since v is fully faithful. This is a cell, not a reduction rule.
- *One point variable suffices.* A groupoid-parametrised lift is obtained by substituting the moving point for w and Lemma GM of `notes/eq-pt-derivation.md` §2.1 (a monic map to a groupoid that lifts a generic point is `inv`).
- *What follows from it.* (INV-pt) above, and with it invertibility at maps on a full sub-object (chapter 6 §6.8). It also gives density (D)^k for every finite k, and with the (k − 1)-core it gives the k-cores as terms, by `notes/k-core-theorem.md` (chapter 6, §6.9, "k-cores from (EQ-pt)").
- **How it is derived** (`notes/eq-pt-derivation.md`). (i) A product family B × I → Y that is `inv` at a generic point is `inv`, by (tr-lift) over ⊤ and the derived (tr-cc); this replaces (INV-pt), which is derived from (EQ-pt). (ii) A fully faithful map is stable under pullback, is monic, and extends to pseudo arrows by (MIX-intro) and reflection; a groupoid-parametrised point lifts by Lemma GM, without (G-abs). (iii) Three interval formulas, by DESC₀ and DESC₁ over I (also at v = −, which is legitimate since I has no cells of dimension ≥ 2), FULL at points and (FULL-lift). (iv) A fully faithful cocartesian map that lifts points is invertible, by (tr-cc), pseudo pushouts and DESC. (v) Lifting over A → I with groupoidal lower fibre, by a cut at the target. (vi) For W, a cocartesian family over ΣW, pulled back along J^◁ → W^◁, and (FIB-tr) along the lax cell of ΣW give the inverse. No step uses (EQ-pt), (INV-pt), invertibility at maps on a full sub-object, (OBJ-k) in an inner gap at k ≥ 2, the k-cores, or (COLL). It uses three certificates of (fib): a map over T to a base that is relatively `grpd_1` over T is `cocart` and `cart` (Y → ⊤ among them), the same for invertible maps, and invertible cells are `dist` for families over such bases (`notes/former-certificates.md` §7). (CONN) is an input of this derivation: min and max on I come from it by (×-out). (GLB) is not used.

The pseudo premise of (INV-pt) is necessary: without it, a lax cell with identity components would be invertible (`Descent/FibTrPointwiseCC`). When W is presented by points and cells (μΔ, INIT), the conclusion of (INV-pt) already follows by (LIFT) with the witness `lift` (`notes/rule-replacements.md` Part A; ledger E26).

**Example: a ring object.** R with + and ·, and its equation witnesses as 2-cells between maps R³ → R. Declaring `(R : ⋆)^{grpd_1}` makes every equation witness, every naturality cell landing in a hom 𝒦(X, R) and every higher cell into R invertible by use_1, with no declaration per witness.

**Non-collapse.** Nothing makes an interchanger of unmarked variables invertible. By conservativity (§3.7) an element of Inv(t), for t a term over a context with no ≡ and no labels, exists only if t was `inv` in the kernel with marks, where every derivation of `inv` ends in a coherence or a marked premise. So L is still strictly more general than P.

## 3.4 Pseudo

Let t be a cell between maps B → C with hd(t) ≥ 1. Let ev_B be the universal arrow of B, over the lax cotensor [⟦D¹⟧, B], and

    □_t := ev_B ⊗ t.

**Definition.** t is **pseudo**, written `t ps`, when an element of Inv(□_t) is given. An entry (x : A)^{ps} stands for x with the two entries of Inv(□_x).

> **Proposition 3.4.1.** If □_t is invertible, then y ⊗ t is invertible for every cell y with hd(y) ≥ 1 composed before t. Conversely ev_B is such a cell.

*Proof* [argued, unchecked]. `notes/kernel-without-marks.md` Proposition 4.1. A d-cell y into B, over W, is an arrow between maps W ⊗ Dᵈ⁻¹ → B through the collapse Dᵈ⁻¹ ⊗ D¹ → Dᵈ. So it is ev_B restricted along a map, and y ⊗ t is a restriction of □_t, up to the shape-pair row of chapter 8 and a coherence over a disk. ∎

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

**Q3.3. How object marks are supplied.** The object marks are `grpd_k`, `trunc n` and `linv_p`. Whatever the surface does, the kernel context it produces has the data of every mark as entries, so a mark is always a hypothesis of the statement proved. Files carry no meaning, so no option is a per-file default (chapter 0, §0.1).
- *Option A: per object declaration* (`(C : ⋆)^{grpd_1}`). Precise.
- *Option B: the surface infers the weakest marks a proof needs* (§0.5 allows inferring marks). It writes each inferred mark into the elaborated context, and the user can ask to see it. Nothing is assumed that the proof does not use. Inference has to be decidable; it needs no conservativity proof, since the kernel checks the declaration in the elaborated context with the inferred marks (§0.5). An error appears only when a needed mark contradicts a declared one.
- *Option D: sections.* A delimited block `begin S … end S` declares assumptions (variables with their marks) once. Each declaration inside is elaborated with those assumptions prepended to its context, and after `end S` it is stated with them as ordinary hypotheses. A section is explicit syntax with a visible scope, so it is compatible with files carrying no meaning (§0.1), and its elaboration is context extension, so conservativity is immediate. Design point: whether a declaration receives every section assumption or only those its statement and proof use (the Coq-style choice, more general by §0.4). With used-only scoping, D composes with B, which can further weaken the marks of the variables used.
- *Worked example.* A lemma that a lax transformation into C is pseudo needs C `grpd_2` (by use_k). Under A, the author writes `(C : ⋆)^{grpd_2}` in the lemma. Under B, the surface infers it and shows it in the elaborated statement. Under D, the author writes it once in a section, and a second lemma in the same section that uses no invertibility at C is still discharged with the mark unless D is combined with B.
- *Comparison by generality (§0.4).* A statement is more general the fewer marks its context carries. A is as general as the author's care. B is the most general by construction. D with used-only scoping drops unused assumptions but keeps every declared mark on the ones used, so on its own it sits with A.
- *What B needs.* The object marks form a lattice ordered by the passages of §3.2, and every lemma is monotone in the marks, so the assignments that make a proof check form an up-closed set and its minimal elements are computable, though naively exponential in the number of objects.
- **Decision (evidence: `notes/surface-decisions.md`):** A plus D with used-only scoping, with B used only as a lint and an on-request report, not as inference. Measured with `kcheck --infer-marks`: 15 of the 20 vignette checks that need marks have between 2 and 6 incomparable minimal assignments, so there is no weakest marking for B to infer, and the choice among them would be the author's theorem. `kcheck --lint-marks` finds no written mark in the vignettes that can be dropped or weakened. Sections are implemented in the checker (`section S (…) … end S`).

## 3.9 Fibration structures as types, and the rule for them

An invertible cell has finite data. A cartesian or cocartesian fibration does not: it has a clause at every level of homs. The kernel has five types for such structures, and one rule that introduces their elements by coinduction.

### The five types

```
Cocart_T(p)   Cart_T(p)       p : E → X over a base T (T = ⊤ is the absolute case)
Dist_{p,e}(χ)                 χ a cell of E, or a family of cells; e : Cocart¹_T(p) or its hom clause at the level of χ. An element of Cocart gives one of Cocart¹
DistPres_{e,e′}(h)            h a map between the total spaces of e and e′
CC_{e,e′}(θ)                  θ a cell between such maps
```
Their clauses are in chapter 9, §9.2: (CF-1), (CF-hom) and (CF-wh) for `Cocart`, and those of `dist`, `dist-pres` and `cc`. In outline, with r^♮ : [⟦D¹⟧, E]^♮ → (p ↓ X)^♮:
```
Cocart_T(p):   ℓ : (p ↓ X)^♮ → [⟦D¹⟧, E]^♮,   η : 1 ≡ r^♮ ∘ ℓ,
               ε : ℓ ∘ r^♮ → 1  with an element of Inv(□_ε),   τ : εℓ ∘ ℓ|η| ≡ 1
               h : Cart(Hom_E(x, y) → Hom_X(px, py))              at the generic pair
               w : DistPres(whiskering)                           at the generic triple
Dist(χ):       Inv(the comparison of χ with the lift, at each point), and Dist of the naturality cell at every cell of the base
DistPres(h):   for every χ with Dist(χ):  Dist(h ∘ χ)
CC(θ):         for every cell e with Dist(e), of every level:  Inv(the mixed cell of θ at e)
```
`Cart` is the D-image. The invertible entries are cells of type ≡, so the only cell of (CF-1) that stays directed is the counit. The lift that Dist compares with is π_ℓ(e), so e is part of the type. This spec writes `p cocart`, `χ dist` and so on when an element is given, and omits e where the context fixes it. An entry (p : E → X)^{cocart} of a context stands for p and e : Cocart(p). In particular Fib(X) := (E : ⋆, p : E → X, e : Cocart(p)).

- **Projections and instances.** πᵢ(e) is the i-th clause cell of e. For a clause "for every δ : Π", inst(e; δ) is its value at δ. They do not compute, not even at a certificate. The projection of a certificate instance is joined to the cell that the recipe gave, by a term (`notes/kernel-without-marks-rules.md` Claim 3.1, checked).
- **No ≡ between elements.** B in t ≡_B u is never a fibration type. Two elements are compared through their projections.
- **Where the types may occur.** An entry of a context, bound contexts included, that has a fibration type is about a *variable* declared before it. A term of type Cocart(t) is allowed at any t. No entry of a signature, of an index or of a pasting context has a fibration type: an entry e : Cocart(p) over a sort would ask for an initial object among fibrations, and no soundness argument covers that.
- **Stages.** Cocart¹ and Cart¹, which are Cocart and Cart without (CF-wh) at every level, come first, then Dist, defined from their ε, then DistPres, (CF-wh) and CC. No type of a stage occurs in the parameters of its own clauses. Without this order the structures need not exist (condition S1 of `notes/reviews/mark-schemes-9-5-prime-items-3-6-check-2026-12-22.md`; `notes/kernel-soundness.md` §45).
- **They are about a map.** The clause types of Cocart and Cart apply the kernel's formers to E and X (limits, cotensors, commas, homs), and have no meaning on a cell between maps W → E.
- **The list is fixed** (ledger S97; `notes/fixed-marks-kernel.md`). Structures that a user declares are an extension of the kernel with its own soundness statement, `notes/declared-marks-extension.md`.

**The five types are properties.** Any two elements of one of them are joined, uniformly in the pair. For Dist, DistPres and CC this holds because their clauses end in elements of Inv. For Cocart and Cart it is Theorem P of `notes/certificates-give-properties.md`: in C, in the coinductive model and in the gluing, the space of elements of one of the five types is contractible or empty, as a family over its subjects (argument level, checked in `notes/reviews/certificates-give-properties-check-2026-12-23.md`; ledger S97 (c)). FULL (chapter 6, §6.8) at a fibration type and the clause of (ind) for entries with a fibration structure (§3.2) rest on it.

### The introduction rule

> **(fib)** A certificate 𝒞 is a finite set of templates j, each with a context Θ_j, a fibration type Q_j over Θ_j, and a recipe. A term is **free of 𝒞** if no fib_i(𝒞; –) occurs in it, for any i. The recipe gives
> - for each cell clause of Q_j, a term over Θ_j that is free of 𝒞;
> - for each clause that asks for a fibration type, a **member** of that type over Θ_j;
> - for each clause "for every δ : Π", the same over Θ_j, δ.
>
> A member is a term of the fibration type that is free of 𝒞, or fib_i(𝒞; σ) with σ free of 𝒞, or such a member moved by (ind) along a displayed cell of type ≡ that is free of 𝒞. The motive of the move is the fibration type of the moved map, with no structure on the entry. The clauses are read in the order of the stages, and an instance of an earlier stage counts as free of 𝒞 in a later one. Then a substitution σ into Θ_j gives fib_j(𝒞; σ) : Q_j[σ].

- *The guard is needed at cell clauses too.* Without it a template for a generic map p could take ℓ := π_ℓ(fib(𝒞; id)), and likewise for the other clauses, and every map would be `cocart` (R1 of `notes/reviews/kernel-without-marks-second-check-2026-12-23.md`). It is needed at members for a similar reason: a template that concludes DistPres(u) and applies inst to its own instance would make every arrow invertible. A former may read one level more than it gives, as the lax cotensor does. If a recipe needs the base change of an instance, the template carries a generic base map (`notes/reviews/fixed-marks-kernel-check-2026-12-23.md` §§2, 3).
- *≡ is never a conclusion,* because it is not a fibration type. So no invertibility comes from an infinite tower.
- *Finished certificates* may occur anywhere. A certificate in an opaque definition can be used only after the definition is checked.
- *One template, with no recursion,* is the ordinary introduction rule: give every clause.
- *Checking* is type checking over finite contexts.
- *Other elements.* (DESC₀) and (tr-mark) of chapter 9 also give elements of these types, such as the one for gp(e). They are interpreted row by row (`notes/kernel-soundness.md` §45).
- *What is derived with (fib):* base change, groupoids, commas, equivalences, composites, pullbacks, sections over a groupoid, and the closure facts about `dist` and `cc` (`notes/former-certificates.md`, `notes/k-core-inputs.md`). They are library facts, not rules.
- *Soundness.* The element is the unique map from the coalgebra of instances to the final coalgebra of the clauses, in the coinductively complete model, in the marked gluing and in C (`notes/reviews/fib-coind-check-2026-12-23.md`; `notes/kernel-soundness.md` §56; `notes/kernel-without-marks-soundness.md` §3).

### Data tested at a generic cell

**(GRPD-intro) and (TRUNC-intro)** are substitutions.
```
(GRPD-intro)   Γ ⊢ C : ⋆,     Γ, X : ⋆, α : a generic level-k cell of 𝒦(X, C) ⊢ an element of Inv(α)
               ⟹  the grpd_k datum of C,  s_C := r_C,  ε_C := κ_C
(TRUNC-intro)  the grpd_{max(n+1,1)} datum of C, and an invertible filler for generic parallel level-(n+1) cells of 𝒦(X, C)
               ⟹  the trunc n datum of C      (n ≥ −1)
(GRPD-intro-rel)   p : S → T,  S, T not mentioning X, α;
         Γ, X : ⋆, α : a generic level-k cell of 𝒦(X, S),  β : (fp ⇒ gp)^{inv},  γ : (α ▹ p ⇛ β)^{inv}
           ⊢ inverse data for α
         ⟹  p has the relative grpd_k datum (§9.3)
```
- r_C := C(∂⁻) takes source faces. (GRPD-intro) is the substitution X := C_kC, α := u_C, the universal level-k cell, followed by Lemma U of `notes/grpd-k-cotensor.md` §2. (GRPD-intro-rel) is X := V, α := u_V in the relative Lemma U, with V := C_kS ×_{C_kT} C_{k−1}T (`notes/object-marks-as-data.md`). (TRUNC-intro) takes the filler of the universal parallel pair (`notes/trunc-definable.md`; chapter 9, §9.1).
- *Collapse is avoided:* p := D² → D¹ collapsing the 2-cell has no relative datum at k = 1. The absolute datum follows from the relative one only when the base has it, so ledger S82 D3 does not return.

**A family tested at points and arrows** (formerly the primitive rule (GLB)). Let θ be an n-cell between maps W → Z. If θ ▹ a is invertible for a generic a : ⊤ → W, and for a generic a : ΣA → W with A : ⋆ generic, then θ is invertible. This is a lemma (`notes/primitive-rules.md` §2, checked in `notes/reviews/primitive-rules-s2-4-check-2026-12-23.md`). It uses (tr-lift), (tr-cc), FULL, (fib) and (CONN) (`notes/g-abs-uses.md` §5, Corollary 3). It needs moving ends, so it does not follow from (LIFT) alone. (EQ-pt) does not use it. For the right-hand parameter of a gap the primitive form is (CONN) of chapter 8 (`notes/connection-marks.md`).

## 3.10 Soundness and canonicity

- **Soundness in the two models: argued, independently checked** (`notes/kernel-without-marks-soundness.md` §§1–3; `notes/reviews/kernel-without-marks-soundness-check-2026-12-23.md`). t ≡ u is read as the space of paths from t to u in the space of cells, both in the coinductively complete model and in C, the inductive (∞,ω)-categories. Then refl, ind and comp are path induction, and (path) at a witness is sound because the cell t is genuinely invertible. The models are complete at every level, so a path is the same thing as an invertible cell. There is one statement for both models, because no rule concludes ≡ from an infinite tower.
- **Canonicity: argued, independently checked** (`notes/canonicity-without-marks.md`; `notes/reviews/canonicity-without-marks-check-2026-12-23.md`). Every closed cell of ⟦Θ⟧ between CaTT terms is joined by a cell of type ≡ to a CaTT term. **Dependency:** the proof is conditional on (Syn-Pair) clause 1, the open step about (SLOT-coh) in the gluing (`notes/kernel-soundness.md` §57; ledger S102, S103). The proof for the kernel with marks had the same condition. A second route, algebraic gluing (`notes/syn-pair-algebraic-gluing.md`), reduces it to its case of free probes and does not remove it.
- **Fibration structures as types** rest on Theorem P (§3.9; ledger S97 (c)): the clause of (ind) for entries with a fibration structure and FULL at a fibration type are sound because the five types are properties. The theorem is argued and checked. Nothing else in this chapter uses it.

**Status.** Rocq: the lemmas of §3.3 (`rocq/Design/InvertibleCells.v`, no axioms). The core rules, (coh) at arrows, refl, (ind) with comp, (path) with the witnesses `coh` and `data`, are encoded in `rocq/Equiv/` with a checker that is proved sound (on the branch of "Settle the kernel mark judgment", not merged yet). The Agda and Rocq developments of the mark judgment (`Gray/Marks*`, `Schemes/*`, `Binder/LamInvMark`, `rocq/Kernel/Evidence.v` and others) are about the former kernel. The propagation lemmas they check, such as the exactness of the clauses for `inv` at 𝔉, are statements about which elements of Inv the elaborator can find. **Source:** `notes/kernel-without-marks.md`, `notes/kernel-without-marks-rules.md`, `notes/ind-without-marks.md`.
