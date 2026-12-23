# Chapter 3. Invertibility markings

The lax core makes every interchanger across objects directed. Pseudo transformations and groupoids are recovered by **marks**. Objects are ordinary ω-categories already (chapter 2), so no object mark is needed for that. Marks are proof-irrelevant judgments on terms and object variables.

**One judgment (U1 of `notes/unified-engine.md` §2; ledger S38).** The mark judgment Γ ⊢ t m has one rule per kind of term: (mark) on variables, the constant's declared marks, an operation symbol's declared marks (DES-inv, INIT, LIFT and the other formers), and for a coherence

```
(COH)    the value c of coh_{Δ,A} has m in F(Δ, μ_γ)      ⟹  Γ ⊢ coh_{Δ,A}[γ] m
```

where μ_γ(x) = { m : Γ ⊢ x[γ] m } is the marking pulled back along γ and F(Δ, μ) is 𝔉(Δ) with, for each `inv` variable, an inverse adjoined, and for each `grpd_k` object the cells of hom-dimension ≥ k into it inverted. "c has `inv`" means its image has a two-sided inverse. Every propagation rule below is a **clause** of (COH): a decidable sufficient condition, sound by the one factorization argument (a model with the marks receives a map from F(Δ, μ)), Theorem U1.1. The clause list of §3.3 is exact for P (Proposition U1.2) and for L: invertibility in 𝔉 is decided in every dimension by a top-row test, which the two-tier clauses compute (`notes/design-decisions.md` Proposition 6.1, from the verified free-model r2 answer). `ps` is read from argument marks only, through the clauses (OP-ps) and (PS-fac). The Agda form is `Binder/FreeModelMark.agda`: the judgment with (VAR), (CST), (HEAD), (COH), renaming, substitution and upward closure proved once for any clause list satisfying one monotonicity hypothesis. Marks add no new definitional equalities. They add only the inverse term formers that ICaTT has, without its equations.

**Pseudo = L + marks.** P (plain CaTT with pseudo transformations) has exactly the models of L in which every mixed cell of every dimension is invertible (Theorem 3.5.1), and CaTT translates into L with every positive-dimensional variable marked `ps`, given SSC (Theorem 3.5.2). So the kernel does not need a separate pseudo core.

**Cell marks are schemes.** `inv` and `ps` are the built-in instances Inv and Ps of one form, a declared tower (§3.9). Grpd_k has the same form but is defined as a cotensor datum (§3.2, §3.9). Their rules below are the schemes' projections and closure rules. A user may declare further schemes, which get closure rules only through checked certificates.

The rules below are stated over the unfolding U(Γ) = Θ₁ ⊗ … ⊗ Θₙ of chapter 2, §2.5, the hom-shape of 𝔉(Γ), which is where they are proved and machine-checked.

## 3.1 Notation

- For a term t whose iterated 0-source and 0-target are objects a and b, **hd(t) := dim t − 1** is its dimension in the hom 𝒦(a, b).
- A generator of U(Γ) is g = x₁ ⊗ … ⊗ xₙ with xᵢ a cell of Θᵢ of dimension dᵢ. It is **mixed** if at least two dᵢ ≥ 1.
- For a substitution γ out of Γ, the **Gray cell** g[γ] is the operation-case coherence over ΣD^{d₁} ∨ … ∨ ΣD^{dₙ} with its canonical ∂⁻ → ∂⁺ type, substituted by (x₁[γ], …, xₙ[γ]). For one positive factor it is a whiskering; for a mixed g it is an interchanger.
- "Before" means earlier in execution order: in g, xᵢ is before xⱼ when i < j.

## 3.2 Judgments and marked declarations

**Rule.**
```
Γ ⊢ t inv        t is invertible
Γ ⊢ t ps         t is pseudo: for every cell y with hd(y) ≥ 1 composed before t, the Gray cell y ⊗ t is invertible
```

Declarations may carry marks: `(x : A)^inv`, `(x : A)^ps`. For object variables `(C : ⋆)^{grpd_k}`, `(C : ⋆)^{linv_p}` and `C : ⋆^{≤n}` are notation for telescopes of ordinary entries (below), not marks of a judgment. A marked variable has its mark:

```
(x : A)^m ∈ Γ
────────────── (mark)
  Γ ⊢ x m
```

**Recursively pseudo is a definition, not a judgment** (ledger S49(a), `notes/vestigial-review.md` §3.1). Write t ps* for: hd(t) = 0, or t ps and (hd(t) ≥ 2 ⇒ both boundaries of t are ps*). It is an abbreviation over the ps judgment, never a premise of a rule, and no declaration carries it: "x is a pseudo r-cell in the sense of P" is written by marking x and the cell variables of its iterated boundaries `ps`. **Agda-checked** (`Gray/MarksNoPsStar.agda`: `forget-judge`, `inv-same`, `ps-same`, the inv and ps judgments are those of the rule set with no ps* component; `pss-is-psStar`, the encoded ps* is this definition over ps).

A substitution Δ ⊢ γ : Γ must preserve marks: Δ ⊢ x[γ] m for every marked x. For an object variable with an object mark, the substitution sends the telescope's entries to **any object term** together with datum terms for it (below).

**Object marks on object terms** (ledger S36, S74, S78; `notes/object-marks.md`, `notes/grpd-datum.md`). There are three object marks: `grpd_k`, `linv_p` and `trunc n`. `C linv_p` (p ≥ 1) says that every cell of C of dimension d with 1 ≤ d < p is invertible. It is the lower counterpart of `grpd_k`, read on C's own cells and not on every hom 𝒦(X, C), because lax homs raise dimensions. Its only reader is the target clause of the gap mark `mix(P|Q)`, which says that a multimap has invertible mixed cells between two groups of its inputs (chapter 8, §8.1), from which the product row of §9.6 is derived.

*Each object mark is notation for data.*
- `(C : ⋆)^{grpd_k}` (k ≥ 1) is the telescope `C : ⋆, s_C : C_kC → C_{k−1}C, (ε_C : d_C ∘ s_C ⇒ 1_{C_kC})^{inv}`. Here C_jC := [⟦Dʲ⟧, C] is the lax cotensor, and d_C := C(σ_k) : C_{k−1}C → C_kC sends a cell to its degenerate cell, with σ_k : Dᵏ → Dᵏ⁻¹ the collapse. At k = 1 it reads s_C : [⟦D¹⟧, C] → C (`notes/grpd-k-cotensor.md` §§1, 9).
- `(C : ⋆)^{linv_p}` is, for each d with 1 ≤ d < p, `s_d : [⟦Dᵈ⟧, C] → V_d(C), (ε_d : ι ∘ s_d ⇒ 1)^{inv}`, over the full sub-object V_d(C) := Full([⟦Dᵈ⟧, C]; θ. (λ ∘ θ) inv) of the invertible d-cells (chapter 6, §6.8; `notes/reviews/sub-narrowing-section4-check-2026-12-22.md`).
- `⋆^{≤n}` (`trunc n`, n ≥ −2) is a telescope with a `grpd` mark and a filler (chapter 9, §9.1). The clauses below that mention `trunc` are lemmas about that telescope.

The `grpd_k` and `linv_p` data are a property: they exist exactly when C ∈ Cat_{k−1}, resp. when C's cells of dimension < p are invertible (`notes/grpd-datum.md` §5, sketch).

**No judgment decides object marks** (ledger S90(o); `notes/object-marks-as-data.md`, checked in `notes/reviews/object-marks-as-data-check-2026-12-22.md`). An object mark is its telescope and nothing else. The kernel has no judgment Γ ⊢ D m on object terms, no clause per object former and no entailment rules. The datum of a former's object is computed by a **library definition** of that former (an opaque definition, used by name): (T-lim), (T-hom), (T-hom⁻), (T-exp), (T-unit), (T-coprod), (T-hom-pt), (T-init), (O-init), (O-init-g), (O-colim), the shape case, (GRPD-intro), (CORE-grpd) and T_k(Y)'s (tail) (`notes/grpd-datum.md` §4, `notes/grpd-k-cotensor.md` §§3–7, 9). The entailments are definitions too: `grpd_k ⇒ grpd_{k′}` is (GRPD-intro) with its premise from use_k (§3.3); `grpd_1 ⇒ linv_p` is FULL-uni at 1 into V_d with its premise from use_1; `linv_p ⇒ linv_{p′}` forgets entries; `trunc n ⇒ trunc n′` and `trunc n ⇒ grpd_k` are lemmas about the telescope (chapter 9, §9.1).
- *The elaborator applies them.* The decision procedure that used to be the judgment (`Uniform/ObjectMarks.agda`, `md`) is the elaborator's algorithm for writing datum terms. It is not part of the trusted base. The kernel checks every datum as a term, so a wrong one is rejected.
- *Substitution.* A substitution into a marked entry supplies the image's datum terms, with evidence for ε. The datum is a property: two data for C are joined by an `inv` comparison through Lemma R (s ≅ r_C ≅ s′), so a term that depends on a chosen datum can be compared across choices by (S-conj) and (CYL-ind).
- *Cost.* A datum is one application of a former's definition per former node of the object term, the size of the derivation the judgment used to build. Each invertibility that (OBJ-k) used to give for free is one application of use_k (§3.3). Checking stays structural and decidable, and nothing is searched.
- *As a test.* Where a mark has to be a single cell mark (a FULL test, a scheme clause), `C grpd_k` is `κ_C inv` (Lemma U (c) of `notes/grpd-k-cotensor.md` §2).

**Side condition and decision procedure.** All judgments are decided by the syntax-directed rules of §3.3: the generators of U(Γ) are finite and marks are finite data.

**Status.** **Agda-checked**: the rules (`Gray/Marks.agda`), substitution preserves marks (`Gray/MarksSubst.agda`), fuel monotone and stable above dim t given "a derivable coh is at least as high as its pasting context" (`Gray/MarksFuel.agda`), the latter proved for L (`Gray/CohDim.agda`). These modules read `Gray/Support`'s full-support coherence case and have no (OBJ-seg); the kernel's form, at the variable-form side condition with (OBJ-seg), `trunc n` and (OP-ps) at hd ≥ 1, is `Gray/MarksG.agda` (these modules encode the judgment before S90(o), with object marks as atoms; after it, (OBJ-seg) and the object atoms are evidence, not clauses), against which the native checker's verdicts are cross-checked (`notes/kernel-checker.md` §4); substitution preserves its judgments (`Gray/MarksGSubst.agda`). **Source:** `notes/invertibility-markings.md` §1.2–1.3; ledger E4.

## 3.3 Rules

### Destructors (ICaTT's, without equations)

```
Γ ⊢ t inv    Γ ⊢ t : u → v
──────────────────────────────────────────────────────── (DES)
Γ ⊢ t⁻ˡ : v → u      Γ ⊢ t⁻ʳ : v → u
Γ ⊢ λ_t : t⁻ˡ ; t → id_v      Γ ⊢ ρ_t : t ; t⁻ʳ → id_u
Γ ⊢ λ_t inv      Γ ⊢ ρ_t inv
Γ ⊢ t⁻ˡ inv      Γ ⊢ t⁻ʳ inv                                              (DES-inv)
```

**(DES) is the projection rule of the Inv scheme** (§3.9, (S-proj); ledger S49(h)). Inv(t) has the ∃-clauses s, s′, l, r, with l and r marked Inv; t⁻ˡ, t⁻ʳ, λ_t, ρ_t are those projections, and `λ_t inv`, `ρ_t inv` are the projections of the clause marks. The one part of (DES-inv) that is not a projection, `t⁻ˡ inv` and `t⁻ʳ inv`, is a closure rule of Inv (an inverse of an invertible cell is invertible). It is kept as a rule rather than added as a clause mark on s, s′, because the mark would make Inv's intro ask for inverse data for s and s′. ICaTT's inv-intro would then not be Inv's generic intro (`Gray/MarkSchemes.agda`, `inv₁-instance`). Bi-invertibility (two inverses, no triangle) is the simplest invertibility scheme that is a property; quasi-inverse data is not one (§9.1, "Why T-init has no cell variables"), and the half-adjoint scheme HAdj needs a triangle (§3.9).

There is no β or η, so ICaTT's `can`/`rec` equations have nothing to say. Since `inv` is a judgment, the destructors depend on t only.

(DES-inv) is needed because no other rule makes an inverse invertible: without it, composites involving t⁻ˡ would not be derivably inv (`notes/marking-alternatives.md` §3.2). It is not admissible through inv-intro either: evidence for t⁻ˡ needs the inverse of ρ_t (or λ_t) to be `inv`, which needs (DES-inv) one dimension up, without end (`notes/grpd-datum.md` §8). It is sound (t⁻ˡ has inverse t) and syntax-directed. Agda: `Gray/MarksBG.agda` (the kernel's judgment on binder syntax; `Gray/MarksB.agda` is the full-support reference).

### Propagation (clauses of (COH))

Below, `coh_{Γ,A}[γ]` is an L-coherence and g ranges over the generators of U(Γ) of top dimension D = dim U(Γ).

```
(COH-inv)   coherence case                                         ⇒  coh_{Γ,A}[γ] inv
(OP-inv)    operation case, g[γ] inv for every top g                ⇒  coh_{Γ,A}[γ] inv
(OP-ps)     operation case, hd(coh_{Γ,A}[γ]) ≥ 1, and for every top g:
              g[γ] inv, or some xⱼ in g has dⱼ ≥ 1 and xⱼ[γ] ps      ⇒  coh_{Γ,A}[γ] ps
(INV-fac)   some dᵢ ≥ 1 with xᵢ[γ] inv                               ⇒  g[γ] inv
(INV-obj)   all dᵢ = 0 and every xᵢ[γ] inv                           ⇒  g[γ] inv
(PS-fac)    some dⱼ ≥ 1 with xⱼ[γ] ps, and some i < j with dᵢ ≥ 1     ⇒  g[γ] inv
(INV⇒PS)    t inv and hd(t) ≥ 1                                      ⇒  t ps
```
**Object marks are not read by these clauses** (ledger S90(o); `notes/object-marks-as-data.md`, checked in `notes/reviews/object-marks-as-data-check-2026-12-22.md`). What (OBJ-k) and (OBJ-seg) gave comes by evidence from the datum:
- **use_k(C; s_C, ε_C; θ)**, a library lemma: a cell θ of hom-dimension ≥ k whose 0-target is C is `inv` by evidence. At level k it is θ ≅ u_C ∘ (θ̂ ⊗ 1) by lim's β, u_C `inv` by Lemma U (a ⇒ b), whiskering and (S-conj). At levels above k it is T0 (`notes/k-core-theorem.md` §1). In a gap with left inputs or a free shape on the right it is `notes/grpd-k-cotensor.md` §4. In a gap with a general object on the right it is GT′ and its corollary (cubes on the right of the slot, then (EQ-pt); `notes/reviews/globe-test-gt-check-2026-12-22.md` §2, second reading `notes/reviews/gt-prime-second-reading-2026-12-22.md`), a derivation whose steps are FULL lifts, `eqpt`, (INV-fac) and (S-conj). Each use is one substitution instance.
- **(OBJ-seg) through `can` at a generator.** `can(coh[γ]; {i ↦ eᵢ}; {g ↦ e_g})` (§3.7) also takes evidence for top generators. For a generator g = x₁ ⊗ … ⊗ xₙ with a segment x_{p+1}, …, x_m of total dimension ≥ k into a `grpd_k` object, e_g regroups g as x₁ ⊗ … ⊗ x_p ⊗ y ⊗ … with y := x_{p+1} ⊗ … ⊗ x_m (a coherence, (COH-inv)), takes y `inv` by use_k, the coarse Gray cell by (INV-fac), and finishes by (S-conj).
- So F(Δ, μ_γ) inverts only variables sent to `inv` cells and the generators keyed in `can`.

(OP-ps) concludes only at hd ≥ 1, like (INV⇒PS). At hd(t) = 0 the Gray cell y ⊗ t of an earlier y is a whiskering of y, so "t ps" would say that every earlier positive cell is invertible. That is false in general, for example for a composite of two `inv` arrows, and it holds only when every such whiskering is invertible anyway, e.g. when the 0-target of t carries a `grpd_1` datum. No rule reads `ps` at hom-dimension 0 ((PS-fac) and (OP-ps) read it on factors with dⱼ ≥ 1), so the premise matters only for which arguments meet a declared `ps` mark on an arrow variable.

**Pointwise detection.** A pseudo cell between maps is `inv` when it is `inv` at a generic point. This is a derived form of evidence, not a clause of the judgment:
```
(INV-pt)    α : f ⇒ g a k-cell of 𝒦(W, Z), k ≥ 1, as a cell between maps, with W, Z, α not mentioning w;
            α ps;   Γ, w : ⊤ → W ⊢ (w ; α) inv                               ⇒  α inv by evidence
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
          ⟹  v inv,  by the evidence that `notes/eq-pt-derivation.md` builds
```
A fully faithful functor through which a generic point lifts is an equivalence. This is a lemma, not a rule: the checker does not implement it.
- *The cotensor is the lax one (F2).* With the pseudo cotensor [⟦D¹⟧, –]^♮ in the first premise the rule is false: ∂D² → D² is pseudo fully faithful, and every point lifts. In the lax cotensor the 2-cell of D² is an arrow with constant ends that does not lift.
- *Soundness.* It follows from the rules the derivation uses. In the coinductive model it holds for all evidence. In C it holds for the kernel without the tower sources (cyclic certificates that conclude `inv`, entailments into Inv), as do the rules it uses, (tr-cc), DESC and (MIX-intro), which read `inv` premises (row (II) of `notes/kernel-soundness.md` §46.2). With the tower sources the statement fails in C (the walking coinductive isomorphism, Ozornova–Rovelli–Walde arXiv:2603.11005, Def. 5.14, at {0} → ℰ), so the derivation must not be read as valid there (A4, E7).
- *Canonicity.* That of the rules the derivation uses; no row of its own.
- *Evidence.* There is no evidence head of its own. The evidence is inv-intro at the inverse a : W → J that the derivation builds, with the two cancellations (DES-oriented). In it, e₁ and e₂ occur under fibration evidence, (MIX-intro) evidence and (tr-cc), so the guards of those rules apply. The former condition F4, no corecursive instance of a cyclic certificate inside e₁ or e₂, is the general guardedness condition on certificates (§3.9) at those occurrences (A4, E7).
- *What the inverse computes to.* v⁻ is a (the derivation's a), with v a ≅ 1_W by transport along the lax cell of ΣW, and a v ≅ 1_J by monicity of v. At a closed point the lift is unique up to contractible choice, since v is fully faithful. This is a cell, not a reduction rule.
- *One point variable suffices.* A groupoid-parametrised lift is obtained by substituting the moving point for w and (G-abs).
- *What it gives.* (INV-pt) above, and with it invertibility at maps on a full sub-object (chapter 6 §6.8), by evidence. It also gives density (D)^k for every finite k, and with the (k − 1)-core it gives the k-cores as terms, by `notes/k-core-theorem.md` (chapter 6, §6.9, "k-cores from (EQ-pt)").
- **How it is derived** (`notes/eq-pt-derivation.md`). (i) A product family B × I → Y that is `inv` at a generic point is `inv`, by (tr-lift) and (tr-cc) over ⊤; this replaces (INV-pt), which is derived from (EQ-pt). (ii) A fully faithful map is stable under pullback, is monic, and extends to pseudo arrows by (MIX-intro) and reflection; a groupoid-parametrised point lifts by (G-abs). (iii) Three interval formulas, by DESC₀ and DESC₁ over I (also at v = −, which is legitimate since I has no cells of dimension ≥ 2), FULL at points and (FULL-lift). (iv) A fully faithful cocartesian map that lifts points is invertible, by (MIX-intro) **with (GLB-Σ)**, pseudo pushouts and DESC. (v) Lifting over A → I with groupoidal lower fibre, by a cut at the target. (vi) For W, a cocartesian family over ΣW, pulled back along J^◁ → W^◁, and (FIB-tr) along the lax cell of ΣW give the inverse. No step uses (EQ-pt), (INV-pt), invertibility at maps on a full sub-object, (OBJ-k) in an inner gap at k ≥ 2, the k-cores, or (COLL). It uses three certificates of chapter 9 §9.2: a map over T to a base that is relatively `grpd_1` over T is `cocart` and `cart` (Y → ⊤ among them), the same for `inv` maps, and inv ⊑ dist for families over such bases (`notes/former-certificates.md` §7). **(GLB) in (MIX-intro) is an input of this derivation**, so it stays.

The ps premise is necessary: without it, a lax cell with identity components would be `inv` (`Descent/FibTrPointwiseCC`). With (INV⇒PS) and whiskering, α is `inv` exactly when it is ps and `inv` at a generic point. When W is presented by points and cells (μΔ, INIT), the conclusion already follows by (LIFT) and (LIFT-inv). (`notes/rule-replacements.md` Part A; checked in `notes/reviews/inv-pt-full-mark-merge-check-2026-12-22.md`; ledger E26.)

Pseudo is **one-sided**: (PS-fac) needs the *later* factor to be pseudo. (INV-fac) and (INV-obj) are symmetric. The premises of (PS-fac) and (OP-ps) are top-only `ps`, not `ps*` (ledger S47): a pseudo modification with lax boundaries already propagates. For example, with m : β ⇛ β′ marked ps and β, β′ unmarked, the whiskering f ◁ m is ps, and the Gray cell α ⊗ m is inv for any earlier α of hom-dimension ≥ 1.

**Example (a): naturality of a pseudo transformation.** α : F ⇒ G : B → C and an element arrow f : x → y of B, f before α. The naturality cell is the Gray cell of f ⊗ α, from α_x ; Gf to Ff ; α_y.
- α unmarked: no rule applies. The cell is directed, and no term has the reverse type (chapter 2, §2.4).
- α marked ps: (PS-fac) with j = α, i = f. The cell is inv, so `(f ⊗ α)⁻ˡ` is a term. That is pseudo naturality, with one mark.
- f marked inv, α unmarked: (INV-fac). The lax naturality cell at an invertible arrow is invertible.

**Example (b): one-sidedness.** α : F ⇒ G : B → C marked ps and β : H ⇒ K : C → D unmarked. The interchanger of α (earlier) with β (later) is not derivably invertible, because (PS-fac) needs β pseudo. This is correct: with B = ⊤, α ⊗ β is β's naturality cell at the arrow α of C, which is not invertible for a lax β.

**Example (c): composites stay pseudo.** For α, α′ marked ps in 𝒦(B, C): the vertical composite α ; α′ is ps by (OP-ps); the identity on F is ps by (COH-inv) and (INV⇒PS); whiskerings on either side are ps by (OP-ps). So pseudo transformations are closed under every composition, with marks only on the declared ones.

**Example (d): a ring object.** R with + and ·, and its equation witnesses as 2-cells between maps R³ → R. Declaring `(R : ⋆)^{grpd_1}` makes every equation witness, every naturality cell landing in a hom 𝒦(X, R) and every higher cell into R invertible by use_1 (§3.3), with no per-witness declarations: the elaborator writes one use_1 per use.

**Semantics.** The models are oriented (∞,ω)-categories with a choice of invertibility data for each invertible cell (to interpret the destructors), and morphisms preserving the choices. `t inv` means ⟦t⟧ is invertible; `t ps` means ⟦y⟧ ⊗ ⟦t⟧ is invertible for every positive-dimensional y composed before t; `C grpd_k` means every cell of hom-dimension ≥ k of every 𝒦(X, C) is invertible, i.e. C lies in Cat_{k−1}.

- Lemma 2.1 (invertible factor), via Dᵐ ⊗ Eᵏ ≃ Dᵐ ⊗ Dᵏ⁻¹, gives (INV-fac), (INV-obj) and (INV⇒PS).
- (PS-fac) with ps premises: the block of factors before xⱼ is a positive-dimensional cell composed before xⱼ, so the meaning of ps makes the cell invertible, and Lemma 2.1 finishes (Proposition 2.4).
- Lemma 2.3 (pasting composites of invertible cells are invertible) gives (OP-inv), and with Proposition 2.4 it gives (OP-ps).
- Adequacy of `ps` (Theorem 2.2′, from the verified answer `notes/conjectures/answered/lax-functor-invertibility-2026-12-14.md`). In the canonical model, where homs are Fun^lax, `t ps` holds exactly when t is pseudo at the top: its adjunct C ⊗ Dʳ → D inverts c ⊗ τ_r for every positive cell c. So a `ps` variable may be instantiated by any such cell.
- use_k (formerly the clause (OBJ-k)): Campion's Gray tensor on Cat_n is the reflection τ_n of the one on Cat_ω. Read at a shape input in any gap of a multimap cell (chapter 8, §8.1), it is sound because C ∈ Cat_{k−1} implies C/Z′ ∈ Cat_{k−1}, since τ_{k−1}(X ⊗ Z′) ≃ τX ⊗ τZ′ (Campion Thm 3.14; ledger S51(b)(2)).
- use_k is **derived from the `grpd_k` datum** in the evidence layer (`notes/grpd-k-cotensor.md` §4). At level k: θ ≅ u_C ∘ (θ̂ ⊗ 1) by lim's β, and the universal cell u_C is `inv` by the datum (Lemma U there), so θ is `inv` by (INV-fac) and (S-conj). Levels above k: the degeneracies c_j are equivalences, by (K1)–(K3) with (K2′) (`notes/grpd-datum.md` §7.1.4 item 3′, relative to Lemma F); at k = 1 through the core instead (item 3″). Inputs on the left of the slot, free shapes ⟦Θ⟧ on its right, and k ≤ 2 are admissible too; a general object on the right of the slot is derived through GT′ (above). The level-1 case of the earlier SUB-based proof is checked as kernel terms (`checker/vignettes/24-grpd-datum.ktt`, to be re-run on the cotensor datum). So use_k reads the atom as a shortcut; it adds no object-level invertibility of its own.
- The generator form of `can` (formerly the clause (OBJ-seg); `notes/uniform-marks.md` §9.5): the block (p, m] is inv by use_k, then Lemma 2.1. Without it the rules are incomplete: α ⊗ β ⊗ δ with the middle object `grpd_2` is invertible, and is derivably inv as G(G(α, β), δ) but not as one coherence. With it the rules decide `inv` exactly at 𝔉 with any `inv`, `ord` and `grpd_k` marks (Proposition 9.3 there). 
- The strict model (strict ω-Cat with the Ara–Maltsiniotis tensor and strict inverses) is covered by the same arguments with functoriality in place of localisation.

**Non-collapse.** No rule makes an unmarked interchanger invertible: every derivation of `inv` ends in (COH-inv), a mark, or a rule with a marked premise. So L with marks is still strictly more general than P.

**Status.** Soundness of every rule: **proved** (`notes/invertibility-markings.md` §2, Lemmas 2.1–2.3 and Proposition 2.4, the last for the ps premises). Adequacy of `ps` in the canonical model: **proved** (Theorem 2.2′). The rules and the §1.6 examples: **Agda-checked** by evaluation (`Gray/MarksExamples.agda`). The relaxation to ps premises: the encoded rules read ps (`Gray/Marks.agda`); the ps* form of the rules is kept as `judge*`, with premise containment proved (`Gray/MarksPsRelax.agda`), and an example accepted by the ps rules and rejected by the ps* form is checked by evaluation (`Gray/MarksPsRelaxExamples.agda`). (DES) and (DES-inv): **Agda-checked** on binder syntax as the kernel's mark parameter, at the kernel's variable-form side condition, with substitution and presupposition (`Binder/Des`, `Gray/MarksBG.agda`, `Gray/MarksBGDes.agda`, `Gray/DesPresupG.agda` over any base signature, hypothesis-free over pure syntax in `Gray/DesPresupGPure.agda`; the side condition accepts DES's composites and identities in every dimension, `Gray/DesSideG.agda`), and with INIT beside DES (`Binder/InitDesG.agda`, examples in `Binder/InitDesGExamples.agda`). The same results at the full-support side condition (`Gray/MarksB*`, `MarksBDes`, `DesPresupL`, `Binder/InitDes`) are kept as references (ledger S71); ICaTT's rec is admissible without β/η (`notes/icatt-rec-admissibility.md`; ledger E4). Eᵏ ≃ Dᵏ⁻¹ holds in the coinductively complete theory (ORW Lemma 5.23, Def. 5.25; verified, `notes/conjectures/answered/lax-functor-invertibility-2026-12-14.md` eq. (5)). Soundness of every clause in the weak model S_L(𝒱), together with the evidence layer (§3.7) and the schemes (§3.9): **proved at argument level** (`notes/marks-soundness.md`, Theorem M, independently checked; relative to the formers' rows, with FULL in (∞,ω) as a sketch; the core's rules are derivations), ledger E11 marks row and S35. **Source:** `notes/invertibility-markings.md` §1–2.

### Λ on cells (LAM-inv)

BREP's Λ on cells (chapter 9, §9.3, the higher clause) turns a body cell c over Γ, Δ into a cell Λc between maps W → ∀Δ.Φ. It has one clause:

```
(LAM-inv)   Λ on cells, every body cell inv over Γ, Δ                ⇒  Λc inv
```

The body cells are the cells Λ on cells takes: one cell over Γ, Δ when Θ = pt (the case Φ = X_i, which includes every initial model), and one top component for each entry of Θ in general. They are judged over Γ, Δ, where a variable of Δ has its marks of Δ by (MARK), and the clause applies recursively when a body is itself a Λ-cell. Like the other clauses it reads only the syntax, so `inv` stays decidable. It has a marked premise, so non-collapse (above) is unaffected: a Λ-cell over a body that is not `inv` gets no mark. It concerns cells only: Λ on a map body, a 1-cell W → ∀Δ.Φ, is never marked by it.

**Examples** (ledger S67(a), `notes/kernel-checker.md` K4, `checker/vignettes/proposed/lam-inv.ktt`). (a) With Δ empty, swap ; swap ⇒ id on A × B is η⁻ ; Λ(β-composites) ; η. Every β and η is `inv` by BREP's mark clause (§9.3), so the Λ-cell is `inv` by (LAM-inv) and the composite is `inv` by (OP-inv). Its inverse is then `(swap ; swap ⇒ id)⁻ˡ`, from (DES). Without the clause it would have to be written by mirroring each step. (b) Over A + 1 := μ(X, z : ⊤ → X, i : A → X) with A unmarked, the leg at the generic model gen ⇒ id is η⁻ ; Λ(cone) ; Λ(unitor) ; η. It is `inv` by (LAM-inv), although A + 1 is not a set, so use_k does not apply. (c) Negative control: for a cell variable c : h ⇒ k of maps out of ℕ, Λc is not `inv`.

**Semantics.** Write E : 𝒦(W, ∀Δ.Φ) → Cone(W) for post-composition with the universal cone, where Cone(W) is the (∞,ω)-category of cones Φ(W) uniformly in the models of Δ. Soundness takes three steps.
1. *E reflects invertibility, and E(Λc) is c up to invertible cells.* BREP's universal property (Λ, β, η and the higher clauses) makes E an equivalence of (∞,ω)-categories, with Λ on cells inverse to E on cells. β on cells says that E(Λc) is c conjugated by the boundary β cells, which are invertible. So if c is invertible in Cone(W), then E(Λc) is invertible, and so is Λc, because an equivalence reflects invertible cells.
2. *Cells of Cone(W) are invertible componentwise.* Cone(W) is a lax limit of hom-(∞,ω)-categories: over the models of Δ along their strong morphisms (the cone rule), and over the entries of Θ, with lax cotensors at the cells of Θ. A k-cell of a limit is invertible iff each of its images is: restriction Map(ℰᵏ, –) → Map(Dᵏ, –) is the inclusion of a union of components (the invertible k-cells), both functors preserve limits, and a limit of such inclusions is the inclusion of the points whose images all lie in them. In each lax cotensor Fun^lax(Dⁿ, –), a cell is invertible iff its adjunct inverts every atom x ⊗ τ_k, naturality components included (`notes/conjectures/answered/lax-functor-invertibility-2026-12-14.md`, Q1, verified). Those atoms are the top components of the cell at the entries of Θ.
3. *The components are the body cells.* At a model σ the component of c is c[σ]. `c inv` over Γ, Δ means it is invertible at every model, by soundness of the other rules and stability under substitution.

So Λc is invertible. Functoriality of Λ is not used.

**Status.** Soundness: **proved on paper** (above, relative to BREP's semantics, ledger E11/S52, and the verified Q1). **Agda-checked**:
- *The clause in the binder kernel's mark judgment* (`Binder/LamInvMark.agda`). It is HeadMark extended by (LAM-inv): the bound variables read the marks of their telescope entries. The judgment contains HeadMark's and equals it when no occurrence is Λ on cells. It satisfies the kernel's stability hypotheses (MarkVar, MarkRen, MarkSub).
- *The BREP instance* (`Binder/LamInvMarkExamples.agda`). Λ on a cell body at pt is covered, and Λ on cells at a general Θ is not encoded there. The instance has positive and negative examples, typed by the certified checker.
- *A 1-categorical version of steps 1–2* (`Binder/LamInvSound.agda`). A functor that is full and faithful onto Λ's image, with Λ as the chosen preimage, sends isos to isos through Λ. A map of lax cones over a graph of functors with iso components is an iso. Step 1's equivalence is assumed there rather than derived from Brep.agda's syntactic η on cells. Step 2 at higher naturality components, and step 3, are on paper only.
- *The checker* implements the clause behind `--lam-inv` (`notes/kernel-checker.md` K4).


### Lifts of invertible cells (LIFT-inv)

Six primitive formers state their universal property as lifts against a comparison R : X → Y, in the shape of chapter 7's LIFT schema (§7.1). A lifting operation v : u → u′ comes with invertible cells that exhibit R v as a given θ, up to conjugation by the former's invertible comparison cells on the boundary. One clause covers all of them:
```
(LIFT-inv)   v a lifting operation at θ,   θ inv   ⟹   v inv
```
Here θ and v are cells of the homs X and Y: for FULL, α is a cell of 𝒦(W, L) of dimension ≥ 1 and not a map. A lift of a map is not covered.

The lifting operations form a fixed syntactic list, so `inv` stays decidable:
- BREP's Λ on cells, for E : 𝒦(W, ∀Δ.Φ) → Cone(W). This instance is (LAM-inv), which is kept as the named instance.
- FULL's ᾱ, for α inv (**(FULL-inv)**, chapter 6, §6.8).
- The lifts of the core's derived rules are derivations, not entries of this list: their marks come with their derivations (§6.9).
- The filler v of DESC_{k+1}, at every marking μ (chapter 9, §9.2). At a partial μ this uses that R_μ is mono, which follows from DESC's soundness: R_μ is the equivalence Fib(S) ≃ Desc^μ_cc followed by an inclusion (`marks-soundness.md` §11.2). The components of an inv v on ℓ^♮, the unit and ε^♮ (its "mates") are then inv by (INV-fac).
- The lifts of (G-abs) at levels ≥ 1 (chapter 6, §6.10). θ is a cell in the context Γ, g, and its premise is judged there. For example, η_f : abs(f|) ⇒ f is the lift of the `inv` cell β_{f|}, so it is `inv`.
- The fillers of (tr-lift) at levels ≥ 1 (chapter 9, §9.2). The LIFT₀ filler at a 2-cell is not covered: it is `inv` at a distinguished 2-cell by the derived (tr-cc).

FREE, INIT, colimits and the localisation of §9.7 are derived through BREP. Their lifting cells are Λ-terms, so (LAM-inv) covers them.

The premise θ inv is read in Y:
- If Y is a hom, it is the judgment, or evidence for it (§3.7).
- If Y is Cone(W), a category of diagrams or Desc^μ, then θ is a tuple of components, and θ inv means that every component is inv, comparison and naturality components included.

The clause has a marked premise, so non-collapse is unaffected.

**Evidence at premises.** The inv premises of FULL-uni (at ms ∋ inv), of (LAM-inv) and of (LIFT-inv) may be met by evidence (§3.7), as (GRPD-intro)'s are.

**Semantics.** **Proved** in `notes/marks-soundness.md` §11, Proposition 11.1 (independently checked, fixes applied). The rows (G-abs) and (tr-lift) were added on 2026-12-22 and follow by its case (a) (checked). There are two cases.
- If R lifts invertible cells at every level (BREP, FULL, DESC at full μ), the cells v with R v invertible are a postfixed point of coinductive invertibility: lift an inverse of R v, then lift the witness cells, which are again lifts of invertible cells. So by F1 they are invertible.
- If R is a monomorphism (DESC at every μ), the reflection argument of §10.6 applies.

In both cases, conjugation by the boundary comparison cells preserves invertibility. The componentwise reading of θ inv is step 2 of (LAM-inv)'s semantics above, together with reflection for the sub-category Desc^μ.

**A separate rule covers cocartesian lifts:** at a θ that is cocartesian but not invertible, the mates of the DESC filler v are inv by (DESC-cc) (chapter 9, §9.2; `marks-soundness.md` §11.2 (ii)). The filler itself of a non-invertible θ is not inv.

**Status.** Sound: proved on paper. Agda:
- (LAM-inv) is encoded (`Binder/LamInvMark`).
- FULL's ⟨α⟩ (and the former SUB's ⟨β⟩) on cells are marked inv when β, α are, in the integrated kernel's own judgment (`Gray/MarksBGL` with a skip selector `lamSkip`; instance in `Kernel.agda`; examples `KernelLiftExamples`, including SUB's cases outside `consCase` (component form, or no premise), which `Binder/Sub` does not mark). The selected cell is judged by the whole judgment in its telescope context, and substitution and renaming stability are re-proved (`MarksBGLSubst`, `MarksBGLKernel`). Independently reviewed.
- (FULL-inv) is **Agda-checked** with (LAM-inv) in one judgment (`Binder/LiftInvMark`, a generalisation of `LamInvMark` with MarkVar, MarkRen and MarkSub; instance and examples over BREP + FULL in `Binder/LiftInvMarkExamples`). Independently reviewed. Like `LamInvMark`, it is a HeadMark-level judgment, without (FULL-mark) or the Gray coh rules.
- DESC is open (owner T1M). The SUB cases concern a former the kernel no longer has.

## 3.4 Recursive pseudo

The defined predicate ps* (§3.2) is the right notion of "pseudo" in the sense of P. An r-cell of Fun^lax(B, C) is strong iff its adjunct Dʳ ⊗ B → C inverts **all** mixed cells, including those on boundary faces (C1″, verified). A pseudo mark on a 2-cell (hd 1) is already ps*. For modifications and higher, the mark is needed on every cell: there is a modification between two strong transformations that is not strong (B = D¹, C = D³), so ps* on the boundary does not give ps on the cell.

(PS-fac) and (OP-ps) take top-only ps premises (§3.3). ps* is not needed for propagation: a cell of Fun^lax(X, D) is invertible iff its adjunct inverts the cells x ⊗ top (Theorem 2.2′), so ps in the sense of the judgment is "pseudo at the top", and Proposition 2.4 proves the rules sound with it. ps* remains the notion of P, used to state the pseudo hom, and it is defined from ps (§3.2).

**Status.** C1″ **proved** (verified researcher answer, `notes/conjectures/gray-vs-cartesian.md`). Theorem 2.2′ **proved** (verified researcher answer, `notes/conjectures/answered/lax-functor-invertibility-2026-12-14.md`), and the rules use ps premises (ledger S47). **Source:** `notes/invertibility-markings.md` §1.3, §2.

## 3.5 Pseudo = L + marks

**Theorem 3.5.1 (semantic half).** The ∞-category of oriented (∞,ω)-categories whose composition maps invert all mixed cells is equivalent to the ∞-category of Cat_ω-enriched ∞-categories, by change of base along the comparison A ⊗ B → A × B.

*Proof outline.* Precomposition with A₁ ⊗ … ⊗ Aₙ → A₁ × … × Aₙ is a monomorphism on mapping spaces whose image is the maps inverting all mixed cells (induction with Gray and cartesian currying, and Fun → Fun^lax an inclusion, Gepner–Heine Thm 4.1.9). So the cartesian ∞-operad is a sub-∞-operad of the Gray one, and enriched categories are algebras (Gepner–Haugseng).

**Theorem 3.5.2 (syntactic half, given SSC).** There is a translation of CaTT terms into L⁺ (L with every variable of hom-dimension ≥ 1 marked ps) that preserves types, commutes with substitution up to an invertible cell, and is essentially surjective up to invertible cells. Composites translate to the ∂⁻-layering, and CaTT's interchanger to the inverse of L's (available by (PS-fac)). The key step is a relative coherence lemma: two parallel L⁺ terms whose strict images agree after collapsing U(Γ) → Θ₁ × … × Θₙ are connected by an invertible L⁺ term. SSC is prescribed-boundary fullness of ordinary CaTT on finite strong-Steiner contexts, which is RC_id(∞) of chapter 5, §5.1.

**Status.** Theorem 3.5.1 **proved**. Theorem 3.5.2: **proved** given SSC (verified researcher answer; two independent reviews checked every appendix line by line). The relative coherence lemma holds in every dimension: the strict interpretation of L⁺ syntax on each hom of a pasting context is a globular trivial fibration (fifth round), and with the fourth round this gives the translation and its essential surjectivity (ledger E5; `notes/conjectures/answered/gray-catt-invertible-mixed-cells-r5-2026-12-15.md`). **Source:** `notes/invertibility-markings.md` §3.

## 3.6 No marks for inner interchange

The kernel has no mark that makes interchange inside an object an equation, because in L it is one already (chapter 2). The clauses of §3.3 are exact (Proposition 6.1 of `notes/design-decisions.md`). The marks that a core with directed inner interchange needs (`iord`, `split_F`, `ord`) and their rules belong to the studied alternative, `notes/archive/uniform-l-alternative.md`.

## 3.7 The form of the marks, and saturation

The marks are proof-irrelevant judgments. This form was compared against an equation-free invertibility type (ICaTT without equations), marked arrow types, complicial thinness and modes in `notes/marking-alternatives.md` (ledger S17).
- **What is forced.** Pseudo is a property of lax cells (Theorem 3.5.1), so marks rather than a second sort of cell. C1″ forces strongness to be read on every boundary, which the defined predicate ps* over `ps` expresses (§3.2); it needs no judgment of its own. `grpd_k` is a mode on objects in any form.
- **What is a choice.** Proof-irrelevant judgments rather than evidence terms.
- **Its cost.** `inv` is not *saturated*: it is not closed under ICaTT's inv-intro. In Γ₁ = (x : a → b)(y : b → a)(l : y;x ⇛ 1)^inv(r : x;y ⇛ 1)^inv, x is invertible in every model, but x is not derivably inv (**Agda-checked**, `Gray/MarksSaturation.agda`). In fact no 1-cell a → b is derivably inv (**proved** on paper). One dimension up, the naturality cell of a lax transformation at such an x is invertible in every model and not derivably so (**Agda-checked**).
- **Theorem (saturation vs decidability).** No sound judgment on raw terms is decidable, uniformly in Γ, if it contains the marked variables and the coherence-case cohs and is closed under inv-intro, (OP-inv), (INV-fac), (DES) and (DES-inv). This holds already for one object, 1-cells and inv-marked 2-cells. **Proved** (`notes/marking-alternatives.md` Theorem 3.3), by reduction of the unit problem of finitely presented monoids (Narendran–Ó'Dúnlaing–Otto 1991).

**The evidence layer.** *Evidence* for a mark is a finite term, a witness that the cell is invertible (or pseudo), which the checker verifies. `t m by e` says that t has the mark m by evidence e. This is the (S-intro) and (S-sub) part of the scheme rules (§3.9), written out for Inv. In evidence that is an argument of a term, every cell is written with its type (chapter 1, §1.1, "Displayed boundaries"). The grammar omits these types.
```
e ::= !                                   the judgment itself (ICaTT's evidence erased)
    | inv(t; s, s′, l, r; e_l, e_r)        inv-intro: l : s ; t → 1, r : t ; s′ → 1
    | can(coh[γ]; {i ↦ e_i}; {g ↦ e_g})    arguments, and top generators g, upgraded by evidence, fed to §3.3 and, for α ps, to (PS-fac)
    | rel(p; d; e)                         t : W-cell into S of level ≥ k, p : S → T with its relative grpd_k datum d (§9.3), e evidence for t ▹ p
    | dinv(e)                              (DES-inv) at evidence: for linv(e), rinv(e), where e is evidence for an inverted cell
    | dλ(e) | dρ(e)                        (DES) at evidence: for λ(e), ρ(e)
Γ ⊢ t inv by e
```
*The generator form of `can`* (ledger S90(o); `notes/object-marks-as-data.md`, checked in `notes/reviews/object-marks-as-data-check-2026-12-22.md`). A key g is a top generator of 𝔉(Δ). The term g[γ] is fixed: coh_{Δ_g, A_g}[γ|_{Δ_g}], with Δ_g ⊆ Δ the sub-pasting context of g's factors and A_g the type of g in it. The checker computes it, and e_g is checked as evidence for that term, never for a term the user supplies. Each keyed generator gets an inverse in F(Δ, μ_γ), as an `inv` variable does. This is sound, because the factorisation argument needs only that the image of each inverted generator is invertible, which e_g gives. *`rel` is derived:* with the relative datum d, a vertical θ (p θ `inv` by e) transposes to the vertical cells V of §9.3 through the comparison p θ ≅ d_B(−) built from e's inverse data (step 1 of `notes/collage-rule.md` Prop. 3), and then relative Lemma U, T0 and GT′ give θ `inv`, as for use_k.
*Destructors at evidence (`notes/grpd-datum.md` §3.1, "Lemma C with evidenced P, P′", independently checked).* For every evidence e with Γ ⊢ t inv by e, the inverse data of t exist and are inv by evidence:
- For e = inv(t; s, s′, l, r; e_l, e_r), they are its own components: linv(e) := s, rinv(e) := s′, λ(e) := l by e_l and ρ(e) := r by e_r.
- For every other form (!, can, rel, dinv, dλ, dρ), they are the (DES) operations t⁻ˡ, t⁻ʳ, λ_t, ρ_t at t, whose premise `t inv` is met by e.

Then Γ ⊢ linv(e) inv by dinv(e) and Γ ⊢ rinv(e) inv by dinv(e), and Γ ⊢ λ(e) inv by dλ(e) and Γ ⊢ ρ(e) inv by dρ(e).
- The check is structural. At e = `!` the four operations are the judgment's own (DES) operations. When t is `inv` only by evidence, linv(e), rinv(e), λ(e), ρ(e) are new terms that carry e, so the checker never has to search for evidence. Two evidences for t give terms joined by an `inv` cell, not equal terms.
- It is sound, because the inverse of an invertible cell is invertible and the (DES) cells are chosen invertible (marks-soundness §3, (DES), (DES-inv); in C by §12.4).
- With it, conjugation evidence for `inv` is admissible: from θ inv by e_θ and t inv by e, t′ is a composite of t with θ and with linv(e_θ), so it is inv by `can`.
- It also stops Lemma C with evidenced P, P′ from running into the §8 regress.
- **Agda** (`Gray/MarksGDesEvidence`, examples `MarksGDesEvExamples`; honesty review PASS WITH FIXES, applied): dinv, dλ and dρ for inv-intro evidence, and conjugation evidence for `inv` in the parallel case of (S-conj). Not encoded: heads linv(e) for the other evidence forms, the cylinder case, and substitution stability.
*No rule for infinite towers.* An earlier version had a certificate `clock` for one pattern of infinite towers of inverses (two directed cylinders whose composite is invertible). It was removed on 2026-12-23 (ledger S95): no derivation used it, and it is false in the inductive (∞,ω)-categories (`notes/inv-certificates-uses.md`; the rule and its soundness proof are in `notes/marking-alternatives.md` §10).
`rel(p; d; e)` says that t is invertible because its image under p is. It is a derivation from the relative datum d (above), and its check is structural, since the evidence names p and d. Evidence `!` is the judgment, by definition. Evidence is checked structurally, and the new terms it introduces are type-checked, so the layer is decidable. It only adds derivations, so everything §3.3 derives is kept. It is used where a judgment needs a cell that is invertible by data: substitution into a marked variable (the "equivalence certificates" of CaTT_lim) and the premises of the propagation rules. Destructors on evidence follow ICaTT without equations. The judgment's own t⁻ˡ is linv(!).
- **Agda-checked** on the kernel's judgment `Gray.MarksG` (`Gray/MarksGSaturation.agda`, examples `MarksGSatExamples`, ledger S72; `Gray/MarksSaturation.agda` is the full-support original): the checker with inv-intro in every dimension (`invN`, agreeing with the dimension-1/2 forms; a 3-cell example), and the two examples (ledger S21 (a)). The module also has the removed `clock`.
- **Proved on paper**: soundness, for well-typed evidence (the Agda checker type-checks the evidence terms).
- **Open**:
  - **No complete certificate language exists in L** (verified researcher answers, `notes/conjectures/answered/invertibility-certificates-r2-2026-11-23.md` and `-r3-2026-11-23.md`; `notes/marking-alternatives.md` §§9–10). A finite marked computad has an invertible 3-cell that no finite certificate reaches. More strongly, invertibility in free L-models is not recursively enumerable. Nonhalting reduces to it, even for one fixed computad. So no decidably checked evidence language is complete, and no maximal one exists. `inv` and the evidence layer are decidable sufficient criteria, permanently incomplete in L, as principle 0.6 allows; in P they are complete. A development that needs a cell outside them declares it `inv` as a hypothesis.

**`ps` is declared, never certified from data.** Freely attaching a generic cell y before t makes y ⊗ t invertible iff t is invertible (Ara–Maltsiniotis B.6.5–6; verified researcher answer, `notes/conjectures/answered/invertibility-certificates-2026-11-23.md`). So in a context without `ps` or `grpd_k` marks, a term that is pseudo in every model is invertible in every model (`notes/marking-alternatives.md` Prop. 8.2). The evidence layer therefore has no Ps-intro rule: pseudo-ness enters only through declared marks, (PS-fac)/(OP-ps), and invertibility ((INV⇒PS)). **Proved**, from the verified answer.

**Conjugation evidence for `ps` (ledger E11 (B2)).** Pseudo-ness does transfer along an invertible cell, which is not certification from data, since the premise is already `ps`:
```
Γ ⊢ t ps by e ::= !                    the judgment itself
               | conj(θ; e_θ, e′)      θ : t ⇛ t′ or θ : t′ ⇛ t, Γ ⊢ θ inv by e_θ, Γ ⊢ t′ ps by e′   (derived)
               | inv(e)                Γ ⊢ t inv by e,  hd(t) ≥ 1     (INV⇒PS at evidence)
```
`conj` is not a form of its own in the kernel: it is notation for ind at the type "the target is `ps`" ((S-conj), §3.9). The check is structural. θ is type-checked with t or t′ as a boundary, e_θ by the inv layer above, and e′ recursively. So the layer stays decidable and adds no term. It is used wherever a `ps` premise is read: the `ps` premises of (PS-fac) and (OP-ps) (through `can`, whose upgraded arguments may now carry ps evidence) and FULL's mark premises at ms ∋ ps. Without it, nothing derives `ps` for an unmarked t that is equivalent to a `ps` cell (for example a variable). With it, FULL at `ps` is invariant under equivalence inside the kernel, which the span translation of C5⁺ needs (`reviews/c5plus-gluing-fourth-reading-2026-12-22.md` §3.2). Restricting FULL to conjugation-closed marks instead would lose generality. **Sound** (`marks-soundness.md` §5, by repleteness of the ps reading, `full-any-mark.md` Lemma R item 2). Prop. 8.2 is unaffected: in a context without `ps` marks there is no `ps` evidence for conj to start from. **Agda-checked** on the kernel's judgment `Gray.MarksG` (`Gray/MarksGPsEvidence.agda`, examples `Gray/MarksGPsEvExamples.agda`, independently reviewed): conj, ps evidence fed to (PS-fac)/(OP-ps) through `can`, conservativity over the judgment; an unmarked β with θ : β ⇛ β′ inv and β′ ps is ps by conj, and the interchanger α ⊗ β becomes inv. FULL's premises with ps evidence are not encoded (the kernel fragment has no FULL).

**Rejected forms.** Marked arrow types need subtyping, or they duplicate every coh by its annotation. Complicial thinness replaces `coh` rather than marking it, and its saturated form is undecidable by the theorem above. Modes on objects or 1-cells cannot carry cell-level marks: two lax transformations between the same functors can differ in being pseudo. A mode on the hom amounts to a marked arrow type or a second kind of 2-cell.

## 3.8 Open surface questions

**Q3.1. Where marks are written.** The kernel has no defaults: every mark a derivation needs is a declared mark or derived by §3.3.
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

**Q3.2. Whether the surface offers a `pseudo` abbreviation.** The kernel has the judgment `ps` only; ps* is defined from it (§3.2).
- *Option A: offer `pseudo` as notation for ps on a cell and on the cell variables of its iterated boundaries.* Matches the meaning in P and saves writing the boundary marks; elaborates to kernel `ps` marks.
- *Option B: no abbreviation; the user writes `ps` on each variable.* Nothing hidden. Worked example: a pseudo modification m : β ⇛ β′ between lax transformations is declared `ps` in either option, and its naturality cells α ⊗ m are derivably invertible (ledger S47). Under A, `pseudo` on m would also mark β and β′, which is a stronger hypothesis and a weaker theorem.
- **Decision (evidence: `notes/surface-decisions.md`):** Option B (no abbreviation). No vignette needs boundary marks beside a top `ps`, and the rules read `ps` on the top cell only (S47), so A would only weaken statements.

**Q3.3. How object marks are supplied.** The object marks are `grpd_k`, `trunc n` and `linv_p`. Whatever the surface does, the kernel context it produces carries every mark on its variable, so a mark is always a hypothesis of the statement proved. Files carry no meaning, so no option is a per-file default (chapter 0, §0.1).
- *Option A: per object declaration* (`(C : ⋆)^{grpd_1}`). Precise.
- *Option B: the surface infers the weakest marks a proof needs* (§0.5 allows inferring marks). It writes each inferred mark into the elaborated context, and the user can ask to see it. Nothing is assumed that the proof does not use. Inference has to be decidable; it needs no conservativity proof, since the kernel checks the declaration in the elaborated context with the inferred marks (§0.5). An error appears only when a needed mark contradicts a declared one.
- *Option D: sections.* A delimited block `begin S … end S` declares assumptions (variables with their marks) once. Each declaration inside is elaborated with those assumptions prepended to its context, and after `end S` it is stated with them as ordinary hypotheses. A section is explicit syntax with a visible scope, so it is compatible with files carrying no meaning (§0.1), and its elaboration is context extension, so conservativity is immediate. Design point: whether a declaration receives every section assumption or only those its statement and proof use (the Coq-style choice, more general by §0.4). With used-only scoping, D composes with B, which can further weaken the marks of the variables used.
- *Worked example.* A lemma that a lax transformation into C is pseudo needs C `grpd_2` (by use_k). Under A, the author writes `(C : ⋆)^{grpd_2}` in the lemma. Under B, the surface infers it and shows it in the elaborated statement. Under D, the author writes it once in a section, and a second lemma in the same section that uses no invertibility at C is still discharged with the mark unless D is combined with B.
- *Comparison by generality (§0.4).* A statement is more general the fewer marks its context carries. A is as general as the author's care. B is the most general by construction. D with used-only scoping drops unused assumptions but keeps every declared mark on the ones used, so on its own it sits with A.
- *What B needs.* The object marks form a lattice ordered by the entailments of §3.2, and every rule is monotone in the marks, so the assignments that make a proof check form an up-closed set and its minimal elements are computable, though naively exponential in the number of objects.
- **Decision (evidence: `notes/surface-decisions.md`):** A plus D with used-only scoping, with B used only as a lint and an on-request report, not as inference. Measured with `kcheck --infer-marks`: 15 of the 20 vignette checks that need marks have between 2 and 6 incomparable minimal assignments, so there is no weakest marking for B to infer, and the choice among them would be the author's theorem. `kcheck --lint-marks` finds no written mark in the vignettes that can be dropped or weakened. Sections are implemented in the checker (`section S (…) … end S`).

## 3.9 Marks as declared towers (schemes)

An `inv` mark is a finite name for an infinite tower: (DES) gives the first level, and the marks on λ_t and ρ_t give the rest. It never touches the side condition. So it is one instance of a general form, a **scheme**: a finite marked context extension over a generic cell of dimension n, suspension-stable, read coinductively. A scheme is written inline in the mark, like μΔ in chapter 9, so files carry no meaning.

**No scheme marks its own ∀-parameters** (S1 of `notes/reviews/mark-schemes-9-5-prime-items-3-6-check-2026-12-22.md`, PR 2409). The names of one declaration, mutual ones included, may occur as the marks of ∃-clauses and as the scheme R that a ∀-clause "∀ δ : Π, s carries R" concludes. They occur nowhere else: not in the parameter context Π (as a mark or inside a type), not in the type of an ∃-clause, not in the term s, and not inside a former in these places, such as the marks of a FULL or a marked variable of a bound context (`notes/scheme-declarations.md`, where the condition is shown to be enough). *Why:* P(t) := ∀ (y : u → v)^P, (c : y → t)^inv. t Inv has no towers at a non-invertible t (no family of sets or spaces satisfies its defining equation, by Curry's argument), so the tower semantics fails, although the kernel derives nothing from it since ∀-clauses have no intro. Ps, Grpd_k, Trunc_n and dist satisfy the condition. For `cocart`, (CF-wh) is dist-pres, whose parameter is marked dist, a name of the same declaration; it is read as a two-stage declaration: the towers are formed without (CF-wh), dist is defined from ε^♮ alone, and then (CF-wh) is imposed (chapter 9, §9.2; `notes/kernel-soundness.md` §45).

**Former schemes on a generic map** (second class; ledger E29, `notes/reviews/fib-finite-form-check-2026-12-22.md` F1). A former scheme is declared over a generic map p : E → X between object variables. Its clause types may apply the kernel's formers to E and X (limits, cotensors, commas, homs), and it is not required to be suspension-stable: it has no meaning on a cell between maps W → E. Names may be declared mutually. The instances are `cocart` and `cart` (chapter 9, §9.2).
- The generic rules (S-mark), (S-proj), (S-∀), (S-sub) and (S-conj) apply. (S-conj) needs the formers in the clause types to act on `inv` cells, which is (Core) of `notes/reviews/cyl-ind-check-2026-12-22.md` §5 (F7).
- (S-coh₁) does not apply. At p = 1_X a clause cell such as ℓ^♮ is a former-level map, not a coherence-case coh.
- A clause that marks a constructed term, with no parameters (for example "p_{x,y} cart"), is a *parameter-free mark clause*. It counts as a ∀-clause with an empty parameter list. (S-intro) extends to it, because Prop. 8.2's obstruction concerns generic-cell intros and does not arise without parameters (F2).
- Theorem 9.5 extends: the index becomes 𝒩 × Map, each clause's position object is the hom of the model between the interpreted former objects, and formers are interpreted functorially in every model the kernel uses, so the clause functor is still polynomial (`notes/mark-schemes.md` Theorem 9.5, *Former schemes*).

```
Inv(t : u → v)  :=  ∃ s, s′ : v → u.  ∃ l : s ; t → 1_v [Inv].  ∃ r : t ; s′ → 1_u [Inv]
Ps(t)           :=  ∀ y with hd(y) ≥ 1 composed before t.  (y ⊗ t) [Inv]      (ps* is defined from Ps, §3.2)
Grpd_k(C : ⋆)   :=  ∀ t with 0-target C and hd(t) ≥ k.  t [Inv]       (defined as a cotensor datum, below)
Trunc_n(C : ⋆)  :=  ∀ u, v parallel cells into C of level ≥ n + 1.  ∃ f : u → v [Inv]      (defined, below)
```

**Generic rules.**
- (S-mark) A marked variable carries its scheme.
- (S-proj) Projections onto the ∃-clauses: for Inv these are (DES). On evidence built by (S-intro), a certificate or (S-coh₁) at coh₁(u), the projection πᵢ(t; e) is defined to be the recipe's clause cell (at ind evidence, see (CYL-ind) below), as linv(e) := s in §3.7. It is a head only at neutral evidence, such as a marked variable. (The gluing for C5⁺ needs this for proof-relevant schemes: `notes/reviews/kernel-soundness-39-6-and-trunc-filler-check-2026-12-22.md` §2.)
- (S-intro) Clause cells with evidence for their marks, parameter-free mark clauses included, when P has no ∀-clause with parameters (a finite list of cells proves nothing for such a clause): for Inv this is inv-intro (§3.7).
- (S-∀) Instances of ∀-clauses: for Ps this is (PS-fac), for Grpd_k it is use_k, and for Trunc_n it is (T-fill) and (T-ctr) of chapter 9, §9.1, which are derived from Trunc_n's definition. In general ∀-clauses have no intro (`notes/marking-alternatives.md` Prop. 8.2: for Ps a generic-cell intro collapses into Inv). **The two defined schemes are an exception (`notes/grpd-locality.md` §9; ledger S51(d)):** each has a one-level ∀-intro from a generic witness, which is a substitution into its definition (below). (GRPD-intro): from a term giving inverse data for a generic hom-dimension-k cell α of 𝒦(X, C), with X : ⋆ generic, conclude C grpd_k. (TRUNC-intro): from C grpd_{max(n+1,1)} and a term giving an invertible filler for generic parallel level-(n+1) cells of 𝒦(X, C), conclude C trunc n (n ≥ −1). These are sound in Cat_ω (sketch, independently checked: one level suffices by genericity in X and completeness). Checking an instance is type checking in an extended context. The per-former h-level clauses of chapter 9 (§9.1) stay as syntax-directed shortcuts and are admissible from these intros (sketch).
- (S-sub) Substitution into a scheme-marked variable supplies evidence (S21(c)).
- *Primitive heads* (F9). Some rules conclude a mark with an evidence head of their own: DESC₀ (gp^μ_Γ(e) cocart), (LOC-fib), and DESC^− (cart). DJ-cocart_L (π_a cocart, chapter 9, §9.4) has no head of its own: its conclusion is an instance of the comma certificate (`notes/former-certificates.md` §5). (S-proj) on such a head is defined as the rule's outputs, at each level. They are interpreted row by row (`notes/kernel-soundness.md` §45).
- (S-coh₁) (ledger S66). When P passes the **generic check**, the generic identity carries P: 1_u P by coh₁(u). The check asks that P have no ∀-clause at all, neither one with parameters nor a parameter-free mark clause, that its base be a disk, and that at the generic identity t₀ = 1_u over Dⁿ⁻¹ each clause cell can be chosen as a coherence-case coh over Dⁿ⁻¹, recursively for the schemes the clauses name anywhere, inside formers included. (The first condition is needed. P(t : u → v) := ∀ (w : ⋆), (z : v → w). z Inv has no clause cell to check, and coh₁ for it would make every z `inv` (`notes/scheme-declarations.md` §5.3). A parameter-free mark clause has no clause cell either: P(t : u → v) := (u ; 1_y) Inv, at n ≥ 2, would make every (n−1)-cell `inv` (`notes/reviews/scheme-declarations-check-2026-12-23.md` §1).) For any other coherence-case κ : p ⇒ q, its P-evidence is conj along the cylinder from 1_p to κ (sides 1_p and κ, the unitor as filler) of coh₁(p). That conj is ind, by (CYL-ind) below.
  - Theorem 9 (`notes/cylinder-induction.md` §5, argued) compares the evidence of any two coherences by refl and ind.
  - At coh₁(u) itself, the projections are the recipe's coherences.
  - Inv's evidence at coherences stays primitive, by (COH-inv) and (OP-inv), so the definition is not circular.
  - The generic check: proved on paper; Agda-checked on examples (`Gray/MarkSchemes.agda`, evidence `cohS`, to be re-encoded at 1_u). The simpler condition "every scheme whose clause types are built from t and earlier clause cells" is false: an arrow from the target of t back to its source fails at 1_f (`notes/mark-schemes.md` §8.2, §9.1).

**What stays specific to Inv.**
- *Closure.* Inv's closure rules are (COH-inv), (OP-inv), (INV-fac), (INV-obj), (DES-inv) and (PS-fac). Closure is a theorem about particular schemes, not about all of them: idempotent structure is not closed under composition.
- *Closure for user schemes.* No decidable closure criterion exists (verified researcher answer, `notes/mark-schemes.md` §8). A user scheme gets a closure rule only through a closure certificate (a finite postfixed family of paste templates with recipes, §9.2 there).
- *Certificates: one format* (ledger E29, S91; `notes/reviews/former-certificates-check-2026-12-22.md` §6, PR 2331; `notes/property-certificates.md`).
  - A *certificate* is a finite set of templates. Each template has three parts:
    - a generic context Θ of generic data with their marks;
    - a conclusion "s carries Q", for a term s over Θ;
    - a recipe: terms over Θ for Q's ∃-clauses, and a member for each clause mark. A member is a template instance (possibly suspended), a coherence-case cell, a generic cell's own clause cell, or one of these moved along named limit comparisons. A former is not applied to an instance: if a recipe needs the base change of an instance, the template carries a generic base map (`notes/reviews/fixed-marks-kernel-check-2026-12-23.md` §§2, 3).
  - *What Q may be* (`notes/mark-schemes.md` §9.2; Theorem 9.5′ item 6′, S3). No ∀-clause of Q has parameters. A parameter-free mark clause of Q needs a member, as an ∃-clause's mark does. At `cocart` and `cart` the recipe also gives `dist-pres` ((CF-wh)), as a member over Θ and that clause's parameters. Without this condition P(t) := ∀ z. z Inv would be certified by an empty recipe, and (S-∀) would make every z `inv` (`notes/reviews/proof-versus-spec-conditions-2026-12-23.md` §2, F3).
  - *Guardedness.* An instance of a template that the certificate is defining occurs only as a member itself, never inside other evidence (the grammar of (CYL-ind) below, "Certificates"). In particular no projection and no (S-∀) is applied to it. Otherwise the template "u is `dist-pres`" would fill its own clause.
  - The certified family is the greatest fixed point of the templates. Checking a certificate is type checking plus the mark judgment over finite contexts.
  - *Closure certificates* conclude that s carries Q at every instance.
  - *Property certificates* are instances of the same format. For a user scheme P, let ≈_P be the comparison scheme on pairs of P-evidence: its ∃-clauses are the cells ζ_i of a cylinder from e to e′, and its clause marks are `inv` on each ζ_i. A property certificate for P is a certificate with one template:
    - Θ := Δ_P², the doubled context, with generic evidence e and e′ for one generic P-cell;
    - conclusion: (e, e′) carries ≈_P;
    - recipe: the ζ_i, with `inv` members;
    - condition on the clause marks (`notes/property-certificates.md` (PC-mark), (PC-∀)): every scheme that marks an ∃-clause of P, or is the R of a ∀-clause of P, is itself a property, built in or certified. Mutually declared schemes may cite each other, as a greatest fixed point. Without it, a P whose only clause is "t carries R" would be certified with an empty recipe, for a proof-relevant R too (`notes/reviews/proof-versus-spec-conditions-2026-12-23.md` §2, F2).
  - **(PROP)** One rule reads the side condition "P is a property" from a certified template for ≈_P at the generic pair. That condition is used by FULL and by (CYL-ind)'s exemption above. (PROP) adds no term.
  - *Why supplying q from the certificate is sound* [argued; checked in D and the gluing, PR 2356]. The certificate gives, uniformly in the pair, an `inv` cylinder between any two pieces of P-evidence for one cell. A uniform section of the path space over all pairs makes the space of P-evidence contractible whenever it is inhabited. So at a certified entry, the comparison q is determined up to contractible choice, and supplying it as the certificate's instance at (conj(c; e), e′) loses nothing. E_δ stays a based path space. This holds in D and in the marked gluing, for nested and mutual certificates and under substitution. **In C's own interpretation it holds only for tower-free certificates** (X1), so (CYL-ind) at certified entries has the same scope as (CYL-ind) in general (Soundness, below). It rests on the gluing reading of certificates (S91 §3).
- *Cylinder induction (CYL-ind)* (ledger S66; `notes/s-forall-nat-draft.md` §6, reviews `notes/reviews/cyl-ind-check-2026-12-22.md`, `cyl-ind-final-text-check-2026-12-22.md` and the attack of PR 2221). (S-conj) and the naturality of ∀-instances are derived from it.
  - *Cylinders.* A k-cylinder c : δ ⇝ δ′ of parameters Π is a cylinder of substitutions (cells of the lax cotensor), all of whose cells are `inv`, by any evidence. It may be a variable. There is no tower restriction, so the rule has the scope stated under Soundness below.
  - *Comparison of evidence.* At every entry of Π marked by a scheme Q, c carries q : e ≈_c e′ between the Q-evidence at its ends. ≈_c is a judgment that may be declared in a telescope. Its **only** introduction rule is refl_e : e ≈_1 e. It exists at every level: for Θ : c ⇒ c′, q ≈_Θ q′, with refl. An entry that is itself a comparison is compared one level up. **Certified entries** (X4 of `notes/reviews/prop-exemption-check-2026-12-22.md`, PR 2356). If Q has a property certificate (below), q is not free data. It is **supplied** as the certificate's instance q := cert_Q(conj(c; e), e′), so the checker has a term to type, and substitution stability is syntactic.
    - *Certified:* every built-in mark, and every user scheme with a checked property certificate. Inv and Ps pass the format by their built-in rules (S91 check). Grpd_k, `linv_p`, Trunc_n and the gap mark `mix` have certificates in `notes/object-mark-certificates.md` (checked, `notes/reviews/object-mark-certificates-check-2026-12-22.md`). Those of Trunc_n for n ≥ 0 rest on the upward step for `grpd_k` (K2′), relative to Lemma F.
    - *The gap mark.* `mix` is certified as the scheme "□_t carries Inv", for one term □_t := sq(t; ev, ev), the square at the universal arrows of the two blocks. By Lemma M there, t mix(P|Q) and □_t `inv` are interderivable, stably under substitution. The evidence of chapter 8, §8.1 is read as evidence for □_t `inv`: intro(e) by instantiating e at the universal arrows; conj(θ; e_θ; m) by (S-conj) along the square of θ; cut(m; s) as a cut of □_t if s goes into L or R, and by Lemma M if s enlarges P or Q; ! by Lemma M. Lemma M has the status of (MIX-intro) and C1′.
    - *Compared,* with q as free data: every other scheme, `cocart` and `cart` included unless certified. No other built-in mark is compared.
    - A semantic argument that Q is a property certifies nothing. Otherwise the gluing has no argument for the `inv` that ind would give (attack, PR 2221).
    - *Not circular* (X3): conj(c; e) is ind at "the target carries Q", whose computation at refl needs only e. The comparison that the certificate supplies is at the transported entry, which is the one being built.
  - *The rule, at one entry* (ledger S66, S89(h), (i)). The rule is stated for a single entry: Γ ⊢ a : B, and the telescope E_a := (b : B, c : a ⇝ b, q : e ≈_c e′). Here c is an `inv` cylinder over the identity of the boundary of B, that is, a cell a → b up to unitors. q is present if B's entry carries a scheme or is itself a comparison, and it is supplied by the certificate at a certified entry. This is the based path space at one cell. If the entry has no free q, the form with a cell c : a → b is equivalent (`notes/cylinder-induction.md` §1.1).
  - *What follows for telescopes.* The form below, for a telescope Π, is **derived** in every case from the rule at one entry, by induction on the entries (`notes/cylinder-induction.md` §1.1, Proposition 0; checked in `notes/reviews/cylinder-induction-prop0-second-check-2026-12-22.md`). An object mark on an entry is certified, or is read as the entries of its datum (§3.2, chapter 9 §9.1). At an entry with a gap mark, the proof moves the `inv` evidence of □_x in place of the mark, by Lemma M (above; checked in `notes/reviews/object-mark-certificates-check-2026-12-22.md` §8). So the rule itself has one entry only. The Rocq encoding uses the one-entry form with a cell c : a → b (PR 2279), which reaches the telescopes without free comparisons.
  - *The form for a telescope* (derived). Let E_δ := (δ′ : Π, c : δ ⇝ δ′, q⃗).
    ```
    Γ ⊢ (δ′, c, q⃗) : E_δ     Γ, E_δ ⊢ A     Γ ⊢ d : A[δ, 1, refl⃗]
    ─────────────────────────────────────────────────────────────  (CYL-ind)
    Γ ⊢ ind(A; d; δ′, c, q⃗) : A[δ′, c, q⃗]

    comp(A; d) : ind(A; d; δ, 1, refl⃗) → d      an `inv` cell (a comparison ≈_1 when A is a judgment of evidence)
    ```
    - A ranges over cell types, mark judgments, comparison judgments and cylinders of these. It may mention ind at the variables.
    - Nothing reduces. At a certified entry there is no comp, and none is needed.
    - ind carries every mark of d. For `mix`, this rests on the mark being replete (`notes/kernel-soundness.md` §39.4).
    - Side condition, relative to E_δ: no part of A that depends on δ′, c or q⃗ is a gap mark. An object mark is its datum (§3.2), so it moves along a change as cells do. Opaque names are tracked by a flag in their interface, which records whether the body meets this condition. The condition is decidable and stable under substitution.
    - Certificates: a member is `plain e` or `inst j σ`, with e and the evidence in σ complete. ind is complete evidence, so `inst` never occurs under it. Finished fixE may occur anywhere, also in the cells of c (agrees with `notes/kernel-soundness.md` §39.6).
    - ind binds E_δ in A. Like the other binding formers, it may occur in the substitution of a coherence, and never in its context or type (chapter 1, §1.4).
    - Lax cylinders are excluded. The action of formers along `inv` cylinders ((E-act)) is a consequence, not a premise.
  - *Projections and instances at ind evidence.*
    - πᵢ(ind(A; d; …)) := ind(Aᵢ; dᵢ; …). Here Aᵢ is the i-th clause type with the earlier clause cells replaced by these projections, and d₁ := π₁(d). For i > 1, dᵢ is the lid of πᵢ(d) along the `inv` cylinder of the earlier comp cells (Lemma F, `notes/mark-schemes.md` §9.6). If clause i is marked Q′, its evidence is ind at "clause i carries Q′", with base πᵢ(d)'s evidence moved by conj.
    - inst(ind(A; d; δ′, c, q⃗), δ″) := ind(A_∀; inst(d, δ₀); (δ′, δ″), (c, ĉ), (q⃗, q̂)). Here δ₀ is δ″ moved back along c, entry by entry, ĉ : δ₀ ⇝ δ″ is the cylinder over c this gives, and q̂ comes from refl by (CYL-ind). If the clause's parameters do not depend on Π, δ₀ = δ″ and ĉ = 1.
    - These are definitions of terms. Projections are heads only at neutral evidence.
  - *Conjugation (S-conj), derived.* For t P by e and c : t ⇝ t′ a cylinder whose cells are `inv` by e_c, conj(c; e_c, e) := ind("target carries P"; e; t′, c, q⃗) gives t′ P. The parallel case θ : t ⇛ t′ with θ inv is c with identity sides on the boundary; the top cell is needed, since with identity sides and an arbitrary θ the conclusion is false. conj(1; e) ≈_1 e is comp. For `ps`, conj is ind at "the target is `ps`", with no comp, because `ps` is a certified entry. For gap marks conj is a rule of its own, at fixed inputs and output (chapter 8, §8.1), because A may not depend on the parameters through a gap mark. Its projections are the projections at ind evidence above, which agree with the transport of πᵢ(t; e) along c (`notes/mark-schemes.md` §9.6).
  - *Naturality of ∀-instances, derived.* For P with a ∀-clause "∀ δ : Π, s carries R" and P-evidence e, ind at the type of R-comparisons from conj(s(c); inst(e, δ)) to inst(e, δ′), with base from comp, gives the naturality cylinder at every level. The laws (C1)–(C5) are instances of ind (`notes/s-forall-nat-draft.md` §5.3).
  - *Soundness* [**hand argument; it rests on Theorem R, `notes/theorem-r-proof.md` rev. 4 (second-read, PR 2355; `notes/kernel-soundness.md` §§46.4, 47.1)**]. E_δ is a based path space, hence contractible, in the coinductively complete model and in D and the marked gluing over C (`notes/reviews/cyl-ind-check-2026-12-22.md` §1; §46). In C's own interpretation it holds for the kernel without the tower sources (§§46.1–46.2), the same scope that (S-conj) always had. It needs (Core): each former's interpretation is natural on the core of its parameters. That is argued former by former, and weakest for BREP with an open body and for ∀-clauses and certificates. A user scheme's ∀-clauses are read as natural sections (`notes/mark-schemes.md` Theorem 9.5′, §39.4).
  - *What it is for.* With (S-conj), a user scheme without a closure certificate is still invariant along `inv` cells inside the kernel. So FULL at any property scheme is invariant under equivalence of points, which C5⁺'s span translation needs. Without it, such schemes would have to be excluded from FULL.
  - *What it does not give.* Closure under composition (`notes/mark-schemes.md` §8) still needs a certificate. (S-conj) moves a P-cell along an invertible cylinder. It does not compose two P-cells.
- *Users add certificates, not mark rules.* A user may declare schemes, and closure or entailment certificates, which are checked finite derivations (`notes/mark-schemes.md` §9.2). A user cannot add a mark rule.
- *Proof-irrelevance.* Inv is a **property scheme** (its towers are unique up to contractible choice in the intended semantics), so projections may depend on t only. Other schemes are proof-relevant, and their projections take evidence, as in §3.7. LAdj (adjoints at every level, two triangles) is **not** a property; the half-adjoint scheme HAdj (one triangle, η and ε invertible) is, with the support of Inv (`notes/mark-schemes.md` §9.3).

**Kernel form (`notes/design-decisions.md` §9; ledger S39).** Schemes are the kernel form of cell marks: Inv and Ps are the built-in instances, whose closure rules (§3.3) are their closure certificates, and a user scheme gets closure, and entailment to another scheme, only by a checked certificate. In U1 a P-marked variable adjoins P's clause cells to F(Δ, μ). Entailment between built-in marks is **defined** as inclusion of saturated orthogonality classes (U3); the table of §3.2 is its list of proved instances. The generic rules are sound (`notes/mark-schemes.md` §9.5, Theorem 9.5: towers are the final coalgebra of a polynomial functor, the rules are its projections, Lambek inverse and reindexing, and certificates are coalgebras).

**Trunc_n is defined, not built in** (ledger S74, `notes/trunc-definable.md`). Its ∀ over every level ≥ n + 1 reduces to one cell. By Yoneda, (TRUNC-intro)'s generic witness is a single filler fill_C : u₀ → v₀ of the universal parallel pair of level n + 1 over the finite limit P_{n+2}(C) (chapter 9, §9.1). The fillers at higher levels are derived from it with the Gray naturality of fill_C in place of path induction, once the `grpd_{n+1}` mark makes everything above level n + 1 invertible. So `C : ⋆^{≤n}` is notation for the telescope `(C : ⋆)^{grpd_{max(n+1,1)}}, fill_C` (plus a point at n = −2), its projections `fill`, `ctr` are definitions, and (TRUNC-intro) is a substitution. The same reduction does not apply to Grpd_k: invertibility at hom-dimension k does not give k + 1.

**Grpd_k is defined, not built in** (ledger S78, S90; `notes/grpd-datum.md` §7.1.4, `notes/grpd-k-cotensor.md`), by a section of the degeneracies: `(C : ⋆)^{grpd_k}` is the cotensor datum s_C : C_kC → C_{k−1}C, ε_C : d_C ∘ s_C ⇒ 1 (ε_C `inv`) (§3.2). The datum exists iff C ∈ Cat_{k−1}, and its space is contractible.
```
(GRPD-intro)   Γ ⊢ C : ⋆,     Γ, X : ⋆, α : a generic level-k cell of 𝒦(X, C) ⊢ α inv     (bare or by evidence)
               ⟹  C grpd_k,  with datum s_C := r_C,  ε_C := κ_C
```
r_C := C(∂⁻) takes source faces. (GRPD-intro) is the substitution X := C_kC, α := u_C, the universal level-k cell, followed by Lemma U of `notes/grpd-k-cotensor.md` §2. It is a substitution, as (TRUNC-intro) is. Its (S-∀) instance is the library lemma use_k (§3.3). The entailments are definitions (§3.2).

**Globe restriction of generic parameters (GLB) and the relative intro (GRPD-intro-rel)** (ledger E27; `notes/globe-tests.md`, checked in `notes/reviews/globe-tests-check-2026-12-22.md`).
```
(GLB)    In the premise of (MIX-intro) (chapter 8, §8.1),
         a generic parameter X : ⋆ may be replaced by U ⊗ 𝔻_n,
         with U : ⋆ and its grpd_1 datum, and n : ⊤ → ℕ generic.  (MIX-intro) takes separate parameters
         U ⊗ 𝔻_n for X and U′ ⊗ 𝔻_{n′} for Y.
(GRPD-intro-rel)   p : S → T,  S, T not mentioning X, α;
         Γ, X : ⋆, α : a generic level-k cell of 𝒦(X, S),  β : (fp ⇒ gp)^{inv},  γ : (α ▹ p ⇛ β)^{inv}
           ⊢ inverse data for α
         ⟹  p has the relative grpd_k datum (§9.3)
```
- *The globes.* 𝔻 → ℕ is the INIT signature with one sort over the base ℕ: 𝔻 over ℕ (p), z : ⊤ → 𝔻 over 0, s, t : ℕ → 𝔻 over suc, and c : s ∘ p ⇒ t ∘ p : 𝔻 → 𝔻 over suc ∘ p, an unmarked (CELL). Its fibres are 𝔻₀ ≃ ⊤ and 𝔻_{suc n} ≃ Σ𝔻_n, so 𝔻_n ≃ ⟦Dⁿ⟧ at closed n. The family n ↦ (maps 𝔻_n → S) is the finite limit [𝔻, S ⊔ ⊤] ×_{[𝔻, ⊤ ⊔ ⊤]} ℕ, so ℕ-induction (§9.4) can build the inverse data uniformly in n. In (MIX-intro), X := 𝔻_n tests the (n+1)-globes of W, because the factor ⟦D¹⟧ is separate. So a lax cell fails already at n = 0.
- *Simple instance (GLB-Σ).* The two parameters X := U and X := U ⊗ ΣA, with A : ⋆ generic and unrestricted, are an instance of the schema: a stronger premise, since A := 𝔻_m gives 𝔻_{m+1}. They contain every globe, since D⁰ = ⊤ and Dʲ⁺¹ = ΣDʲ. This is a finite list of premises with no ℕ and no recursion. It is enough for the cores line's cut one.
- *Soundness.* Both soundness proofs, (MIX-intro)'s (`notes/no-go-reexamined.md` §1.6) and (GRPD-intro)'s (`notes/grpd-locality.md` §9.3′), instantiate X only at globes with U = ⊤. (GRPD-intro-rel) is a substitution into the relative reading of §9.3 ("a cell u of S of level ≥ k is `inv` as soon as u ▹ p is"). It uses the collapse q′ : Dʲ ⊗ Dᵏ → Dʲ⁺ᵏ, which sends e_i ⊗ e₀ ↦ e_i, e_i ⊗ e_b ↦ 0 for i < j and b ≥ 1, and e_j ⊗ e_b ↦ e_{j+b}. So α := u ∘ q′ has degenerate components at the lower cells and u at the top, and (α ▹ p) is `inv` exactly when u ▹ p is, by Theorem 2.2′ of `notes/invertibility-markings.md`. The other collapse q, with the faces of u among α's components, would give only the weaker core-relative mark. The hypothesis is the marked telescope β, γ, because the kernel marks variables, not composites. Marks are judged at each instantiation of Γ.
- *(GRPD-intro) with a (GLB)-restricted premise is derived* at every k ≥ 1, through homs: (MIX-intro) with (GLB) at k = 1, then T1 (`notes/reviews/globe-test-gt-check-2026-12-22.md` §§2–3, second reading `notes/reviews/gt-prime-second-reading-2026-12-22.md`; `notes/grpd-k-cotensor.md` item G). Both derivations use Core(I) ≃ ⊤ ⊔ ⊤, as the checked collage-rule notes do. So (GLB) is primitive only in (MIX-intro). *(GRPD-intro-rel) is derived and has no (GLB) form* (`notes/object-marks-as-data.md`, checked in `notes/reviews/object-marks-as-data-check-2026-12-22.md` §§2.3, 2.6 D4). It is the substitution X := V, α := u_V into the relative Lemma U (b ⇒ a) of that note, V := C_kS ×_{C_kT} C_{k−1}T. The (GLB) form was used only by the low cores of SUB's time (`notes/low-cores-higher-cuts.md` §5.1), which are off K_A's path, so it is not a rule. Its step (S1) is a research question, not a kernel obligation.
- *Collapse.* A non-inverted mixed cell e_i ⊗ e_j is seen at X := Dⁱ⁻¹, Y := Dʲ⁻¹. p := D² → D¹ collapsing the 2-cell is rejected at k = 1. The absolute mark still follows from the relative one only when the base carries it, so ledger S82 D3 does not return.
- *Why the groupoid parameter.* For cut one of the cores line, the inverse data at U ⊗ ΣA chooses a lift z ≃ q x from t z : U → Core(Y), and that choice needs U to be a groupoid. With an unrestricted X the premise cannot be met there.


**Gain.** Towers the `inv` marks cannot express become declarable, for example right inverses at every level and adjoints at every level. Every judgment of §3.3–§3.7 is unchanged.

**Status.** Soundness of the generic rules: **proved** (Theorem 9.5), in every model of the unmarked kernel. *Scope of (S-conj) and (CYL-ind) (`notes/reviews/kernel-soundness-39-7-check-2026-12-22.md` §3):* (CYL-ind), and (S-conj) with it, are not covered by Theorem 9.5's generality. It is sound only in models where an `inv` cylinder is a path in the space of cells. That holds in the coinductively complete model D and in the marked gluing over C, the models the kernel's soundness uses. In C's own interpretation it holds for the kernel without the tower sources, not for a restriction to tower-free evidence, which is not closed under substitution (`notes/kernel-soundness.md` §46.2; F5 of `notes/reviews/kernel-soundness-50-check-2026-12-22.md`): with them it fails (`notes/kernel-soundness.md` §46.1, walking coinductive isomorphism; ledger E30). **Agda-checked:** towers as a final coalgebra with projections, ∀-clauses, intro, substitution, and closure and entailment certificates as coalgebras, with a strict Inv instance (`Schemes/Tower.agda`); certificates as syntax, interpreted over an abstract kernel (`Schemes/CertSyntax.agda`); an evidence calculus covering (S-mark), (S-proj) on variables and their clause cells, (S-intro), certificates and (S-sub), interpreted into towers (`Schemes/Evidence.agda`); for dimensions 1–2 the generic checker, ICaTT's inv-intro as the generic intro of Inv, and an RInv tower (`Gray/MarkSchemes.agda`). Projections of derived evidence (marked ∃-clauses) and (S-∀): **Agda-checked** (`Schemes/EvidenceProj.agda`, independently reviewed). Terms and evidence mutually defined with derived-evidence substitutions (explicit): **Agda-checked** (`Schemes/EvidenceMutual.agda`). Meta-level substitution with conversion: **Agda-checked** (same module). (S-intro), closure certificates (corecursive families bound in the evidence syntax) and entailment certificates in that calculus, with meta-level substitution and its lemma through them, for names without ∀-clauses: **Agda-checked** (`Schemes/EvidenceCert.agda`, independently reviewed; membership is semantic there). Open (ledger S35 (d), (f)): unmarked ∃-clause cells, typed terms, templates for names with ∀-clauses, syntactic membership in that calculus, and instantiating its kernel by the L syntax. The closure criterion for general schemes and the property criterion are open (ledger S35, `notes/conjectures/answered/mark-scheme-closure-2026-11-25.md`). **Source:** `notes/mark-schemes.md`.
