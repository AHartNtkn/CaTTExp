# Chapter 3. Invertibility markings

The lax core makes every interchanger directed. Pseudo transformations, ordinary ω-categories and groupoids are recovered by **marks**. For ordinary ω-categories the mark is `ord`, which makes inner letters trivial and acts through the side condition (rule (COH-ord)). With every object marked `ord`, uniform L derives exactly two-tier L (§3.6; ledger S16(b)). Marks are proof-irrelevant judgments on terms and object variables.

**One judgment (U1 of `notes/unified-engine.md` §2; ledger S38).** The mark judgment Γ ⊢ t m has one rule per kind of term: (mark) on variables, the constant's declared marks, a head's declared marks (DES-inv, INIT, LIFT and the other formers), and for a coherence

```
(COH)    the forced value c of coh_{Δ,A} has m in F(Δ, μ_γ)      ⟹  Γ ⊢ coh_{Δ,A}[γ] m
```

where μ_γ(x) = { m : Γ ⊢ x[γ] m } is the marking pulled back along γ and F(Δ, μ) is F(Δ, μ_Δ^eq) (chapter 2, §2.3) with, for each `inv` variable, an inverse adjoined, for each `iord` object the inner letters into it inverted, and for each `grpd_k` object the cells of hom-dimension ≥ k into it inverted. "c has `inv`" means its image has a two-sided inverse. Every propagation rule below is a **clause** of (COH): a decidable sufficient condition, sound by the one factorization argument (a model with the marks receives a map from F(Δ, μ)), Theorem U1.1. The clause list is exact for P (§3.3, Proposition U1.2) and for every head read through 𝔉 (`notes/design-decisions.md` Proposition 6.1). Over V + S it is sound and provably incomplete, and (COH-cert) of §3.6 is the clause that makes the rule complete. In the kernel, (COH-cert) is the `inv` rule at coherence heads, and most of the clauses below are derived from it; §3.6 (*Kernel form*) lists which stay kernel rules. `ps` is read from argument marks only, through the clauses (OP-ps), (PS-fac) and their uniform forms. The Agda form is `Binder/FreeModelMark.agda`: the judgment with (VAR), (CST), (HEAD), (COH), renaming, substitution and upward closure proved once for any clause list satisfying one monotonicity hypothesis. Marks add no new definitional equalities. They add only the inverse term formers that ICaTT has, without its equations.

**Pseudo = L + marks.** P (plain CaTT with pseudo transformations) has exactly the models of L in which every mixed cell of every dimension is invertible (Theorem 3.5.1), and CaTT translates into L with every positive-dimensional variable marked `ps`, given SSC (Theorem 3.5.2). So the kernel does not need a separate pseudo core.

**Cell marks are schemes.** `inv`, `ps`, `grpd_k` and `trunc n` are the built-in instances Inv, Ps, Grpd_k and Trunc_n of one form, a declared tower (§3.9). Their rules below are the schemes' projections and closure rules. A user may declare further schemes, which get closure rules only through checked certificates.

The rules below are stated over the **two-tier** unfolding U(Γ) = Θ₁ ⊗ … ⊗ Θₙ of chapter 2, §2.5, which is where they are proved and machine-checked. Their restatement over F_V(Γ), the kernel's device (chapter 2, §2.3), read through the Gray projection, is §3.6.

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
Γ ⊢ C grpd_k     the object C has only invertible cells from hom-dimension k up (k ≥ 1)
```

Declarations may carry marks: `(x : A)^inv`, `(x : A)^ps`, and for object variables `(C : ⋆)^{grpd_k}`. A marked variable has its mark:

```
(x : A)^m ∈ Γ
────────────── (mark)
  Γ ⊢ x m
```

**Recursively pseudo is a definition, not a judgment** (ledger S49(a), `notes/vestigial-review.md` §3.1). Write t ps* for: hd(t) = 0, or t ps and (hd(t) ≥ 2 ⇒ both boundaries of t are ps*). It is an abbreviation over the ps judgment, never a premise of a rule, and no declaration carries it: "x is a pseudo r-cell in the sense of P" is written by marking x and the cell variables of its iterated boundaries `ps`. **Agda-checked** (`Gray/MarksNoPsStar.agda`: `forget-judge`, `inv-same`, `ps-same`, the inv and ps judgments are those of the rule set with no ps* component; `pss-is-psStar`, the encoded ps* is this definition over ps).

A substitution Δ ⊢ γ : Γ must preserve marks: Δ ⊢ x[γ] m for every marked x. For object variables this is the judgment on object terms below: a marked object variable may be sent to **any object term** whose mark is derivable.

**Object marks on object terms** (ledger S36, `notes/object-marks.md`). The object marks and chapter 9's h-levels form one family of atoms: `trunc n` (n ≥ −2, declared as `⋆^{≤n}`), `grpd_k`, `linv_p`, `iord`, `ord`, `split` (§3.6). `C linv_p` (p ≥ 1, ledger S49(i)) says that every cell of C of dimension d with 1 ≤ d < p is invertible. It is the lower counterpart of `grpd_k`, read on C's own cells and not on every hom 𝒦(X, C), because lax homs raise dimensions. Its only reader is the target clause of the gap mark (chapter 8, §8.1; it derives the former L-× row, §9.6). A declaration `(C : ⋆)^{m₁, …, m_r}` carries finitely many atoms. `Γ ⊢ D m` is a judgment on object terms D, generated by (mark) and one rule per object former, and closed under the entailments
```
trunc n ⇒ trunc n′ (n ≤ n′)        trunc n ⇒ grpd_k (k ≥ n + 1)       trunc n ⇒ ord (n ≤ 1)
grpd_k ⇒ grpd_k′ (k ≤ k′)          grpd_k ⇒ iord (k ≤ 2)              ord ⇒ iord, split
grpd_1 ⇒ linv_p (every p)           linv_p ⇒ linv_p′ (p′ ≤ p)
```
`linv_p` on a former is read through `grpd_1`: a limit, colimit, hom or INIT object is `linv_p` when the clause for `grpd_1` applies. The sharper clauses (vertices `linv_{p+d}` for an indexing computad of dimension d; C `linv_{p+1}` ⇒ Hom_C `linv_p`; colimits and INIT, since `linv_p` is a coreflective class) are sound on paper (`notes/vestigial-review.md` §9.6) but not part of the decision procedure.
The former rules are §9.1's h-level rules, with T-lim extended to every atom except `linv_p` (whose limit clause goes through `grpd_1`, below), plus (O-init): μΔ carries the marks of X in Δ. `trunc n ⇒ ord` and `grpd_k ⇒ iord` hold because every inner letter has hom-dimension ≥ 2 (`object-marks.md` Lemma 2.1). So ℕ, ℤ, Bool, ⟦Γ⟧ of a graph, ‖A‖₀, ‖A‖₁ and their limits are `ord`, and every groupoid is `iord`. For `split`, the limit rule is proved on paper, for every indexing context and marking, under the reading of the mark in §3.6 (verified researcher answer). Under the bare instance reading it would be false (ledger S48(c), `notes/object-marks.md` §10).
- **Decidable**, syntax-directed on the object term. **Stable under substitution**: a substitution that certifies the declared atoms preserves every derived judgment. **Agda-checked** (`Uniform/ObjectMarks.agda`: `md`, `md-up`, `md-subst`, `ent-trans`, examples by evaluation).
- **Sound** in strict models (the semantics of §3.6, with `trunc n` read as "cells of level > n into C are identities"): the entailments are **Agda-checked** from the readings and Lemma 2.1 (`ent-sound`), and soundness of every derivation is **Agda-checked** relative to the per-former facts (`sound`), which are proved on paper. One part is not unconditional: INIT with an inner mark on X needs closure of the marked class (S36(b)). The limit rule for `iord` and `ord` is proved on paper with no further hypothesis, under the contextual reading of the inner marks (`notes/object-marks.md` §9; ledger S36(a)). For every finite indexing computad this rests on a verified researcher answer: genuine lax limits reflect identities and strict inverses in positive hom degree. For `split` it is proved on paper under the reading of §3.6, for every shape (§10 there). `ord` on ℕ, ℤ and other sets does not depend on either, since it comes from `trunc 0`.
- Rules that read an object mark ((OBJ-k), (ORD), (COH-ord), ord-tgt) read this judgment on γ(aᵢ); their soundness proofs use only the semantic content of the mark, so they are unchanged.

**Side condition and decision procedure.** All judgments are decided by the syntax-directed rules of §3.3: the generators of U(Γ) are finite and marks are finite data.

**Status.** **Agda-checked**: the rules (`Gray/Marks.agda`), substitution preserves marks (`Gray/MarksSubst.agda`), fuel monotone and stable above dim t given "a derivable coh is at least as high as its pasting context" (`Gray/MarksFuel.agda`), the latter proved for L (`Gray/CohDim.agda`). **Source:** `notes/invertibility-markings.md` §1.2–1.3; ledger E4.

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

**(DES) is the projection rule of the Inv scheme** (§3.9, (S-proj); ledger S49(h)). Inv(t) has the ∃-clauses s, s′, l, r, with l and r marked Inv; t⁻ˡ, t⁻ʳ, λ_t, ρ_t are those projections, and `λ_t inv`, `ρ_t inv` are the projections of the clause marks. The one part of (DES-inv) that is not a projection, `t⁻ˡ inv` and `t⁻ʳ inv`, is a closure rule of Inv (an inverse of an invertible cell is invertible). It is kept as a rule rather than added as a clause mark on s, s′, because the mark would make Inv's intro ask for inverse data for s and s′. ICaTT's inv-intro would then no longer be Inv's generic intro (`Gray/MarkSchemes.agda`, `inv₁-instance`). Bi-invertibility (two inverses, no triangle) is the simplest invertibility scheme that is a property; quasi-inverse data is not one (§9.1, "Why T-init has no cell variables"), and the half-adjoint scheme HAdj needs a triangle (§3.9).

There is no β or η, so ICaTT's `can`/`rec` equations have nothing to say. Since `inv` is a judgment, the destructors depend on t only.

(DES-inv) is needed because no other rule makes an inverse invertible: without it, composites involving t⁻ˡ would not be derivably inv (`notes/marking-alternatives.md` §3.2). It is sound (t⁻ˡ has inverse t) and syntax-directed. Agda: `Gray/MarksB.agda`.

### Propagation (clauses of (COH))

Below, `coh_{Γ,A}[γ]` is an L-coherence and g ranges over the generators of U(Γ) of top dimension D = dim U(Γ).

```
(COH-inv)   coherence case                                         ⇒  coh_{Γ,A}[γ] inv
(OP-inv)    operation case, g[γ] inv for every top g                ⇒  coh_{Γ,A}[γ] inv
(OP-ps)     operation case, and for every top g:
              g[γ] inv, or some xⱼ in g has dⱼ ≥ 1 and xⱼ[γ] ps      ⇒  coh_{Γ,A}[γ] ps
(INV-fac)   some dᵢ ≥ 1 with xᵢ[γ] inv                               ⇒  g[γ] inv
(INV-obj)   all dᵢ = 0 and every xᵢ[γ] inv                           ⇒  g[γ] inv
(PS-fac)    some dⱼ ≥ 1 with xⱼ[γ] ps, and some i < j with dᵢ ≥ 1     ⇒  g[γ] inv
(INV⇒PS)    t inv and hd(t) ≥ 1                                      ⇒  t ps
(OBJ-k)     the 0-target of t is C, C grpd_k, hd(t) ≥ k              ⇒  t inv
(OBJ-seg)   g = x₁ ⊗ … ⊗ xₙ, some p < m with Σ_{p<h≤m} dₕ ≥ k and the
            0-target of xₘ[γ] grpd_k                                  ⇒  g[γ] inv
```

Pseudo is **one-sided**: (PS-fac) needs the *later* factor to be pseudo. (INV-fac) and (INV-obj) are symmetric. The premises of (PS-fac) and (OP-ps) are top-only `ps`, not `ps*` (ledger S47): a pseudo modification with lax boundaries already propagates. For example, with m : β ⇛ β′ marked ps and β, β′ unmarked, the whiskering f ◁ m is ps, and the Gray cell α ⊗ m is inv for any earlier α of hom-dimension ≥ 1.

**Example (a): naturality of a pseudo transformation.** α : F ⇒ G : B → C and an element arrow f : x → y of B, f before α. The naturality cell is the Gray cell of f ⊗ α, from α_x ; Gf to Ff ; α_y.
- α unmarked: no rule applies. The cell is directed, and no term has the reverse type (chapter 2, §2.4).
- α marked ps: (PS-fac) with j = α, i = f. The cell is inv, so `(f ⊗ α)⁻ˡ` is a term. That is pseudo naturality, with one mark.
- f marked inv, α unmarked: (INV-fac). The lax naturality cell at an invertible arrow is invertible.

**Example (b): one-sidedness.** α : F ⇒ G : B → C marked ps and β : H ⇒ K : C → D unmarked. The interchanger of α (earlier) with β (later) is not derivably invertible, because (PS-fac) needs β pseudo. This is correct: with B = ⊤, α ⊗ β is β's naturality cell at the arrow α of C, which is not invertible for a lax β.

**Example (c): composites stay pseudo.** For α, α′ marked ps in 𝒦(B, C): the vertical composite α ; α′ is ps by (OP-ps); the identity on F is ps by (COH-inv) and (INV⇒PS); whiskerings on either side are ps by (OP-ps). So pseudo transformations are closed under every composition, with marks only on the declared ones.

**Example (d): a ring object.** R with + and ·, and its equation witnesses as 2-cells between maps R³ → R. Declaring `(R : ⋆)^{grpd_1}` makes every equation witness, every naturality cell landing in a hom 𝒦(X, R) and every higher cell into R invertible by (OBJ-k), with no per-witness marks.

**Semantics.** The models are oriented (∞,ω)-categories with a choice of invertibility data for each invertible cell (to interpret the destructors), and morphisms preserving the choices. `t inv` means ⟦t⟧ is invertible; `t ps` means ⟦y⟧ ⊗ ⟦t⟧ is invertible for every positive-dimensional y composed before t; `C grpd_k` means every cell of hom-dimension ≥ k of every 𝒦(X, C) is invertible, i.e. C lies in Cat_{k−1}.

- Lemma 2.1 (invertible factor), via Dᵐ ⊗ Eᵏ ≃ Dᵐ ⊗ Dᵏ⁻¹, gives (INV-fac), (INV-obj) and (INV⇒PS).
- (PS-fac) with ps premises: the block of factors before xⱼ is a positive-dimensional cell composed before xⱼ, so the meaning of ps makes the cell invertible, and Lemma 2.1 finishes (Proposition 2.4).
- Lemma 2.3 (pasting composites of invertible cells are invertible) gives (OP-inv), and with Proposition 2.4 it gives (OP-ps).
- Adequacy of `ps` (Theorem 2.2′, from the verified answer `notes/conjectures/answered/lax-functor-invertibility-2026-12-14.md`). In the canonical model, where homs are Fun^lax, `t ps` holds exactly when t is pseudo at the top: its adjunct C ⊗ Dʳ → D inverts c ⊗ τ_r for every positive cell c. So a `ps` variable may be instantiated by any such cell.
- (OBJ-k): Campion's Gray tensor on Cat_n is the reflection τ_n of the one on Cat_ω. Read at a time slot in any gap of a multimap cell (chapter 8, §8.1), it is sound because C ∈ Cat_{k−1} implies C/Z′ ∈ Cat_{k−1}, since τ_{k−1}(X ⊗ Z′) ≃ τX ⊗ τZ′ (Campion Thm 3.14; ledger S51(b)(2)).
- (OBJ-seg) (`notes/uniform-marks.md` §9.5): the block (p, m] is inv by (OBJ-k), then Lemma 2.1. Without it the rules are incomplete: α ⊗ β ⊗ δ with the middle object `grpd_2` is invertible, and is derivably inv as G(G(α, β), δ) but not as one head. With it the rules decide `inv` exactly at 𝔉 with any `inv`, `ord` and `grpd_k` marks (Proposition 9.3 there). Over V + S its analogue (OBJ-node_V) treats such a node of the bracketing tree as an invertible leaf in criterion (1) (sound, argued).
- The strict model (strict ω-Cat with the Ara–Maltsiniotis tensor and strict inverses) is covered by the same arguments with functoriality in place of localisation.

**Non-collapse.** No rule makes an unmarked interchanger invertible: every derivation of `inv` ends in (COH-inv), a mark, or a rule with a marked premise. So L with marks is still strictly more general than P.

**Status.** Soundness of every rule: **proved** (`notes/invertibility-markings.md` §2, Lemmas 2.1–2.3 and Proposition 2.4, the last for the ps premises). Adequacy of `ps` in the canonical model: **proved** (Theorem 2.2′). The rules and the §1.6 examples: **Agda-checked** by evaluation (`Gray/MarksExamples.agda`). The relaxation to ps premises: the encoded rules read ps (`Gray/Marks.agda`); the ps* form of the rules is kept as `judge*`, with premise containment proved (`Gray/MarksPsRelax.agda`), and an example accepted by the ps rules and rejected by the ps* form is checked by evaluation (`Gray/MarksPsRelaxExamples.agda`). (DES) and (DES-inv): **Agda-checked** on binder syntax as the kernel's mark parameter, with substitution and presupposition (`Binder/Des`, `Gray/MarksB.agda`, `Gray/MarksBDes.agda`, `Gray/DesPresupL.agda`); ICaTT's rec is admissible without β/η (`notes/icatt-rec-admissibility.md`; ledger E4). Which (∞,ω) notion makes Eᵏ ≃ Dᵏ⁻¹ hold is `notes/semantics-gaps.md` (S3)–(S4), ledger E11. **Source:** `notes/invertibility-markings.md` §1–2.

## 3.4 Recursive pseudo

The defined predicate ps* (§3.2) is the right notion of "pseudo" in the sense of P. An r-cell of Fun^lax(B, C) is strong iff its adjunct Dʳ ⊗ B → C inverts **all** mixed cells, including those on boundary faces (C1″, verified). A pseudo mark on a 2-cell (hd 1) is already ps*. For modifications and higher, the mark is needed on every cell: there is a modification between two strong transformations that is not strong (B = D¹, C = D³), so ps* on the boundary does not give ps on the cell.

(PS-fac) and (OP-ps) take top-only ps premises (§3.3). ps* is not needed for propagation: a cell of Fun^lax(X, D) is invertible iff its adjunct inverts the cells x ⊗ top (Theorem 2.2′), so ps in the sense of the judgment is "pseudo at the top", and Proposition 2.4 proves the rules sound with it. ps* remains the notion of P, used to state the pseudo hom, and it is defined from ps (§3.2).

**Status.** C1″ **proved** (verified researcher answer, `notes/conjectures/gray-vs-cartesian.md`). Theorem 2.2′ **proved** (verified researcher answer, `notes/conjectures/answered/lax-functor-invertibility-2026-12-14.md`), and the rules use ps premises (ledger S47). **Source:** `notes/invertibility-markings.md` §1.3, §2.

## 3.5 Pseudo = L + marks

**Theorem 3.5.1 (semantic half).** The ∞-category of oriented (∞,ω)-categories whose composition maps invert all mixed cells is equivalent to the ∞-category of Cat_ω-enriched ∞-categories, by change of base along the comparison A ⊗ B → A × B.

*Proof outline.* Precomposition with A₁ ⊗ … ⊗ Aₙ → A₁ × … × Aₙ is a monomorphism on mapping spaces whose image is the maps inverting all mixed cells (induction with Gray and cartesian currying, and Fun → Fun^lax an inclusion, Gepner–Heine Thm 4.1.9). So the cartesian ∞-operad is a sub-∞-operad of the Gray one, and enriched categories are algebras (Gepner–Haugseng).

**Theorem 3.5.2 (syntactic half, given SSC).** There is a translation of CaTT terms into L⁺ (L with every variable of hom-dimension ≥ 1 marked ps) that preserves types, commutes with substitution up to an invertible cell, and is essentially surjective up to invertible cells. Composites translate to the ∂⁻-layering, and CaTT's interchanger to the inverse of L's (available by (PS-fac)). The key step is a relative coherence lemma: two parallel L⁺ terms whose strict images agree after collapsing U(Γ) → Θ₁ × … × Θₙ are connected by an invertible L⁺ term. SSC is prescribed-boundary fullness of ordinary CaTT on finite strong-Steiner contexts, which is RC_id(∞) of chapter 5, §5.1.

**Status.** Theorem 3.5.1 **proved**. Theorem 3.5.2: **proved** given SSC (verified researcher answer; two independent reviews checked every appendix line by line). The relative coherence lemma holds in every dimension: the strict interpretation of L⁺ syntax on each hom of a pasting context is a globular trivial fibration (fifth round), and with the fourth round this gives the translation and its essential surjectivity (ledger E5; `notes/conjectures/answered/gray-catt-invertible-mixed-cells-r5-2026-12-15.md`). **Source:** `notes/invertibility-markings.md` §3.

## 3.6 Marks over the uniform core

The rules of §3.3 are stated over U(Γ). Over F_V(Γ) (chapter 2, §2.3) they are restated by reading the **forced lift** c of a coherence (its interpretation, §2.2) through the Gray projection π. Every letter of c is **outer** (π sends it to a whiskered Gray generator) or **inner** (π sends it to an identity). The cases are:
- the **Gray operation case**, π(c) = τ_Γ;
- the **Gray coherence case**, π(c) an identity, which is either the coherence case (⟦t⟧ = ⟦u⟧ in F_{V+S}(Γ)) or an **inner coherence** (⟦t⟧ ≠ ⟦u⟧, as for an inner interchanger).
- with generator support in the V + S operation clause (chapter 2, §2.2), a third case: the **Gray partial case**, π(c) a cell that is neither τ_Γ nor an identity, such as the binary join h(A, B) : BCA → ABC on ΣD² ∨ ΣD², with π(h) = (A ⊗ β₁) whiskered. It is read as the operation case with TopGray(Γ) replaced by the whiskered Gray generators of the path π(c): (OP-inv_S′) and (OP-ps_S′) apply to the top letters of c, and with every object `ord` the rule (PART-ord) below applies (ledger S11 (j), `notes/uniform-marks.md` §9).

TopGray(Γ) is the set of top generators of U(Γ). inner-top(Γ, A) holds iff some lift of the head has an inner letter of top dimension; both are computed by the procedure of §2.3. ord-tgt means that Δ ⊢ γ(aₙ) iord (§3.2; `ord` entails `iord`). split-all means that Δ ⊢ γ(aᵢ) split for every object a₁, …, aₙ (`ord` entails `split`). By degree compactness (chapter 2, §2.3) the clause reads only the Split schemas at the degree of the letter it reads.

**Rule.**
```
(C : ⋆)^iord       every inner letter whose hom lands in a hom 𝒦(X, C) is invertible
(C : ⋆)^ord        every inner letter whose hom lands in a hom 𝒦(X, C) is trivial
                   (an identity in strict models; so in particular invertible)
(C : ⋆)^{split}    every law of Split, the composite-crossing family (chapter 2, §2.3),
                   holds for the inner crossings in a hom 𝒦(X, C) (the reading of §3.6, Semantics);
                   `ord` implies `split`
(COH-ord)    Γ^ord ⊢ps (objects a₁, …, aₙ of Γ marked ord), SC_𝔉(Γ, t → u),
             Δ ⊢ γ(aᵢ) ord for i = 1, …, n                   ⊢  coh^ord_{Γ, t → u}[γ];
             (a₀ is the target of no hom of Γ, so its mark is irrelevant)
             its marks are the two-tier rules of §3.3
             (this is the all-`ord` instance of the one (coh) rule of
             chapter 2, §2.3, not a separate rule; ledger S38)
(COH-ord⁺)   as (COH-ord), with "aᵢ marked ord" weakened to "aᵢ joined to an `ord`
             object of Γ by 1-generators of Γ sent to `inv` cells"
             (`notes/ord-recovers-two-tier.md` §7; Agda `Uniform/OrdClosure.agda`);
             (COH-ord) is the case with no such generators

(COH-inv)    coherence case                                                   ⇒  inv
(OP-inv_S′)  Gray operation or partial case, forced lift c; every outer top letter ℓ
             of c has generators of Γ as operands and is one of
               (i)   a whiskered Gray cell G(x₁, …, xₙ), with g[γ] inv,
               (ii)  an outer cylinder whose moving input x has x[γ] inv,
               (iii) h(A, B) with A[γ] inv and (ord-tgt or split-all);
             and (inner-top(Γ, A) ⇒ ord-tgt)                                   ⇒  inv
(OP-ps_S′)   the premises of (OP-inv_S′), and hd ≥ 1                         ⇒  ps
             (there is no ps* branch: it is unsound in every setting)
(INV-fac_V)  g[γ] a Gray cell, lifted by the planar binary bracketing of its
             factors that its forced value uses, each node labelled by the sum
             of the hom-dimensions below it; some factor i with dᵢ ≥ 1 and
             xᵢ[γ] inv, and (1) no node on the path from leaf i to the root
             has two children of dimension ≥ 2                                ⇒  g[γ] inv
(PS-fac_V)   g has exactly two factors, d₁, d₂ ≥ 1, and x₂[γ] ps             ⇒  g[γ] inv
(PART-ord)   Gray partial case, Δ ⊢ γ(aᵢ) ord for i = 1, …, n, and every
             whiskered Gray generator g of π(c) has g[γ] inv by the
             two-tier rules of §3.3                                            ⇒  inv
(ORD)        inner coherence, ord-tgt                                          ⇒  inv
(INN-fac_S)  inner coherence whose head is the elementary inner interchanger,
             split-all, and its left input inv or its right input inv          ⇒  inv
(INN-fac_χ)  inner coherence whose head is the elementary inner interchanger,
             with its right input a literal cut-0 crossing χ(a, b) and its left
             input inv, or its left input a literal cut-0 crossing and its right
             input inv ((20)/(21) are in the base B)    ⇒  inv
(COH-cert)   any case; the judgment is given a certificate as a premise (data of
             the mark derivation, not of the term; ledger S49(b)): a path u over Δ ∪ M⁻ and
             finite derivations of c ∗ u = 1 and u ∗ c = 1 in the presentation
             of F(Δ, μ_γ) (unified-engine.md §2.1), each step an instance of
             the relation table of chapter 2 with its guards checked          ⇒  inv
```
**Exactness (`notes/design-decisions.md` §6).** For heads read through 𝔉 (accepted by (COH-ord), and all of two-tier L) the two-tier rules plus (PART-ord) decide `inv` exactly: they are the top-row test of the verified r2 answer (Proposition 6.1 there). Over V + S without `ord` the clause list is sound and **provably incomplete**: invertibility is not letterwise there (a cell h(A, B) · e₁ on a 3-dimensional pasting diagram becomes invertible while every representing path contains the non-invertible letter h(A, B); `notes/conjectures/answered/free-model-invertibility-r2-2026-12-03.md`). (COH-cert) restores completeness: every true instance has a certificate, and checking one is finite. Certificates are found by the elaborator's bounded search, never by the kernel. Whether U1 is decidable in V + S is open (ledger S37(a)). (INN-fac_χ) is **Agda-checked** from the unit and split laws at the fixed crossing input (`Uniform/InnerInv.agda`, `LeftAt.left-inv-at`, `RightAt.right-inv-at`; independent honesty review passed); that (20)/(21) supply those laws for a literal crossing is read off the relation table, not encoded; (COH-cert) is sound by definition of F(Δ, μ); its certificate checker is **Agda-checked** for any presentation with a sound and complete step test (`Uniform/CohCert.agda`: `check-sound`, `check-complete`, so the clause is exactly invertibility in the presented quotient), with the relation table of chapter 2 as the instance not encoded.

**Kernel form (ledger S49(b); `notes/design-decisions.md` §6.7, option B in part).** For a coherence head, (COH-cert) is the kernel's `inv` rule. The following clauses are **derived rules**, admissible from it: (COH-inv), (OP-inv_S′) without the `ps` branch of case (i), (INV-fac_V), (INV-obj), (ORD), (INN-fac_S) and (INN-fac_χ). For each, the value is invertible in the presented quotient F(Δ, μ_γ) itself, by the per-clause lemma of `notes/unified-engine.md` §2.2, so each instance has a certificate (completeness of the checker). The following **stay kernel rules** beside (COH-cert):
- the clauses that read a `ps` premise: (PS-fac_V), the two-tier (PS-fac), and the `ps` branch of (OP-inv_S′)(i). F(Δ, μ) has no relations for `ps`. On ΣD¹ ∨ ΣD¹ with β `ps` and not `inv`, (PS-fac_V) makes α ⊗ β `inv`, but α ⊗ β is not invertible in the quotient, so it has no certificate.
- (PART-ord) and the two-tier rules for heads accepted by (COH-ord). Their soundness is proved in models that factor through 𝔉. The quotient F(Δ, μ_γ) inverts or kills only the inner letters of F(Δ), not those on inverse-generated cells, and it is not 𝔉 from degree 5 on (free-model r3/r4 answers). So they are not known to be admissible.
- (OP-ps_S′), which concludes `ps`.

The kernel with these rules derives the same judgments as before. The elaborator turns each derived-clause instance into a certificate, by a per-clause builder or by unbounded enumeration, which terminates because the instance holds in the quotient. The bounded search used for bare (COH-cert) does not suffice for this. Every `inv` coherence that a derived clause gives now carries a kernel-checked certificate, including ones that were syntax-directed before. That is the cost. **Agda** `Uniform/OptionB.agda` (`clause⇒cert`, `union⇒cert`, `cert⇒union`) works over the abstract presentation of `CohCert.agda`, with each clause's invertibility in the quotient as a per-clause hypothesis. Two routes would derive the remaining clauses too (ledger S49(b)):
- `ps` relations in F(Δ, μ), which would derive the `ps`-reading clauses;
- the saturated quotient as the (COH-cert) presentation, which would derive the `ord` clauses.
If U1 turns out decidable (option C), a decision procedure replaces the certificate premise.

The Gray cells g[γ] are the operation-case coherences over wedges of disks, as in §3.1. Over F_V they are judged by (INV-fac_V), (INV-obj) and (PS-fac_V), which replace (INV-fac) and (PS-fac) of §3.3; the two-tier rules stay in force for heads accepted by (COH-ord), whose models factor through 𝔉. Read as clauses of (COH), the list is a **union**: a head that is accepted both over F_V(Δ) and by (COH-ord) may use either set, since both are sound for it (Agda `Uniform/MarksRepairedClauses.agda`: the encoded rule, which branched on "all objects `ord`", is contained in the positive union invV ∨ (allOrd ∧ invT), which is monotone in the argument marks; `Gray/MarksClauses.agda`: the two-tier coherence rules are positive bodies; ledger S37(c)). (INV⇒PS), (OBJ-k), (DES) and the mark rule are unchanged. Examples of (1): a cell with one positive factor always passes; (1, p) and (p, 1) pass from either factor; (2, 2) fails (W(A, B)); on (2, 1, 1) with the first factor invertible the left bracketing passes and the right bracketing W(A, χ(b, c)) fails, although both have the same Gray atom. (PS-fac_V) is the definition of ps (§3.2), so it is sound by definition. A variable marked `iord`, `ord` or `split`, like one marked `grpd_k`, may be sent by a substitution to any object term with the mark derivable (§3.2; ledger S36).

**Side condition and decision procedure.** Finite, given the side-condition procedure of §2.3. That procedure is not yet implemented (ledger S3), so the Agda encoding takes its output as a parameter.

**Example (a): directed Eckmann–Hilton inside an object.** The inner interchanger head over Σ(ΣD¹ ∨ ΣD¹), substituted with identity 1-cells and 2-cells a, b : 1_x ⇒ 1_x of the hom 𝒦(X, C), gives EH₁ : b ∗ a ⇛ a ∗ b; swapping a and b gives EH₂ : a ∗ b ⇛ b ∗ a. These are two directed cells, not inverse to each other. With `(C : ⋆)^iord` (in particular with `ord`) both are invertible by (ORD). With `(C : ⋆)^split` and either a or b marked `inv`, (INN-fac_S) makes them invertible. With C unmarked, nothing makes them invertible, not even a and b both marked `inv` (`Uniform/NoSplitMarks.agda`: `ehK-iord`, `ehK-ord`, `ehK-a-inv`, `ehK-both-inv`; `Uniform/SplitMark.agda`: `ehS-a`, `ehS-b`, `ehS-none`, `ehS-src`). In two-tier L the same head is one coherence in the coherence case, and EH is invertible with no marks.

**Example (b): why `ord` is needed in the Gray operation case.** For hom-1 cells α, β of 𝒦(X, C) composable along a hom-0 cell, the strict composite is the Gray operation case, but a lift from one layering to the other has the inner interchanger ι(α, β) as a top letter. So a composite of invertible cells inside an object is invertible only when C is `ord` (`iord` suffices here, through ord-tgt).

**Semantics.** Soundness is checked in algebras of admissible theories in which each `iord` (`ord`) object has invertible (trivial) inner letters, with strict inverses. `C ord` quantifies over all inner letters, not only elementary interchangers. `C split` means ParObsSplit (`notes/object-marks.md` §10): Split pairs observed at C by finite words of postwhiskerings and cut-0 principals are equal whenever the observed values are parallel. The kernel uses only the instances landing in C, which this implies. `ord` implies it, every object of an algebra of V + Split satisfies it, it depends only on cells into C, and it is closed under every genuine finite lax limit (verified researcher answer).
- **Sound in every model:** (COH-inv), (ORD), (INN-fac_S) (from the split law at the target and the unit law ι(1, G) = 1), (INN-fac_χ), and (INV-fac)/(INV-obj) for Gray cells with one positive factor (from the outer unary subdivisions of V's base B).
- **Also sound in every model:** (OP-inv_S′) (`notes/uniform-marks.md` Theorem 8.1). Each top letter of the lift is invertible: in case (i) by closure under substitution, in case (ii) by the cylinder result, in case (iii) by r̄₁ = h(A, B) · ῑ₋, and inner top letters by `ord`.
- **The factor rules are exact** (`notes/uniform-marks.md` §8.6, verified researcher answer r2). For a Gray cell lifted by a bracketing tree, invertibility of factor i propagates in every algebra of V + S, in all four settings, iff (1) holds; the answer is the same when every inner letter is also invertible. So (INV-fac_V) is sound and cannot be extended along the bracketing. The ps* factor rule with three or more factors is false in every setting ((2, 2, 2) with the middle input ps*, for either bracketing), which is why the ps* branch of (OP-ps_S′) and the general (PS-fac) are not rules of uniform L. Both old forms remain sound in the class 𝓜_S (strict Gray-enriched categories, strict ω-categories), which contains no free algebra of V + S.
- **The letter kinds are exact.** K and J do not propagate from any positive position; W on composite operands does not; the outer join h(A, B) propagates from A exactly when ῑ₋ is invertible, as in case (iii), and never from B; shifted joins have no one-input rule. For letters on composite operands, propagation is undecidable (a single letter W(ewZ, B) encodes the word problem), so operand purity cannot be replaced by a decidable test. Further positive instances are r.e. and are certified one at a time.
- **Why the operands must be generators of Γ.** A premise read only on the Gray generator g[γ] would not be sound, because (IL) is false on free algebras, with or without the split laws. The letter E(Z, b), with Z an inner square composed with a generator x, has Gray cell G(x, b). A substitution contracting x makes that Gray cell an identity, while the letter becomes E(I, b), which is not invertible. Requiring the operands of the letter to be generators of Γ removes the gap.
- **An invertible input is not enough.** In V an inner interchanger with an invertible input need not be invertible (it is exactly when the matching split law holds, `notes/uniform-marks.md` §8.6, verified; hence (INN-fac_S) under `split`). Invertible elementary inner interchangers do not make the other inner letters invertible. So `iord` and `ord` have to quantify over all inner letters.

**`ord` everywhere is two-tier L** (`notes/ord-recovers-two-tier.md`, ledger S16(b)). With every object variable marked `ord`, (COH-ord) accepts the two-tier heads, and the uniform rule set derives exactly two-tier L's types and marks, with terms corresponding up to the translation of `notes/lax-sc-completeness.md` Theorem 6.4 (there, Corollary 3.2 and §3.1, **proved on paper**). Under generator support uniform L also accepts partial heads such as the join h, which two-tier L rejects as single heads but inhabits by composites; on them (PART-ord) gives exactly the marks of the canonical composite (`uniform-marks.md` Theorem 9.2, **Agda-checked** unfolding `PartialComplete.can-iff` over paper clause shapes; other translations: ledger S11 (j′)). **Agda** `OrdCoh.Rules′` (`recovers′`, `beyond`): all-`ord` acceptance is two-tier acceptance on non-partial heads, and every extra head is partial. **Agda-checked** (`Uniform/OrdCoh.agda`, `recovers`, `conservative`): only the Boolean form of the acceptance rule, on abstract side conditions, assuming the inclusion SC_{V+S} ⇒ SC_𝔉 of S2. S2 is closed under the S1 reading of the side condition. (COH-ord) is sound in every strict model whose `ord` objects have trivial inner letters: such a model kills every inner letter of the head, so its map out of F_{V+S}(Γ) factors through the quotient 𝔉(Γ) (requirement 4). The path-level form of that factorization is **Agda-checked** (`OrdCoh.Erase.factor`); the algebra-level step is proved on paper. With no `ord` marks, nothing changes.

**Why `ord` must change the side condition.** A mark that only made inner letters invertible would not give two-tier L's coherences, **even with both split laws added**. With such a mark on every object, the uniform rule set would derive `inv` and `ps` only for forced lifts whose outer top letters have generator operands and are of kinds (i)–(iii).
- **The loop.** The loop H : w ⇛ w on Σ[2] ∨ Σ[2] (a whiskered inner interchanger) and 1_w have the same Gray image. In a V + S algebra in which every inner letter is invertible they still differ, and no higher cell joins them. Inverting the inner letters therefore creates no cell H ⇛ 1_w.
- **The outer strip.** The outer W-strip on C_{2,1} is a second witness, and it survives both split laws.
- **The inner strip.** It is equal exactly when the left split holds. Without it it stays unconnected after localization.

So invertibility alone does not make an object an ordinary ω-category up to coherence. Any mark that recovers two-tier coherences must force inner letters to be trivial, and therefore has to act through the side condition, because the kernel has no definitional equality. **Both readings are kept** (`notes/ord-recovers-two-tier.md` §6):
- `iord` (inner letters invertible) is enough for (ORD) and (OP-inv_S′). It is sound in strictly more strict models, for example the E13 loop model, where the inner letters are invertible but not identities.
- `ord` (inner letters trivial) adds (COH-ord) and gives two-tier L.

This is the lax / pseudo / strict pattern of §0.4 applied to interchange inside an object: unmarked, `iord`, `ord`. Across it sits `split` (interchange functorial in each variable, chapter 2, §2.3), which is independent of `iord`. `ord` implies both. An `iord` variable may be sent to an `iord` or `ord` variable, and an `ord` variable only to an `ord` variable. Source: `notes/uniform-marks.md` §8; `notes/conjectures/answered/invertibility-in-directed-interchange-2026-11-21.md`.

**One family of object marks** (ledger S49(h), `notes/vestigial-review.md` §7.3). `iord`, `split` and `ord` are each a quotient of the inner letters landing in the object. `iord` inverts them, so it acts on the mark judgment through F(Δ, μ) (U1). `split` imposes the Split laws and `ord` sets them to identities, so both act on acceptance through F(Δ, μ_Δ^eq) (U2). There is one (coh) rule and one mark rule; the three marks are three choices of quotient, and their entailments (`ord` ⇒ `split`, `ord` ⇒ `iord`) are inclusions of the quotients. `split` imposes the whole family Split; sub-selections of Split are covered by theorems about the kernel, not by marks (chapter 2, §2.3; ledger S63). It cannot be widened to "any quotient of the inner letters": admissibility of an arbitrary law is co-r.e.-hard and not closed under unions. Inside Split both obstructions vanish, which is why the family stops at Split. Inverting inner letters cannot act through the side condition, because it creates loops.

**Status.**
- Rules: **stated here**, following `notes/uniform-marks.md` §3.
- (ORD) and (COH-inv): **proved** (§4.3 there).
- The rule set with one split mark: `MarksRepaired` at the setting read from the marks (`ord` counts as `split`), **Agda-checked** (`Uniform/SplitMark.agda`: `diag-setting`, every head's setting is ∅ or both, and it is both exactly when every object a₁, …, aₙ is `split` or `ord`, by computation; `invK-⊆-invS`, `invS-mono`; EH examples). Without split marks: `Uniform/NoSplitMarks.agda` (`innFac-dead`, `join-needs-iord`, `invK-⊆`, `psK-⊆`). (INN-fac_S) itself: **Agda-checked** (`Uniform/InnerInv.agda`, `left-inv`, `right-inv`, from the sesquicategory axioms, the unit law and the split, as record fields).
- Outer cylinders: **proved**.
- (OP-inv_S′): **proved** in every model (`notes/uniform-marks.md` Theorem 8.1). (INV-fac_V): **proved**, exactly, by the verified r2 answer (§8.6 there); (PS-fac_V): by the definition of ps (relaxed from ps*, ledger S47). The ps* branch and (PS-fac) with three or more factors: **refuted** in every setting, and removed.
- **Agda-checked, factor rules** (`Uniform/MarksRepaired.agda`): criterion (1) is a Boolean `crit` on bracketing trees, proved equivalent to the per-leaf statement (`crit-sound`, `crit-complete`); case (i) uses `grayInvU` = (INV-fac_V) ∨ (INV-obj) ∨ (PS-fac_V), with (PS-fac_V) reading ps (`new-accepts-ps-bin`; the ps* version `psBin*` rejects that pair, and `psBin*⇒psBin`); `psV` has no ps* branch. By evaluation, a rule without criterion (1) would accept (2, 2), right-bracketed (2, 1, 1) and the (2, 2, 2) ps* shape, and the rule rejects all three; (2, 1), (1, 2), left-bracketed (2, 1, 1) and a binary pair with ps* last are accepted. Soundness of (1) itself is the r2 theorem, a paper input to the `letter` field.
- **Agda-checked, repaired rules** (`Uniform/MarksRepaired.agda`): (OP-inv_S′)/(OP-ps_S′) per top letter, `iord`/`ord`, (COH-ord). A premise read on g[γ] alone would accept the E13 shape; the rule rejects it (`old-accepts`, `new-rejects`, by evaluation). Also checked: uniform ⇒ two-tier given the projection data as a hypothesis; `iord` suffices for (ORD); all-`ord` heads use the two-tier rules; setting monotonicity (with split marks: `Uniform/SplitMarks.agda`, `invM-mono`). `sound′` reduces soundness to the paper theorems given as fields of `Sem′` (4.3, 4.4, 8.1, 2.2/2.3, and `compose` = decomposition of the coherence image into the letters of its lift plus Lemma 4.1); `iso-path` and `join-iso` are proved separately. In the operation case `sound-op` connects `iso-path`: invertibility is IsIso of the path composite, and two inputs remain unchecked: (1) that the coherence's image is `pcomp p` for the lift's letter images (`p` is a free field, not tied to `liftTops h`, so `OpModel` can be inhabited with `p = nil`), and (2) `letters`, the per-letter step. None of those fields is (IL).

**Source.** `notes/uniform-marks.md`; `notes/invertibility-markings.md` §1.5.

## 3.7 The form of the marks, and saturation

The marks are proof-irrelevant judgments. This form was compared against an equation-free invertibility type (ICaTT without equations), marked arrow types, complicial thinness and modes in `notes/marking-alternatives.md` (ledger S17).
- **What was forced.** Pseudo is a property of lax cells (Theorem 3.5.1), so marks rather than a second sort of cell. C1″ forces strongness to be read on every boundary, which the defined predicate ps* over `ps` expresses (§3.2); it needs no judgment of its own. `ord` must act through the side condition (E13), so `ord` and `grpd_k` are modes on objects in any form.
- **What was not forced.** Proof-irrelevant judgments rather than evidence terms. That was a choice.
- **Its cost.** `inv` is not *saturated*: it is not closed under ICaTT's inv-intro. In Γ₁ = (x : a → b)(y : b → a)(l : y;x ⇛ 1)^inv(r : x;y ⇛ 1)^inv, x is invertible in every model, but x is not derivably inv (**Agda-checked**, `Gray/MarksSaturation.agda`). In fact no 1-cell a → b is derivably inv (**proved** on paper). One dimension up, the naturality cell of a lax transformation at such an x is invertible in every model and not derivably so (**Agda-checked**).
- **Theorem (saturation vs decidability).** No sound judgment on raw terms is decidable, uniformly in Γ, if it contains the marked variables and the coherence-case cohs and is closed under inv-intro, (OP-inv), (INV-fac), (DES) and (DES-inv). This holds already for one object, 1-cells and inv-marked 2-cells. **Proved** (`notes/marking-alternatives.md` Theorem 3.3), by reduction of the unit problem of finitely presented monoids (Narendran–Ó'Dúnlaing–Otto 1991).

**The evidence layer.** It is the (S-intro) and (S-sub) part of the scheme rules (§3.9), written out for Inv.
```
e ::= !                                   the judgment itself (ICaTT's evidence erased)
    | inv(t; s, s′, l, r; e_l, e_r)        inv-intro: l : s ; t → 1, r : t ; s′ → 1
    | can(coh[γ]; {i ↦ e_i})               arguments upgraded by evidence, fed to §3.3/§3.6
    | clock(u, v, f; e_1..e_4; W, σ, {e_w})  (INV-clock), for the cell w_0·f
Γ ⊢ t inv by e
```
(INV-clock) takes endomorphisms s, t of an object a, acting on cells by pre-composition (left whiskering, diagrammatic order; the word w′s is w′ ; s), a cell f : 1_x ⇛ 1_x with x : a → b, cells u : s ⇒ t and v : t ⇒ s with evidence e_1..e_4 for u;v, (tu);(tv), (tv);(tu) and t·f. It also takes a finite list W of prefix 1-cells with a successor map σ on W, and for each w ∈ W evidence e_w for a comparison w ⇒ σ(w)·s. It concludes that w_0·f is invertible, where w_0 is the first word. It is sound in every model (the clock criterion: following σ gives an infinite chain of comparisons, and each copy of s pays for one level of the reversal tower). It covers the known pattern that needs an infinite tower: two directed cylinders whose composite is invertible.
Evidence `!` is the judgment, by definition. Evidence is checked structurally, and the new terms it introduces are type-checked, so the layer is decidable. It only adds derivations, so everything §3.3 derives is kept. It is used where a judgment needs a cell that is invertible by data: substitution into a marked variable (the "equivalence certificates" of CaTT_lim) and the premises of the propagation rules. Destructors on evidence follow ICaTT without equations. The judgment's own t⁻ˡ is linv(!).
- **Agda-checked**: the checker (`Gray/MarksSaturation.agda`) with inv-intro in every dimension (`invN`, agreeing with the dimension-1/2 forms; a 3-cell example), the two examples, and (INV-clock) (`clock`) with the four-mark example of the r3 answer certified (ledger S21 (a), (e)).
- **Proved on paper**: soundness, for well-typed evidence (the Agda checker type-checks the evidence terms). For (INV-clock), soundness is the clock criterion of the verified r3 answer. It is proved for strict Gray ω-categories, and for the weak case by coinductive completion of the ordinary homs (citations checked against the sources).
- **Open**:
  - **No complete certificate language exists in L** (verified researcher answers, `notes/conjectures/answered/invertibility-certificates-r2-2026-11-23.md` and `-r3-2026-11-23.md`; `notes/marking-alternatives.md` §§9–10). A finite marked computad has an invertible 3-cell that no finite certificate reaches. More strongly, invertibility in free L-models is not recursively enumerable. Nonhalting reduces to it, even for one fixed computad. So no decidably checked evidence language is complete, and no maximal one exists. `inv` and the evidence layer are decidable sufficient criteria, permanently incomplete in L, as principle 0.6 allows; in P they are complete. A development that needs a cell outside them declares it `inv` as a hypothesis.

**`ps` is declared, never certified from data.** Freely attaching a generic cell y before t makes y ⊗ t invertible iff t is invertible (Ara–Maltsiniotis B.6.5–6; verified researcher answer, `notes/conjectures/answered/invertibility-certificates-2026-11-23.md`). So in a context without `ps`, `grpd_k` or `ord` marks, a term that is pseudo in every model is invertible in every model (`notes/marking-alternatives.md` Prop. 8.2). The evidence layer therefore has no Ps-intro rule: pseudo-ness enters only through declared marks and (PS-fac)/(OP-ps). **Proved**, from the verified answer.

**Rejected forms.** Marked arrow types need subtyping, or they duplicate every coh by its annotation. Complicial thinness replaces `coh` rather than marking it, and its saturated form is undecidable by the theorem above. Modes on objects or 1-cells cannot carry cell-level marks: two lax transformations between the same functors can differ in being pseudo. A mode on the hom amounts to a marked arrow type or a second kind of 2-cell.

## 3.8 Open surface questions

**Q3.1. Where marks are written.** The kernel has no defaults: every mark a derivation needs is a declared mark or derived by §3.3.
- *Option M0: the user writes every mark the rules need,* including `inv` on derived cells. Nothing is inferred; far more annotation (≥ 6 marks for an adjunction).
- *Option M1: marks only on declarations* (`ps`, `inv`, `grpd_k`, `ord`), everything else derived by §3.3. One mark per pseudo structure cell. Forgetting a mark makes a proof fail to check, which is visible.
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

The note proposed M1; the choice is left open here.

**Q3.2. Whether the surface offers a `pseudo` abbreviation.** The kernel has the judgment `ps` only; ps* is defined from it (§3.2).
- *Option A: offer `pseudo` as notation for ps on a cell and on the cell variables of its iterated boundaries.* Matches the meaning in P and saves writing the boundary marks; elaborates to kernel `ps` marks.
- *Option B: no abbreviation; the user writes `ps` on each variable.* Nothing hidden. Worked example: a pseudo modification m : β ⇛ β′ between lax transformations is declared `ps` in either option, and its naturality cells α ⊗ m are derivably invertible (ledger S47). Under A, `pseudo` on m would also mark β and β′, which is a stronger hypothesis and a weaker theorem.

**Q3.3. How object marks are supplied.** Under uniform L, inner interchange is directed in every object unless marked. The same question applies to `iord` and `split`. Whatever the surface does, the kernel context it produces carries every mark on its variable, so a mark is always a hypothesis of the statement proved. Files carry no meaning, so no option is a per-file default (chapter 0, §0.1). (Whatever the scope, with (COH-ord) an `ord` object is ordinary in the full two-tier sense, whatever the marks of other objects, §3.6. Heads that mix `ord` and non-`ord` objects are decided in the mixed quotient by a sound sub-procedure, chapter 2, §2.3; the exact test is ledger E15(a).)
- *Option A: per object declaration* (`(C : ⋆)^ord`). Precise; most objects in ordinary use need the mark.
- *Option B: the surface infers the weakest marks a proof needs* (§0.5 allows inferring marks). It writes each inferred mark into the elaborated context, and the user can ask to see it. Nothing is assumed that the proof does not use. Inference has to be decidable; it needs no conservativity proof, since the kernel checks the declaration in the elaborated context with the inferred marks (§0.5). An error appears only when a needed mark contradicts a declared one.
- *Option D (proposed by Anthony, 2026-11-24): sections.* A delimited block `begin S … end S` declares assumptions (variables with their marks) once; each declaration inside is elaborated with those assumptions prepended to its context, and after `end S` it is stated with them as ordinary hypotheses. A section is explicit syntax with a visible scope, so it is compatible with files carrying no meaning (§0.1), and its elaboration is context extension, so conservativity is immediate. Design point: whether a declaration receives every section assumption or only those its statement and proof use (the Coq-style choice, more general by §0.4); with used-only, D composes with B, which can further weaken the marks of the variables used.
- *Worked example.* A lemma about a composite of invertible 2-cells inside an object C needs C `iord` or `ord` (§3.6 Example (b)). Under A, the author writes `(C : ⋆)^ord` in the lemma. Under B, the surface infers the mark the proof uses and shows it in the lemma's elaborated statement. Under D, the author writes `(C : ⋆)^ord` once in a section. This lemma, L₁, is discharged with C `ord`. A second lemma L₂ in the same section that mentions C but uses no interchange inside it is also discharged with C `ord`, because the mark belongs to the declaration, unless D is combined with B, in which case L₂ gets C unmarked.
- *Comparison by generality (§0.4).* A statement is more general the fewer marks its context carries. A states exactly what the author writes, which is as general as the author's care. B states the weakest marks the proof uses, so it is the most general by construction, and A is its special case where the author writes the marks out. D with used-only scoping drops unused assumptions per declaration, but on its own it keeps every declared mark on the assumptions a declaration does use, so it sits with A (L₂ above is over-marked).
- *D combined with B.* The two are independent: D decides **which assumptions** a statement has, B decides **which marks** they carry. At `end S`, each declaration is stated over the section assumptions it uses, with the weakest marks its proof needs. A mark written in the section acts as an upper bound and as the tie-breaker where the minimum is not unique (see *What B needs*). This gives D's ergonomics (assumptions written once) with B's generality (each statement assumes only what its proof uses). Used-only scoping needs strengthening (dropping unused context variables), standard for CaTT-style systems but not formalized here (`notes/lax-sc-completeness.md` §4 relies on it too).
- *What B needs.* Marks on an object range over a lattice: none, `iord`, `split`, both, `ord` (sub-selections of Split are not marks, so the lattice stays finite; chapter 2, §2.3). Every rule is monotone in the marks. So the assignments that make a proof check form an up-closed subset of a finite lattice, and finding its minimal elements is decidable, though naively exponential in the number of objects. The minimum need not be unique: for EH with a and b both `inv`, {C `iord`} and {C `split`} each suffice and are incomparable, so B must report the minimal choices when there are several and let the author pick, or accept a written mark (A) that settles it.
- *Option E: `ord` by default, generalize afterwards* (`notes/kernel-uniform-vs-two-tier.md` §7). The surface writes `^ord` on every object binder unless the user writes `^lax`, `^iord` or `^split`. So elaboration, insertion and `inv` run in the two-tier fragment, where the checker is certified, `inv` is decided exactly (Prop. 6.1 of `design-decisions.md`) and strict associators and units are conservative (Q0.3). An optional pass then drops each `ord` mark the finished term does not use, re-checking in the kernel each time. That is B's downward search, run after elaboration instead of during it. Statements end up as general as under B. The difference is that B puts F_V's semi-decidable searches ((COH-cert), directed insertion) on the critical path of ordinary proofs, and E only in the optional pass. Objects formed by ⊗ or glue are `ord` under E only once ledger S61 supplies the clauses. Worked examples (Eckmann–Hilton at `iord`, a lax target, ℕ) are in the note.
- *Recommendation: D with used-only scoping, combined with B, with written marks always accepted.* Sections remove the repetition that makes A tedious; inference keeps every statement as general as its proof allows; a mark written in the section settles the cases where the weakest marks are not unique. Costs: B's decision procedure over mark assignments and D's used-only discharge (strengthening); their output is checked by the kernel (§0.5), so neither needs a conservativity proof to be used. The choice is Anthony's (ledger S6).

## 3.9 Marks as declared towers (schemes)

An `inv` mark is a finite name for an infinite tower: (DES) gives the first level, and the marks on λ_t and ρ_t give the rest. It never touches the side condition. So it is one instance of a general form, a **scheme**: a finite marked context extension over a generic cell of dimension n, suspension-stable, read coinductively. A scheme is written inline in the mark, like μΔ in chapter 9, so files carry no meaning.

```
Inv(t : u → v)  :=  ∃ s, s′ : v → u.  ∃ l : s ; t → 1_v [Inv].  ∃ r : t ; s′ → 1_u [Inv]
Ps(t)           :=  ∀ y with hd(y) ≥ 1 composed before t.  (y ⊗ t) [Inv]      (ps* is defined from Ps, §3.2)
Grpd_k(C : ⋆)   :=  ∀ t with 0-target C and hd(t) ≥ k.  t [Inv]
Trunc_n(C : ⋆)  :=  ∀ u, v parallel cells into C of level ≥ n + 1.  ∃ f : u → v [Inv]      (n ≥ −2; at n = −2 the cells are objects c and the clause gives c → C)
```

**Generic rules.**
- (S-mark) A marked variable carries its scheme.
- (S-proj) Projections onto the ∃-clauses: for Inv these are (DES).
- (S-intro) Clause cells with evidence for their marks: for Inv this is inv-intro (§3.7).
- (S-∀) Instances of ∀-clauses: for Ps this is (PS-fac), for Grpd_k it is (OBJ-k), for Trunc_n with (S-proj) it is (T-fill) and (T-ctr) of chapter 9, §9.1, whose formers fill and ctr are Trunc_n's projections. In general ∀-clauses have no intro (`notes/marking-alternatives.md` Prop. 8.2: for Ps a generic-cell intro collapses into Inv). **Exception (`notes/grpd-locality.md` §9; ledger S51(d)):** Grpd_k and Trunc_n have a witnessed, one-level ∀-intro. (GRPD-intro): from a term giving inverse data for a generic hom-dimension-k cell α of 𝒦(X, C), with X : ⋆ generic, conclude C grpd_k. (TRUNC-intro): from C grpd_{max(n+1,1)} and a term giving an invertible filler for generic parallel level-(n+1) cells of 𝒦(X, C), conclude C trunc n (n ≥ −1). These are sound in Cat_ω (sketch, independently checked: one level suffices by genericity in X and completeness). Checking an instance is type checking in an extended context. The per-former h-level clauses of chapter 9 (§9.1) stay as syntax-directed shortcuts and are admissible from these intros (sketch).
- (S-sub) Substitution into a scheme-marked variable supplies evidence (S21(c)).
- (S-coh′) A coherence-case coh carries P when P passes the **generic check**: P's base is a disk, and at the generic identity t₀ = 1_u over Dⁿ⁻¹, each clause cell can be chosen as a coherence-case coh over Dⁿ⁻¹, recursively for the schemes the clauses name. Proved on paper; Agda-checked on examples (`Gray/MarkSchemes.agda`, evidence `cohS`). The simpler condition "every scheme whose clause types are built from t and earlier clause cells" is false: an arrow from the target of t back to its source fails at 1_f (`notes/mark-schemes.md` §8.2, §9.1).

**What stays specific to Inv.**
- *Closure.* Inv's closure rules are (COH-inv), (OP-inv), (INV-fac), (INV-obj), (DES-inv) and (PS-fac), with their uniform forms (§3.6). At coherence heads most of them are derived from (COH-cert); the `ps`-reading clauses, the two-tier rules under (COH-ord), and (OP-ps_S′) stay kernel rules (§3.6, *Kernel form*). Closure is a theorem about particular schemes, not about all of them: idempotent structure is not closed under composition.
- *Closure for user schemes.* No decidable closure criterion exists (verified researcher answer, `notes/mark-schemes.md` §8). A user scheme gets a closure rule only through a closure certificate (a finite postfixed family of paste templates with recipes, §9.2 there).
- *Proof-irrelevance.* Inv is a **property scheme** (its towers are unique up to contractible choice in the intended semantics), so projections may depend on t only. Other schemes are proof-relevant, and their projections take evidence, as in §3.7. LAdj (adjoints at every level, two triangles) is **not** a property; the half-adjoint scheme HAdj (one triangle, η and ε invertible) is, with the support of Inv (`notes/mark-schemes.md` §9.3).

**Kernel form (`notes/design-decisions.md` §9; ledger S39).** Schemes are the kernel form of cell marks: Inv, Ps, Grpd_k and Trunc_n (the h-level `trunc n` of chapter 9, ledger S49(e)) are built-in instances, whose closure rules (§3.3, §3.6) are their closure certificates, and a user scheme gets closure, and entailment to another scheme, only by a checked certificate. In U1 a P-marked variable adjoins P's clause cells to F(Δ, μ). Entailment between built-in marks is **defined** as inclusion of saturated orthogonality classes (U3); the table of §3.2 is its list of proved instances. The generic rules are sound (`notes/mark-schemes.md` §9.5, Theorem 9.5: towers are the final coalgebra of a polynomial functor, the rules are its projections, Lambek inverse and reindexing, and certificates are coalgebras).

**Not schemes.** `split` and `ord` are the equational object modes of U2. `ord` kills every inner letter, so its quotient is 𝔉 (requirement 4). `split` imposes Split, which is admissible and decidable, as is every selection of its schemas (chapter 2, §2.3). No law outside Split is a mark: admissibility of an arbitrary law is co-r.e.-hard and not closed under unions, so a declared law could not be checked (`notes/split-marks-review.md`, `notes/no-go-reexamined.md` §3). `iord` is a U1 invertibility mark over inner letters of every shape. All three remain object modes. Their coherence towers range over every pasting shape (E12, E13), which no finite scheme can name.

**Gain.** Towers the `inv` marks cannot express become declarable, for example right inverses at every level and adjoints at every level. Every judgment of §3.3–§3.7 is unchanged.

**Status.** Soundness of the generic rules: **proved** (Theorem 9.5). **Agda-checked:** towers as a final coalgebra with projections, ∀-clauses, intro, substitution, and closure and entailment certificates as coalgebras, with a strict Inv instance (`Schemes/Tower.agda`); certificates as syntax, interpreted over an abstract kernel (`Schemes/CertSyntax.agda`); an evidence calculus covering (S-mark), (S-proj) on variables and their clause cells, (S-intro), certificates and (S-sub), interpreted into towers (`Schemes/Evidence.agda`); for dimensions 1–2 the generic checker, ICaTT's inv-intro as the generic intro of Inv, and an RInv tower (`Gray/MarkSchemes.agda`). Open (ledger S35 (d), (f)): projections of derived evidence, (S-∀) and entailment certificates in the evidence calculus, and instantiating its kernel by the L syntax. The closure criterion for general schemes and the property criterion are open (ledger S35, `conjectures/outbox/mark-scheme-closure.md`). **Source:** `notes/mark-schemes.md`.
