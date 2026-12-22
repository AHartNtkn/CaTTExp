# Unifying the engine's mechanisms (ledger S37)

> **Current state (2026-12-16):** U1 (one mark judgment) and the reading of colimits and free objects as initial models were adopted, and the binding former is now BREP. Current statement: `spec/03-invertibility-markings.md`, `spec/06-limits-representables.md` §6.3, `spec/09-ordinary-math.md` §9.3; U4.6-L stays open (ledger S37(e′)). The text below is the research record and may describe superseded designs.

*Thread "Unify the engine's disparate mechanisms", 2026-11-25. Anthony (project chat, 2026-11-25): "I suspect there's been a lack of thought around the coherence of the overall engine design. I suspect it would be possible to replace some of the existing commitments with more general infrastructure that would unify and simplify and allow the disparate systems to properly talk to and collaborate with each other." Agda: `src/CaTTExp/Binder/FreeModelMark*.agda`. Coordinated with the markings thread (MKL), which owns S36 (object marks on object terms, PR #627); nothing here redoes S36.*

## 0. Summary

The engine grew one mechanism per problem. Surveying all of chapters 1–9, most of these mechanisms are instances of four general principles. Each principle is stated below with what it replaces, what is proved, and what is open.

- **U1. One mark judgment, read in the free model of the marked context (§2).** Every rule that concludes a mark on a coherence reads only the head (Δ, A) and the marks of the arguments. The general rule is: coh_{Δ,A}[γ] has mark m when the head's forced value has m in **F(Δ, μ_γ)**, the free model of Δ with the marking μ_γ pulled back from γ. The fifteen propagation rules of spec chapter 3 ((COH-inv), (OP-inv), (INV-fac), (INV-obj), (PS-fac), (OBJ-k) on coherences, (INV-fac_V), (PS-fac_V), (ORD), (INN-fac_S), (OP-inv_S′), (OP-ps_S′), the marks of (COH-ord)) become sound **decidable fragments** of that one predicate.
  - [proved] Soundness of the general rule, by one factorization argument, in every model class the spec uses (§2.3).
  - [proved] For plain CaTT (P), the two clauses (COH-inv) and (OP-inv) compute the predicate **exactly** (§2.5).
  - [Agda] Any rule of this shape whose conclusion is monotone in the argument marks is substitution-stable, with renaming, substitution and the kernel checker for free. Positive clause lists are monotone by construction. The binder kernel's two existing mark judgments (`varMark`, `headMark`, used by UNI-inv) are proved to be instances (§2.4).
  - [conjecture, outbox] Over pasting contexts the predicate is decidable in V + S. The non-r.e. result of the certificates line is about non-pasting computads and does not apply (§2.6).
- **U2. Object marks act on acceptance through the same free model (§3).** The side condition of (coh) computes in F(Δ, μ_Δ), the free model of the head's own marked context. (COH-ord), the split marks and the open mixed case E15 are instances of this one rule. Soundness is the same factorization. Decidability of the mixed case is E15 (MKL) and is not settled here.
- **U3. Marks are locality classes (§4).** Read semantically, every mark is right orthogonality to a set of maps between finite computads: `inv`, `ps`, `grpd_k`, `trunc n`, `⋆^{≤n}`, the marks of partially lax limits, INIT's `inv` marks, and L-×'s hypothesis. Closure of marks under limits, INIT's mark condition and the entailment relation then follow from one argument each. For the inner marks (`ord`, `iord`, the splits) this reading holds **exactly when** MKL's hypothesis (PW) does, which explains where (PW) comes from and reduces S36(b) to S36(a).
- **U4. One representability schema for object formers (§5).** Every object former in chapters 6–9 states that some functor of a test object is represented, by filler heads of the same shape. INIT is the covariant form. Its dual restricted to contexts in which X occurs only as a source (REP) is the contravariant form. Colimits, free objects, ATTACH, truncations and higher inductive objects are INIT instances. Limits, ⊤, cotensors, commas and hom objects are REP instances. With multimap entries in contexts (chapter 8 already has them), ⊗ is an INIT instance and \, / are REP instances.
  - [sketch] colim_Γ[γ] ≃ μ(Cocone(Γ; X)[γ]) at every level. FREE is INIT of the generic-diagram context, which closes S23 by definition.
  - [proved] A Morita lemma: two positive contexts with equivalent models have equivalent initial models. This turns §7.4 (free objects as lax colimits of the point, open from dimension 3) into a context-equivalence construction that RC supplies.
- **U5. Naming cells that are not forced (§6).** The forced lift (D), the native letter heads (E) and chapter 9's lax-functor rule dcoh_S are one principle: a head is a context, a type and an intrinsic name, and the name is empty exactly when the filler is forced. dcoh_S is already an (E)-style rule in the kernel, named by support: a precedent for (E)-style intrinsic naming. It is not an inhabitation loss for (D), so it is not evidence on S11's (i′) (corrected 2026-11-25 with S11's owner).

Every open item is listed with its owner in §8 and in the ledger (S37).

## 1. Inventory: what the engine has, grouped by the job each piece does

| Job | Mechanisms today | Where |
|---|---|---|
| **Say a term has a property** | `inv`, `ps`, `ps*` on cells; `grpd_k`, `iord`, `ord`, `lsplit`, `rsplit`, `trunc n`, `⋆^{≤n}` on objects; marked diagram variables of partially lax limits; INIT's `inv` marks; mark schemes | ch. 3, §6.1, §9.1, §9.3, §3.9 |
| **Propagate a property** | 15 propagation rules, each with its own soundness lemma; (DES-inv); (UNI-inv); INIT's invertible conclusions; LIFT's and GB-cut's invertible comparisons; T-inv, T-fill, T-ctr; per-former rules for object marks (S36) | ch. 3, §6.2, §7.1, §8.3, §9.1–9.3 |
| **Decide which coherences exist** | SC_𝕋 in ν, 𝔉, F_{V+S(Δ)}; (COH-ord) in 𝔉; split marks via S(Δ); E15 (mixed) open; forced lift | ch. 2, §3.6 |
| **State a universal property** | lim/λ/uni_n (horn form, every n); colim/couni (separate instance); FREE/GEN/LIFT_k; GB-cut_{ρ,n}, GB-dcut; INIT-J1/J2 (higher derived via cotensors); DESC-glue/uni; DJ; L-× row; GB-shape row | ch. 6–9 |
| **Name a cell whose filler is not unique** | forced lift (D) with letter heads (E) as fallback; dcoh_S carries its support; RC terms; canonical Gray terms | §2.2, §9.8, ch. 5 |
| **Check a context class** | ⊢ps; positivity (INIT); sort discipline (ch. 8); ⊢hpol (above the kernel) | ch. 1, 4, 8, 9 |

**The formalization shows the same fragmentation.** The mark rules are encoded at least eight times, and no two share the judgment: `Gray/Marks` (two-tier rules), `Gray/MarksB*` (with destructors), `Uniform/Marks` (superseded), `Uniform/MarksRepaired`, `Uniform/SplitMarks`, `Uniform/InnerInv`, `Binder/Mark` + `HeadMark` + `UniMark` (the kernel's own), `Uniform/ObjectMarks` (S36), and `Gray/MarkSchemes`. Each proves its own substitution lemma, or none. The kernel with binders, where everything is meant to meet, sees only `varMark` and one `inv` axiom per head.

## 2. U1. One mark judgment

### 2.1 The rule

Fix the kernel's syntax with binders (`CaTTExp.Binder`). A **marking** of a context Δ assigns to each variable a set of marks. For a term judgment Γ ⊢ coh_{Δ,A}[γ], the **pulled-back marking** is

```
μ_γ(x) := { m : Γ ⊢ x[γ] m }        for each variable x of Δ.
```

The mark judgment Γ ⊢ t m has four rules, one per kind of term:

```
(VAR)   (x : A)^{…, a, …} ∈ Γ,   a ⊑ m                         ⟹  Γ ⊢ x m
(CST)   m ∈ cstHas(c)                                          ⟹  Γ ⊢ c m
(HEAD)  m ∈ headHas(h, y)                                      ⟹  Γ ⊢ h_y[σ] m
(COH)   the forced value c_{Δ,A} has m in F(Δ, μ_γ)              ⟹  Γ ⊢ coh_{Δ,A}[γ] m
```

- ⊑ is S36's entailment between marks.
- (HEAD) covers every head whose conclusion carries a mark: (DES-inv) on t⁻ˡ, t⁻ʳ, λ_t, ρ_t; J2's (UNI-inv); INIT's invertible rec_y, uni, uni_y; LIFT's β; GB-cut's ε; T-fill's fill(u, v). The head's arity may itself be marked (DES needs `(t)^inv`), which the kernel already checks through `marksOK`.
- **F(Δ, μ)** is the algebra presented by the free model F_{V+S(Δ)}(Δ) (chapter 2) together with, for each variable x and each mark in μ(x), the mark's **relations**:
  - x `inv`: a new cell x⁻ with reversed boundary and the equations x ∗ x⁻ = 1 and x⁻ ∗ x = 1;
  - an object a marked `grpd_k`: the same, for every cell of hom-dimension ≥ k whose hom lands in a;
  - a marked `iord`: the same, for every inner letter landing in a;
  - a marked `ord`: every inner letter landing in a set equal to an identity;
  - a marked `lsplit` (`rsplit`): already in V + S(Δ).
  
  Write q_μ : F(Δ) → F(Δ, μ) for the quotient map. "c has `inv` in F(Δ, μ)" means q_μ(c) has a two-sided inverse.

`ps` is the ∀-mark "y ⊗ t is invertible for every positive y composed before t". For it, (COH) reads the same predicate on the generic extension Δ_y^k = ΣDᵏ ∨ Δ, one k at a time. A uniform-in-k test is what (OP-ps_S′) supplies, so ps stays with its current clauses (§2.6).

### 2.2 What it replaces

Each current rule is a sufficient condition for (COH) in one model class. The table gives the reading.

| Current rule | Its condition, read in F(Δ, μ_γ) |
|---|---|
| (COH-inv) | the value is an identity, so it is invertible in every quotient |
| (OP-inv), (OP-inv_S′) | the value is a path whose top letters are invertible in F(Δ, μ_γ) (cases (i)–(iii)) |
| (INV-fac), (INV-fac_V) | a Gray cell with an invertible factor is invertible in F(Δ, μ_γ) along criterion (1) |
| (INV-obj) | a Gray cell with all factors objects and all `inv` |
| (PS-fac), (PS-fac_V) | the definition of ps, applied to an argument (premises relaxed from ps* to ps 2026-12-14, ledger S47). **Correction 2026-12-15:** not a condition in F(Δ, μ_γ), which has no `ps` relations. With β `ps`, not `inv`, α ⊗ β is not invertible in the quotient (Proposition U1.4(3)), so (PS-fac) is a separate kernel rule (`design-decisions.md` §6.7, Gap A) |
| (OBJ-k) on coherences | the value lands in a hom into a `grpd_k` object, inverted by the relations |
| (ORD) | the value is an inner coherence, and inner letters into an `ord`/`iord` target are inverted or trivial |
| (INN-fac_S) | the split relation plus an invertible input inverts the inner interchanger (M6) |
| the marks of (COH-ord) | F(Δ, μ) factors through 𝔉 when all objects are `ord`, so the two-tier rules apply. **Correction 2026-12-15:** only for the saturated quotient. The original-only F(Δ, μ) is not 𝔉 from degree 5 on (free-model r3/r4), so these rules are kept in the kernel (`design-decisions.md` §6.7, Gap B) |

So the chapter-3 rules are **derived**: each is a lemma of the form "in F(Δ, μ), the value is invertible whenever …", and each soundness proof in `uniform-marks.md` §8 and `invertibility-markings.md` §2 is exactly that lemma. What is new is that the kernel rule is the predicate itself, and the lemmas become a decision procedure for it.

### 2.3 Soundness

**Theorem U1.1 [proved].** Let M be a model in any of the spec's classes: algebras of an admissible theory E ⊇ V + S with strict inverses (chapter 3, §3.6 semantics), strict Gray-enriched categories (§3.3), or strict ω-categories (P). Suppose every argument's marks are sound in M: for every x of Δ and m ∈ μ_γ(x), the cell ⟦x[γ]⟧ has the property m. Then ⟦coh_{Δ,A}[γ]⟧ has every mark (COH) gives it.

*Proof.* ⟦coh_{Δ,A}[γ]⟧ = ⟦γ⟧_*(c_{Δ,A}), where ⟦γ⟧_* : F(Δ) → M is the algebra map induced by γ (requirement 5, spec §2.2). Each relation of F(Δ, μ_γ) holds in M under ⟦γ⟧_*:
- an `inv` relation at x: M has a chosen strict inverse for ⟦x[γ]⟧, and the image of x⁻ is sent to it;
- a `grpd_k`, `iord` or `ord` relation at an object a: a cell whose hom lands in a is sent to a cell whose hom lands in ⟦a[γ]⟧, where the mark holds by hypothesis;
- the split relations are part of S(Δ) and hold by the same argument as (coh)'s own soundness (spec §2.3, Semantics).

So ⟦γ⟧_* factors as φ ∘ q_{μ_γ} by the universal property of the presentation. Algebra maps preserve inverses, and an identity or the equations above are preserved, so φ(q(c)) has every mark q(c) has. ∎

Soundness of the whole judgment follows by induction on terms: (VAR) by certification of substitutions, (CST) and (HEAD) by the soundness of each head's rule, (COH) by Theorem U1.1.

The proof uses nothing specific to any mark beyond "its relations hold in M at the denoted cell". That is the single argument behind all the per-rule soundness lemmas.

### 2.4 Substitution and decidability, once [Agda]

`CaTTExp.Binder.FreeModelMark` builds the judgment of §2.1 for the binder kernel from four parameters: an entailment ⊑, the constants' marks, the heads' marks and an **oracle** `cohHas Δ A f m` for (COH), where f is the pulled-back marking. It proves the kernel's three hypotheses on a mark judgment:
- `markVar` (MarkVar): a variable has the marks of its entry;
- `markRen` (MarkRen) and `markSub` (MarkSub): renaming and substitution preserve marks, by one induction on typing (`mark-map`, `pull-map`);
- `up`: the judgment is closed upward under ⊑.

The hypotheses are reflexivity and transitivity of ⊑, upward closure of the three data, and **one structural hypothesis**, `coh-mono`: more marks on the arguments never remove a mark from the coherence. With these, substitution (`Binder.Subst`), presupposition and the certified checker (`Binder.CheckWith`) hold for the kernel with this mark judgment, as they do for any mark judgment satisfying MarkVar, MarkRen and MarkSub.

`CaTTExp.Binder.FreeModelMarkPos` shows that monotonicity is a property of the **form** of the rules. A clause concludes a mark when a condition on the head holds and a **positive** Boolean formula over atoms "argument i has mark m" holds. Every rule of chapter 3 has this form. `evalP-mono`, `cohC-mono` and `cohC-up` prove the hypotheses for every clause list. So any clause list, sound or not, inherits renaming, substitution and decidability, and only its soundness remains to be proved.

`CaTTExp.Binder.FreeModelMarkInstances` proves that the kernel's existing judgments are instances, pointwise on every context, mark and term:
- `varMark-is-markTm`: rule (MARK) alone is the judgment with no clauses;
- `headMark-is-markTm`: `HeadMark` (used by `UniMark` for UNI-inv) is the judgment with headHas b y m = (m is inv) ∧ inv? b y.

`CaTTExp.Binder.FreeModelMarkCatt` instantiates the judgment for plain CaTT with the two clauses of §2.5, on the binder kernel's `cattSide`, and checks by evaluation:
- the composite of two `inv`-marked arrows is `inv`, and with one argument unmarked it is not;
- the identity coherence on an object is `inv` with no marks;
- substituting `inv`-marked variables into an unmarked composite creates the mark.

What the Agda does not contain: the free model F(Δ, μ) itself, and Theorem U1.1. The oracle is a parameter. Its soundness is §2.3 on paper, and for the uniform core it depends on the free-model layers that S3a has not yet built.

### 2.5 In plain CaTT the two clauses are exact [proved]

**Proposition U1.2.** Let Δ be a pasting context of dimension n, M a set of its variables, and coh_{Δ,A} a head of plain CaTT. Its value is invertible in F_ν(Δ)[M⁻¹] iff the head is in the coherence case, or it is in the operation case and every variable of Δ of dimension n is in M.

*Proof.* (⇐) Coherence case: Benjamin–Markakis (arXiv 2406.12127, Prop. 16). Operation case: the value is the composite τ_Δ, a pasting of the top generators whiskered by lower cells. Whiskering preserves invertibility and composites of invertible n-cells are invertible (BM Thm 33 in the weak case, immediate in the strict case).

(⇒) Suppose the head is in the operation case and the top variable x is not in M. Let N be the strict ω-category with one cell in each dimension below n, the monoid (ℕ, +) as its n-cells (every composition along k < n is addition, which is well defined and commutative by Eckmann–Hilton for n ≥ 2), and identities above n. Define a strict functor Φ : F_ν(Δ) → N on generators: every variable of dimension below n goes to the unique cell, x goes to 1, and the other top variables go to 0. Every variable in M goes to an invertible cell (a unique cell or 0), so Φ factors through F_ν(Δ)[M⁻¹]. The top-dimensional part of τ_Δ contains each top generator once (it is the total cell of the Steiner complex), so Φ(τ_Δ) = 1, which is not invertible in ℕ. So τ_Δ is not invertible in the localization. ∎

The weak and strict localizations give the same answer: (⇐) holds in the weak free model by BM, and a cell invertible in the weak localization stays invertible in the strict one, so (⇒) transfers. So in P the kernel's two clauses compute the free-model predicate exactly, and (COH) adds nothing new there. The Agda instance `FreeModelMarkCatt` is that clause list.

### 2.6 In uniform L: decidable fragments, and one conjecture

In V + S the current clause list is sound and not complete:
- E13's verified answer and the r2 answer (`uniform-marks.md` §8.6) computed the predicate on **single Gray cells** over principal disk trees: criterion (1) is exact there. That is the predicate of §2.1 on the arities ΣD^{d₁} ∨ … ∨ ΣD^{dₙ}.
- Nothing yet computes it on an arbitrary forced value over an arbitrary pasting context.

**What the certificates line does and does not show.** Invertibility in free L-models is not recursively enumerable, even for one fixed finite marked computad (`marking-alternatives.md` §10). The computad there is built from a Turing machine and has loops: it is not a pasting context. The r2 undecidability result for letters on composite operands likewise uses matching contexts with group relators. Over a **pasting** context Δ with a set of marked generators, nothing is known either way. Free algebras on pasting diagrams have no non-identity invertible cells (positivity, (M5)), and the question is how much the localization at M adds.

**Conjecture U1.3 (as first stated; refuted 2026-11-29).** For every admissible theory E between V and T₁₂, invertibility of a cell in F_E(Δ)[M⁻¹] is decidable, uniformly in the pasting diagram Δ, the marked set M and the cell.

**U1.3 is false over the class of all admissible theories** (`conjectures/answered/free-model-invertibility-2026-11-27.md`, researcher, verified 2026-11-29). For any P ⊆ {3, 4, …} there is an admissible E_P with V ⊆ E_P ⊆ 𝔉 and exactly V's free algebras on pasting diagrams. E_P adds laws whose premise is that a generator has an inverse, which positivity makes vacuous on free algebras. On Σ[2] ∨ Σ[4] with one marked 2-generator, a computable family of degree-5 letters c_p has q(c_p) invertible iff p ∈ P. Taking P non-recursive makes the problem undecidable for one fixed r.e. admissible theory. Letterwise invertibility fails as well, already for V + L(d): a two-letter path becomes an identity although neither letter becomes invertible.

The quantifier over all admissible E was too broad. The kernel uses five fixed theories, V + S for the four S and 𝔉, none of which has conditional laws. **Conjecture U1.3′.** For each of these five theories, invertibility in F_T(Δ)[M⁻¹] is decidable uniformly in (Δ, M, c), with an explicit criterion. Prompt `conjectures/answered/free-model-invertibility-r2-2026-12-03.md`, **answered 2026-12-03 and verified 2026-12-14**: at 𝔉, U1.3′ holds in every dimension (top-row test, letterwise); in each of the four V + S invertibility is **not letterwise** (a cell h(A, B)·e₁ on a 3-dimensional pasting diagram) and is semi-decidable by certificates. Whether it is decidable in V + S is the open remainder, asked together with E15(a) in `conjectures/answered/free-model-invertibility-r3-2026-12-14.md`, **answered in part 2026-12-14**: still open in general (Q1), but with all original inner letters killed the Gray test (G3) is exact through degree 4 for every S, through degree 5 only with both splits, and fails in degree 6 in every setting. Round 4 (`conjectures/answered/free-model-invertibility-r4-2026-12-14.md`, verified): in the **saturated** quotient (inner letters killed also on inverse-generated inputs) with every object trivialized, the algebra is exactly the Gray localization, so (G3) is exact and equality is Gray-tableau equality in every degree; with other selectors the degree-5 obstructions persist. The kernel consequence is decided in `design-decisions.md` §6: at 𝔉 the clause list is exact (Proposition 6.1 there); in V + S the clause list gains (INN-fac_χ) and (COH-cert), a certificate premise that makes the rule complete for U1. Known in house before the answer: dimension ≤ 3 (Proposition U1.4 below).

**Proposition U1.4 (U1.3′ through dimension 3) [proved on paper, 2026-11-29; one input marked].** Let T be any of the five theories, Γ a finite pasting diagram and M a set of its generators. Write n_M(F) for the number of occurrences of 2-generators outside M in a 2-cell F (2-cells of F_T(Γ) are free paths of whiskered 2-generators, so n_M is well defined). Then for a cell c of F_T(Γ):
1. a 1-cell c is invertible in F_T(Γ)[M⁻¹] iff every 1-generator in c is in M;
2. a 2-cell c is invertible iff n_M(c) = 0;
3. a 3-cell c is invertible iff every letter of some (equivalently, every) path representing c is either a whiskered 3-generator in M or a whiskered crossing ι(F, G) of 2-cells along a 0-cell with n_M(F) · n_M(G) = 0.

The same holds with a set O of objects, since no letter of dimension ≤ 3 is inner. Invertibility in dimension ≤ 3 is therefore **letterwise, the same in all five theories, and decidable in linear time** in a term for c: the weight w_M(c) below is computed by structural recursion on any term, with no normal form and no letter decomposition, and c is invertible iff w_M(c) = 0.

*Proof.* "If": a whiskered invertible cell is invertible, since whiskering is a strict functor. A 2-cell with n_M = 0 is a composite of whiskered generators of M. A crossing ι(F, G) with F invertible is the image of the top cell of F_T(ΣD¹ ∨ ΣD¹) under the substitution α ↦ F, β ↦ G (requirement 5), and (G1) on the disk tree with two leaves of hom-dimension 1 makes it invertible in every algebra of V + S whenever either input is. Every 𝔉-algebra is a V + S-algebra through π₁, so the same holds for 𝔉.

"Only if" uses one **weight algebra 𝒦_M**. 𝒦_M has one object, and its hom is the strict ω-category H defined as follows:
- H has one object e;
- the 1-cells of H are the natural numbers, composed by +;
- a 2-cell n ⇒ m of H is a natural number x, for every n and m, and both compositions of 2-cells are +;
- H is codiscrete above dimension 2.

H is a strict ω-category, since ℕ is commutative. Composition H ⊗ H → H for the lax Gray tensor is a strict ω-functor:
- on pairs of 1-cells it is (n, m) ↦ n + m;
- on a cell paired with an identity it is the identity of that cell;
- on the square of two 1-cells it is n ⊗ m ↦ (n + m ⇒ m + n, value n·m).

These assignments respect the relations of the 2-truncation of H ⊗ H. Composing squares is bilinear, and squares with a unit factor are units because n·0 = 0. Above dimension 2, H is codiscrete, so maps into it are determined by the 2-truncation. Associativity and the unit laws hold because n·m is a symmetric bilinear form. So 𝒦_M is a category enriched in strict ω-categories over the lax Gray tensor. Input [A], used throughout the notes as "the strict model": such a category is an 𝔉-algebra, hence a T-algebra for each T through π₁.

The map σ : F_T(Γ) → 𝒦_M sends:
- objects and 1-generators to units;
- a 2-generator α to the 1-cell n_α of H, which is 0 if α ∈ M and 1 otherwise;
- a 3-generator A : P ⇛ Q to the 2-cell (n(P) ⇒ n(Q), w_A), where w_A is 0 if A ∈ M and 1 otherwise;
- every higher generator to the unique cell (H is codiscrete above dimension 2).

σ sends every generator in M to an invertible cell: the inverse of (n ⇒ m, 0) is (m ⇒ n, 0). So σ extends to F_T(Γ)[M⁻¹]. On a 3-cell, the value w_M(c) := σ(c) ∈ ℕ is additive along ∗₂, unchanged by whiskering, and equal to n_M(F)·n_M(G) on a crossing ι(F, G), because σ factors through π₁. A 2-cell (n ⇒ m, x) of H is invertible only if x = 0. So if q(c) is invertible, then w_M(c) = 0, and that forces every letter to have weight 0. Parts 1 and 2 are the same argument with the analogous models one dimension down: a category ℕ, codiscrete above, counting 1-generators outside M; and 𝒦_M itself for 2-cells. ∎

*The marked input.* Part 3's "if" direction assumes that the letters of dimension 3 on an arbitrary pasting diagram are whiskered 3-generators and crossings. This is r10's "2-word and 3-event description" through degree three, stated there for Γ_{m,n} ("the only proper 3-operations are crossings"), and the degree-three part is shared by all four settings. The "only if" direction and the decision procedure do not use this assumption.

**Toward all dimensions.** The obstruction is the inner letters: binary subdivisions (K15), inner interchangers, and the naturality and route cells. π₁ sends them to identities, so every model that factors through 𝔉 gives them weight 0. Yet in V they are not all invertible: by (G2), an inner interchanger with an invertible left input is invertible exactly when the left split holds. The weight algebra, extended with ℕ-valued products over the factors of each Gray top atom, gives a necessary outer-weight condition in every dimension. Whether this condition, together with a per-letter test for inner letters, is exact in every dimension is the general question. It is now asked as Q1/Q2 of `conjectures/outbox/free-model-invertibility-r2.md`, with (D3) listed as known. In house, the target is the all-dimensions statement: find separating V + S models for inner letters (candidates: the r5/r10 models with non-trivial inner letters), or prove that some non-letterwise cell exists.

The consequences for the design are unchanged, because the paragraph below already allows both outcomes. One point is new: a decision procedure, or even a letterwise criterion, has to be stated per theory. It cannot be inherited from statements about all admissible extensions. In particular the per-letter tests (G1)/(G2), proved for the four V + S, do not carry over to arbitrary admissible extensions: adding one conditional law can make a bare generating square invertible.

If U1.3 holds, (COH) is a kernel rule that is complete for heads in the sense of §2.5, and the chapter-3 rule list becomes its decision procedure. If it fails, the clause list stays the kernel's rule, as a decidable sufficient criterion, exactly as principle 0.6 allows. Either way the judgment's form, its metatheory (§2.4) and its soundness (§2.3) are the same, so nothing has to wait on the answer.

**What U1 does not change.** No rule of chapter 3 is withdrawn, and no judgment is lost. The saturation theorem (§3.7) is about closure under inv-intro on raw terms, which (COH) does not ask for. ps is not certified from data (§3.7): (COH) only ever reads ps from argument marks.

## 3. U2. Object marks act on acceptance through the same free model

*2026-12-14 (ledger S48): the two split marks were replaced by one mark `split` (the whole family Split), so μ_Δ^{eq} is the `split` and `ord` marks; read the split rows below with V + Split(Δ) (`split-marks-review.md` §7).*

The side condition of (coh) is a test in the free object of the head's theory. Today that theory is chosen three ways: V + S(Δ) from the split marks, 𝔉 by the separate rule (COH-ord) when every object is `ord`, and nothing yet for mixed heads (E15). Under U2 there is one rule:

```
Δ ⊢ps     Δ ⊢ t →_A u     SC_{F(Δ, μ_Δ^{eq})}(Δ, t →_A u)     Γ ⊢ σ : Δ
────────────────────────────────────────────────────────────────────── (coh)
            Γ ⊢ coh_{Δ, t →_A u}[σ] : (t →_A u)[σ]
```

where μ_Δ^{eq} keeps only the **equational** object marks of Δ (`ord` and the splits). Invertibility marks (`inv`, `iord`, `grpd_k`) do not enter acceptance. They act only through U1. The reason is that inverting a generator of a pasting diagram can create loops: inverting f in the 2-disk α : f ⇒ g makes g a loop up to equivalence. Pasting contexts are required for coherences precisely because loop-free free objects are the ones whose strict and weak versions agree (spec §4.1).

- **All objects `ord`.** The inner letters are identities, so F(Δ, μ) = 𝔉(Δ). This is (COH-ord), now an instance rather than a separate rule. **Correction 2026-12-15:** this holds for the saturated quotient, which also kills inner letters on inverse-generated cells. With `inv` marks present as well, the original-only quotient is not 𝔉 from degree 5 on (free-model r3/r4 answers). The difference matters for the certificate presentation (`design-decisions.md` §6.7, Gap B).
- **Split marks.** F(Δ, μ) = F_{V+S(Δ)}(Δ), as now.
- **Mixed `ord` (E15).** F(Δ, μ) is F_{V+S(Δ)}(Δ) with the inner letters into the `ord` objects set to identities. This is E15's F_m(Γ). Its soundness is Theorem U1.1's factorization, as E15 already notes.

**What U2 settles and what it does not.** It fixes the form of the mixed rule, so that E15 is a question about a decision procedure, not about which rule to adopt. It does not settle E15's open points, which stay with MKL: (a) decidability of SC in F_m(Γ), and (b) whether target-only `ord` suffices. **(b) is settled negatively (2026-12-14):** the target-only quotient agrees with the Gray hom through degree 4 and fails in degree 5 for every S, by a pair separated by counting H_L heads on the final hom (`conjectures/answered/free-model-invertibility-r3-2026-12-14.md`, Q3). The mechanism is a guarded equation keeping its premise in an earlier hom, not the binary outer letter MKL expected. The forced-lift condition reads the same free object, so it needs no separate treatment.

## 4. U3. Marks are locality classes

### 4.1 The reading

Each mark m comes with a set J_m of maps between finite computads (or between Gray tensors of them with test objects), and means **right orthogonality** to J_m:
- a cell t has m iff its classifying map extends uniquely (up to contractible choice) along every j ∈ J_m;
- an object C has m iff C is J_m-local: Map(B, C) → Map(A, C) is an equivalence for every (j : A → B) ∈ J_m, tensored with every test object.

| Mark | J_m |
|---|---|
| `inv` on an n-cell | Dⁿ → J_n, the walking n-equivalence |
| `grpd_k` on C | Dⁿ → J_n for n ≥ k, on the homs into C |
| `trunc n` on C | the boundary inclusions ∂Dᵐ → Dᵐ for m ≥ n + 2 (fillers) together with grpd_{n+1} |
| `⋆^{≤n}` in INIT | the same as `trunc n` |
| `iord` on C | for each inner letter ℓ on its arity Θ_ℓ: F(Θ_ℓ) → F(Θ_ℓ)[ℓ⁻¹], on the homs into C |
| `ord` on C | F(Θ_ℓ) → F(Θ_ℓ)/(ℓ = 1), on the homs into C |
| `lsplit`, `rsplit` | F(C_{2,1}) → F(C_{2,1})/(split equation), on the homs into C |
| marked diagram variable of a partially lax limit | the comparison transfor's components over it: Dⁿ → J_n |
| `ps` on t | the adjunct of t inverts the mixed cells (spec §3.4, C1″) |
| L-×'s hypothesis on B | κ_{A,W} : A ⊗ W → A × W, for all A, W |

### 4.2 What follows uniformly

**Proposition U3.1 [proved for representable marks].** If m is a locality class, then:
1. **Limits.** A limit of m-local objects is m-local, for every finite diagram and every marking of it, since Map(A, lim Dᵢ) = lim Map(A, Dᵢ) and a limit of equivalences is an equivalence. This is S36's (O-lim) for every such m at once.
2. **INIT.** If J_m is a set of maps between compact objects, the m-local objects form an accessible reflective subcategory closed under limits and filtered colimits. That is exactly INIT's condition on a mark of X (spec §9.3), so INIT with X marked m is sound, by the verified INIT answer for any presentable carrier category.
3. **Entailment.** m ⊑ m′ holds when J_{m′} lies in the saturation of J_m. For example, J_{grpd_k} ⊆ J_{iord} after saturation for k ≤ 2, because inner letters have hom-dimension ≥ 2 (S36, Lemma 2.1).
4. **One filler rule per mark.** A marked object is local, so the restriction along each j ∈ J_m has fillers. T-fill, T-inv and T-ctr (for `trunc n`), (OBJ-k) on variables and heads (for `grpd_k`), and L-× (for `grpd_2`, by Campion) are each this one statement at their mark.

**The inner marks and (PW).** For `iord`, `ord` and the splits, the table's J_m is a set of maps of hom-algebras, and the mark says something about Map(X, C) for every X. Reading it as locality for maps out of a fixed finite computad needs inner letters to be natural in X: precomposition with a 1-cell p : X′ → X must send the letter ℓ(A, B) of Map(X, C) to the letter ℓ(p ▷ A, p ▷ B) of Map(X′, C). That is exactly MKL's hypothesis (PW) (`object-marks.md` §3.4). So:

**Proposition U3.2 [sketch].** Under (PW), `iord`, `ord`, `lsplit` and `rsplit` are locality classes for sets of maps between compact objects. Then Proposition U3.1 gives both (O-lim) for the inner marks (S36(a)) and INIT with X marked `iord` or `ord` (S36(b)). So S36(b) is not a separate problem: it follows from (PW).

Without (PW) the reading fails in the expected way. If precomposition does not preserve inner letters, "C has trivial inner letters" is not stable under the limit's legs, which is the failure S36(a) records. MKL's caution stands: (PW) equates two parallel cells with the same Gray image, and E13 shows such pairs need not be equal in V + S, so (PW) needs its own argument. U3 does not supply it. It shows that (PW) is the only input. **(PW) is false in V + S as presented (2026-12-14):** p ▷ N_L(X, G) ≠ N_L(p ▷ X, p ▷ G) in degree 5 for every S, and for the outer head h already in degree 4 (`conjectures/answered/free-model-invertibility-r3-2026-12-14.md`, Q4). The failure is that V + S lacks head-transport equations, not a semantic obstruction. So Proposition U3.2 applies only to a theory that adds those transport laws (to be checked against the requirements for an admissible theory), or the inner-mark half of the limit rule must avoid (PW). Owner T1M. **Decided 2026-12-14 (T1M, `object-marks.md` §9):** the inner marks are read contextually (every cell with identity Gray image landing in C is trivial, resp. invertible), which the exact mixed (COH-ord) of E15 needs anyway. Under that reading the inner half of (O-lim) holds in every algebra of every admissible theory, without (PW) (`object-marks.md` Proposition 9.3), so the kernel keeps V. U3.2's other conclusion, INIT with X marked `iord` or `ord` (S36(b)), still needs reflectivity of the contextual class. It reduces to closure under λ-filtered colimits (reflection theorem), which is open, in-house (T1M). Admissibility of the transport closure V^tr is asked in `conjectures/outbox/free-model-invertibility-r4.md` Q3.

## 5. U4. One representability schema for object formers

### 5.1 The pattern

Every object former of chapters 6–9 says that, for a fixed context Δ of "generic data" with a distinguished object X, the functor sending a test object to the Δ-data on it is represented. Covariantly, maps μΔ → A correspond to models of Δ with carrier A. Contravariantly, maps c → νΔ correspond to models with carrier c. In each case the kernel states the correspondence by filler heads of one shape: a structure map, a filler for each boundary datum, and an invertible comparison.

| Former | Variance | Δ | Today's filler heads |
|---|---|---|---|
| colim_Γ[γ] | covariant | Cocone(Γ; X)[γ] | couni over cocone transfors, every n |
| ⟦Γ⟧ (FREE) | covariant | X with Γ placed in 𝒦(⊤, X) | LIFT_k, every k |
| C[x : a → b] (ATTACH) | covariant | derived already | — |
| μΔ (INIT), ‖A‖_n, HITs | covariant | Δ | J1, J2; higher derived through cotensors |
| U ⊗ V | covariant | (X, m : (U, V ▸ X)) | GB-cut pair row |
| lim_Γ[γ] | contravariant | Cone(Γ; X)[γ] | uni over Horn_n, every n |
| ⊤, A × B, comma, Hom_C(a, b), cotensors | contravariant | instances of the cone context | via lim |
| A\C, C/A | contravariant | (X, e : (A, X ▸ C)), (X, e : (X, A ▸ C)) | GB-cut left and right rows |

Three conventions for higher levels coexist: lim, LIFT and GB-cut state a filler at every n; INIT states n ≤ 1 and derives the rest through cotensors. The cell shapes are built separately: Tr_n and Horn_n for limits, cylinders Γ ⊗ Dᵏ for Diag, the arrow context Δ^→ for INIT, time slots for GB.

### 5.2 The proposal

- **INIT** (spec §9.3) as the one covariant former, unchanged.
- **REP**, the contravariant former, for contexts Δ in which X occurs only bare (or as X ⊗ B, B ⊗ X) in the **sources** of operations and never in a target. Its models in c are then a finite limit of representables in c, which is why REP is sound wherever finite limits exist and needs none of the exponentiability that sinks general final models (`universe-free-principles.md` §4.2). REP is lim read through its cone context. It adds no derivability. It makes the internal homs \ and / instances of the same schema.
- **One cell-shape construction.** The level-n data of a representability is Δ-data on the test object tensored with Dⁿ, relative to ∂Dⁿ. Tr_n, Horn_n, the Diag cylinders, INIT's cotensor levels and GB's time slots are instances of this one construction, which chapter 5 builds from RC.

### 5.3 What is proved

**Proposition U4.1 [argument level; levels 0–1 sketch, level n via Lemma U4.5 below].** colim_Γ[γ] and μ(Cocone(Γ; X)[γ]) have the same universal property at every level.

*Argument.*
- The cocone context is positive. Each leg q_x : γ(x) → X has an X-free source and target X. Each higher q_t is a cell between composites of earlier operations, with target X. A marked diagram variable gives an `inv` mark on its q_t, which INIT allows.
- Level 0: INIT-J1 gives, for a cocone σ with apex A, a map μ → A with an invertible comparison, which is couni at n = 0 with J2's invertible components.
- Level 1: INIT's derived level is a model morphism into the cotensor [⟦D¹⟧, A]. A model in that cotensor is a cocone whose cells may be non-invertible (Δ's cell variables carry no `inv` unless marked), so it is a lax cocone transfor. The model morphism's comparisons are invertible. That is couni at n = 1: a filler with an invertible comparison over a lax transfor.
- Level n: the same with [⟦Dⁿ⟧, A], given that coTr_n(Γ; c) is the context of cocone models in that cotensor. Written out below (Lemma U4.5), at argument level (2026-12-14).

**Lemma U4.5 (cotensor transposition) [argument level; strict model proved relative to cited results].** Call Δ *hom-shaped in X* if every entry is a cell of 𝒦(B_i, X) for an X-free object B_i, whose boundary is built from earlier entries, X-free cells and whiskering by X-free maps B_i → B_j. Cocone(Γ; X)[γ] (B = γ(x)) and Δ_Γ (B = ⊤) are hom-shaped. Then a model of Δ in the cotensor [⟦Dⁿ⟧, A], with fixed boundary model in [⟦∂Dⁿ⟧, A], is the same as a substitution of the relative cylinder context in which each entry t of Δ is replaced by its Gray cylinder **entry index first, transfor index second**, t ⊗ Dⁿ, relative to t ⊗ ∂Dⁿ.

*Argument.*
1. *Transposition at one hom.* Take [⟦Dⁿ⟧, A] := A/⟦Dⁿ⟧ (chapter 8: maps W → [⟦Dⁿ⟧, A] are multimaps (W, ⟦Dⁿ⟧ ▸ A), i.e. maps W ⊗ Dⁿ → A). L's homs are 𝒦(B, A) = Hom_lax(B, A), with maps Y → 𝒦(B, A) the maps B ⊗ Y → A (`conventions.md` §3.2, §4). Then the j-cells of 𝒦(B, [⟦Dⁿ⟧, A]) are maps B ⊗ Dʲ ⊗ Dⁿ → A, and so are the j-cells of Hom_oplax(Dⁿ, 𝒦(B, A)) (AM §A.18: Hom_oplax(X, Y)_j = Hom(Dʲ ⊗ X, Y), and Hom(B ⊗ Z, A) ≅ Hom(Z, Hom_lax(B, A))). So 𝒦(B, [⟦Dⁿ⟧, A]) ≅ Hom_oplax(Dⁿ, 𝒦(B, A)), naturally in B, because both sides are functorial in B through the B ⊗ – factor.
2. *Entrywise.* Whiskering by an X-free map u : B_i → B_j is precomposition, a strict functor 𝒦(B_j, –) → 𝒦(B_i, –), and Hom_oplax(Dⁿ, –) is a functor. So a Δ-model in [⟦Dⁿ⟧, A] is a Δ-shaped family in the ω-categories Hom_oplax(Dⁿ, 𝒦(B_i, A)), compatible with whiskering. An m-dimensional entry (an m-cell of its hom) becomes a map Dᵐ ⊗ Dⁿ → 𝒦(B_i, A). Its objects-level content (j = 0) is an n-cell of the hom with its boundary, which is what INIT's derived level uses.
3. *Comparison with chapter 5.* coTr_n(Γ; c) := O(Tr_n(OΓ; c)) (spec §5.4.3). Tr_n is the iterated relative cylinder, which is Dⁿ ⊗ (cone part) relative to the boundary, transfor index first (`limits-metatheory.md` Theorem A, strict model, every finite computad; `specified-cones.md` §4.1–4.2). O is the odd dual, and (X ⊗ Y)^op ≅ Y^op ⊗ X^op (AM Prop. A.20–A.22). Since (Dⁿ)^op ≅ Dⁿ, coTr_n is (cocone part) ⊗ Dⁿ, entry index first, which is step 2's shape.
4. *The arrow, checked by hand.* For q_f : q_x ⇒ γf ∗₀ q_y (a 1-cell of H = 𝒦(γx, A)) and the transfor index i : 0 → 1, the Leibniz formula (`conventions.md` §2, ∂^α(x ⊗ y) = ∂^α x ⊗ y ∪ x ⊗ ∂^{(−1)^{dim x}α} y) gives, for q_f ⊗ i,
   ∂⁻ = (q_x ⊗ i) then (q_f ⊗ 1) = m_x ∗₁ q⁺_f,   ∂⁺ = (q_f ⊗ 0) then (γf ∗₀ q_y) ⊗ i = q⁻_f ∗₁ (γf ∗₀ m_y),
   so m_f : m_x ∗₁ q⁺_f ⇛ q⁻_f ∗₁ (f ∗₀ m_y). This is coTr₁'s cell over an arrow (`specified-cones.md` §4.2) exactly, with q⁻ the source end. So the orientation conventions agree, which was the check §5.3 asked for.
5. *Marks.* A marked diagram variable t gives `q_t inv` in Δ, so a model in [⟦Dⁿ⟧, A] must certify invertibility of its q_t, i.e. of the transposed comparison m_t. That is coTr_n's certified comparison over marked generators (spec §6.2's side condition). Unmarked comparisons are unrestricted on both sides. ∎

**Proposition U4.1 at level n [argument level].** By Lemma U4.5 with Δ = Cocone(Γ; X)[γ], INIT's derived level n for μ(Cocone(Γ; X)[γ]) is couni at level n: a model morphism μ → [⟦Dⁿ⟧, c] with its strong (invertible) comparisons is a filler over a coTr_n datum with invertible comparison transfor (couni's J2). Level 0 and 1 are as above. In the strict model this is proved relative to Theorem A and AM's tensor dualities. In the kernel, deriving couni's *syntax* (a coTr_n substitution as premise) from INIT's needs a context equivalence between coTr_n(Γ; c)[γ] and the transposed cocone context. Both have the same strict image, so in plain CaTT RC (spec §5.1) supplies the comparison cells, and Lemma U4.3 transports the universal property. In L the cocone context spans several objects, the strict image is the wrong invariant, and the step is open (independent check below). Writing that equivalence out for every Γ is of the same kind as B23 ("horns are cones") and is recorded as S37(e′). It is Lemma U4.6 below, for every Γ whose contexts present strong Steiner complexes.

**Lemma U4.6 (equivalence from a strict-image isomorphism) [argument level in plain CaTT (P) only; independent check 2026-12-14: the proof does not apply to INIT's contexts in L, see "Independent check of Lemma U4.6" below].** Let Δ, Δ′ be finite contexts, positive in X, each presenting a strong Steiner complex, and let θ : F(Δ) ≅ F(Δ′) be an isomorphism of their free strict ω-categories that sends generators to cells and fixes the carrier X. Then there are context morphisms σ (Δ-terms for the variables of Δ′) and τ (Δ′-terms for the variables of Δ), both fixing X, with π∘σ = θ⁻¹ and π∘τ = θ on generators, and invertible comparison cells τ[σ] ⇒ id_Δ and σ[τ] ⇒ id_Δ′, given as substitutions from the invertible cylinder, with identity component at X. So Lemma U4.3 applies: μΔ ≃ μΔ′.

*Proof.*
1. *The morphisms.* Define σ by recursion on the variables y : A of Δ′ in context order, with σ(X) := X. By induction σ is defined on the variables of A, and π(σ(∂y)) = θ⁻¹(∂y), since π commutes with substitution. So θ⁻¹(y) is a strict cell of F(Δ) whose faces are the strict images of the already-built terms σ(∂y). The relative lifting lemma (`conjectures/answered/gray-tensor-of-contexts-rule-2026-11-18.md`, Lemma 2, which uses RC on the strong Steiner Δ) gives a term u : σ(A) with π(u) = θ⁻¹(y). Set σ(y) := u. Define τ symmetrically. Then x̂ := τ(x)[σ] has π(x̂) = x for every variable x of Δ, and X̂ = X.
2. *The comparison.* Build κ_x : x̂ ⇒ x by recursion on the variables of Δ, with κ_X := 1_X.
   - Let x have dimension d, and suppose κ is built on the variables of ∂x.
   - The boundary of κ_x is the image, under (x̂, x, κ|∂x), of the boundary of the top cell of the cylinder template D¹ ⊗ Dᵈ (spec §5.3; templates exist in every dimension).
   - Its two halves are parallel d-terms over Δ.
   - Every κ built so far has identity strict image, so both halves have strict image x.
   - RC on Δ (spec §5.1, proved for finite strong Steiner contexts) connects them by a term κ_x. κ_x is built from substituted coherences, so it is invertible: Benjamin–Markakis–Sarti for the pseudo reading; in the uniform core, its top row is empty, so the letterwise criterion of `design-decisions.md` §6 (F1) holds vacuously *[to check]*.
   - The family κ is a substitution from the invertible cylinder on Δ into Δ, with ends τ[σ] and id. The other composite is built the same way.
3. *Naturality in the carrier.* σ, τ and κ are substitutions that fix X, and κ_X = 1_X. So precomposition with them acts on models in every A, naturally in A. That is the hypothesis of Lemma U4.3. ∎

This is N ⇐ RC (spec §5.2) with RC applied in Δ itself rather than on a generic cylinder context. Every component has concrete terms on both sides, so no strong-Steiner condition on the cylinder is needed.

**Corollary (S37(e′)).** Let Γ be a context whose cocone context Cocone(Γ; X)[γ] presents a strong Steiner complex. This holds for every pasting Γ, and for every Γ with a strongly loop-free basis: the cocone presents the Ara–Maltsiniotis join (`specified-cones.md` Prop. 2.5), and joins and Gray tensors of strong Steiner complexes are strong Steiner (Steiner 2004; Ara–Maltsiniotis 1607.00668 App. A) *[recall]*. For such Γ, coTr_n(Γ; c)[γ] and the transposed cocone context of Lemma U4.5 are equivalent by Lemma U4.6, with θ the transposition isomorphism of Lemma U4.5. So couni's coTr_n premise is derived syntax over INIT's level n.

What remains for other Γ: Under decision C2 (`design-decisions.md` §7), colim is *defined* as μ(Cocone), so INIT's derived levels are the universal property for every Γ, and nothing is missing semantically. What remains open is only the derived surface form couni with a coTr_n premise, for Γ whose cocone context is not homotopical. There RC itself fails (spec §5.1, loops in dimension 3), so this route cannot apply, and the surface rule would be stated through INIT's levels directly.

**Independent check of Lemma U4.6 and its Corollary (2026-12-14, thread "Review Lemma U4.6 context equivalence").** Verdict: **the lemma is correct in plain CaTT (P), and its proof does not apply to INIT's contexts in L.** So S37(e′) is not closed. It is reduced to Conjecture U4.6-L below, which is in the outbox.

1. *Plain CaTT: correct, with three wording fixes.*
   - (a) **RC in Δ instead of on a cylinder context is legitimate.** Every component of κ (x̂, x and the κ_y already built) is a concrete term over Δ. So the boundary of κ_x is a pair of parallel d-terms over Δ. Their strict images agree because they are the images, under the projection F(Δ) ⊗ D¹ → F(Δ) (x ⊗ 0, x ⊗ 1 ↦ x and y ⊗ i ↦ 1_y), of the two faces of one generator. Both halves live in Δ_{≤d}, which is strong Steiner because truncation keeps a strongly loop-free basis. So RC there gives κ_x, and κ_x has identity strict image because F(Δ_{≤d}) has no non-identity (d+1)-cells (Lemma 2's own argument). N needs RC on the cylinder only because its components there are fresh variables.
   - *Fix 1.* For non-globular x the boundary of κ_x is not "the boundary of the top cell of D¹ ⊗ Dᵈ under (x̂, x, κ|∂x)", since ∂x consists of terms, not variables. It is the boundary template of x ⊗ i in the cylinder context T₁Δ of spec §5.3.2: the C-template translation of the terms ∂x, substituted by (x̂, x, κ). T₁Δ exists for strong Steiner Δ, with its templates built in universal contexts.
   - *Fix 2.* The lemma is used on the generic context (the Γ-variables, X and the legs), followed by [γ]. So σ, τ and κ must fix the whole parameter part, not only X. Lifts of fixed variables must be the variables themselves, and κ must be a literal identity there, or [γ] does not commute with the construction. The transposition θ of Lemma U4.5 fixes the Γ-part, so this is a matter of choosing, not a gap.
   - *Fix 3.* Invertibility of κ_x in P is Benjamin–Markakis–Sarti, or directly: a term with empty top-dimensional support is invertible (Benjamin–Markakis, arXiv 2406.12127, Prop. 35), which is how Lemma 2 orients its connections.
2. *L (two-tier and uniform): the proof fails, at the RC step and at the lifting step.* INIT's contexts live in L, and the cocone context spans several objects: legs γ(x) → X with different sources, whiskered by X-free cells. Across objects L's side condition reads images in 𝔉, the free strict Gray-enriched model, where the interchange of cells in different homs is a directed cell. The strict image F(Δ) forgets that direction.
   - **Counterexample to RC in Δ.** Take Γ₀ = (w, x, y; g, g′ : w → x; α : g ⇒ g′; f : x → y) and Δ = Cocone(Γ₀; X). In 𝒦(γw, X) the two 2-terms u = (γα ▹ q_x) ∗₁ (γg′ ◃ q_f) and v = (γg ◃ q_f) ∗₁ (γα ▹ γf q_y) are parallel, with the same image in F(Δ). In 𝔉(Δ) they differ by one mixed Gray cell, which L has in one direction only (spec §5.0 (H3); no admissible theory has the reverse). So no invertible L-term joins them, although Δ is a strong Steiner context (Γ₀ is a pasting context, and Prop. 2.5 with AM Cor. 6.21 below apply). RC "on Δ, spec §5.1" is a theorem about CaTT terms, and spec §5.0 already restricts it across objects to `ps*`/`inv`-marked mixed cells plus E5.
   - **The lemma's own statement fails in L** [argument level]. Let s ⇛ t be the direction of that interchanger, add a 2-cell variable p parallel to u, and compare Δ₁ = Δ + (z : s ⇛ p) with Δ₂ = Δ + (z′ : t ⇛ p). z ↦ z′ is an isomorphism F(Δ₁) ≅ F(Δ₂) fixing X. But σ(z′) would be an L-term t ⇛ p over Δ₁, and 𝔉(Δ₁) has none: the only generator into p starts at s, and nothing goes t ⇛ s. (The strong-Steiner hypothesis on Δ₁, Δ₂ is not checked here; the RC counterexample above does not need it.)
   - (b) **The uniform-core step is misapplied.** (F1) of `design-decisions.md` §6 is a statement about 𝔉. In V + S invertibility is not letterwise ((F2)), and more basically the cell κ_x need not exist: relative coherence fails for V + S over 𝔉 even on pasting contexts (E13: the loop H against 1_w). Cocone heads do reach inner interchange inside one hom, for example two horizontally composable 2-cells of Γ give q_α and γg ◃ q_β side by side in 𝒦(γw, X). So in V + S the argument needs `ord` on X, which reduces it to two-tier L by (COH-ord). Where κ exists in two-tier L with identity 𝔉-image, (F1) does make it `inv` (empty top row). That part of the bracketed claim is right, but only after existence, which is the open part.
3. (c) **Joins and Gray tensors preserve strong Steiner: confirmed, with citations.** Ara–Maltsiniotis, *Joint et tranches pour les ∞-catégories strictes* (arXiv 1607.00668v4, Mém. SMF 165): Corollaire 6.21 (if K and L are strong Steiner, so is K ⋆ L) and Proposition A.3 (Steiner: unital and strongly loop-free bases are preserved by ⊗; so strong Steiner complexes are closed under ⊗), citing Steiner 2004, Example 3.10. Two gaps remain in how the Corollary uses them:
   - `specified-cones.md` Prop. 2.5 identifies the cone context with the join only for **globular** Γ. So "every Γ with a strongly loop-free basis" holds for globular Γ (every pasting Γ) and needs Prop. 2.5 extended for the rest.
   - The **transposed cocone context** (Lemma U4.5: legs tensored with Dⁿ, relative to ∂Dⁿ, the Γ-part and X untensored) is neither a join nor a tensor. It is a quotient of (Γ ⋆ X) ⊗ Dⁿ that collapses Γ ⊗ Dⁿ and X ⊗ Dⁿ, and strong Steinerness is not stable under quotients in general. The same applies to coTr_n. Lemma U4.6 needs both sides strong Steiner. In P this is a combinatorial statement, and the lemma itself needs no change. **Computed:** the quotient complex (basis: Γ's basis, X, and q_t ⊗ c for t in Γ and c in Dⁿ, with the join differential ∂(t ⋆ X) = ∂t ⋆ X + (−1)^{|t|+1} t and the Leibniz rule, Γ ⊗ Dⁿ and X ⊗ Dⁿ collapsed) is unital and strongly loop-free for all 197 pasting diagrams with at most six tree nodes and n ≤ 2, and for D³, Γ₀, the triangle and two horizontally composable 2-cells with n ≤ 3 (`tools/transposed_cocone_steiner.py`, `tools/transposed_cocone_steiner_trees.py`). **Strong loop-freeness proved for every Γ with Γ ⋆ D⁰ strong Steiner and every n ≥ 1** (argument level): the q-part of the boundaries is untouched by the collapse, so a loop that stays among the q ⊗ c is a loop of (Γ ⋆ D⁰) ⊗ Dⁿ, which is strongly loop-free (AM Cor. 6.21, Prop. A.3). X occurs only in ∂⁺, so it is a sink. The only Γ-term of ∂(q_t ⊗ c) is ±t for a vertex c, in ∂⁻ when |t| is even and in ∂⁺ when |t| is odd, so a loop through Γ is a chain of segments q_t ⊗ c → t → (path in Γ) → s → q_s ⊗ c′ with |t| odd and |s| even. Each segment lifts to (Γ ⋆ D⁰) ⊗ Dⁿ for any c, c′: the Γ-path lifts at a fixed vertex (∂(u ⊗ c) = ∂u ⊗ c), t ⊗ c⁺ < t ⊗ e < t ⊗ c⁻ for odd t, and s ⊗ c⁻ < s ⊗ e < s ⊗ c⁺ for even s, with e the 1-cell of Dⁿ. So every loop lifts to a loop of the tensor, a contradiction. Unitality was first only computed; it is now proved, see "Unitality of the transposed cocone complex" below. coTr_n needs no separate check: θ is an isomorphism of free strict ω-categories, and the generators of a free one are determined (its indecomposable cells), so coTr_n's variables match the same basis. In P the hypotheses of Lemma U4.6 are therefore met for every globular Γ, up to unitality.

**Unitality of the transposed cocone complex (2026-12-14, thread "Take over orphaned invertibility and colimit items") [proved, argument level].** *Claim.* For every Γ such that Γ ⋆ D⁰ is strong Steiner and every n ≥ 0, the quotient complex K above is unital. With the strong loop-freeness proved above, K is strong Steiner.

*Proof.* Write T = (Γ ⋆ D⁰) ⊗ Dⁿ, which is strong Steiner (AM Cor. 6.21, Prop. A.3), and p : T → K for the quotient map. p is the pushout of T ← (Γ ⊔ D⁰) ⊗ Dⁿ → Γ ⊔ D⁰ (the second map is id ⊗ (Dⁿ → D⁰)), so it is a chain map. It sends basis elements to basis elements or 0: q_t ⊗ c ↦ q_t ⊗ c, s ⊗ e₀^± ↦ s, X ⊗ e₀^± ↦ X, and every s ⊗ c or X ⊗ c with |c| > 0 ↦ 0. So p preserves positivity and augmentation. The only identifications of nonzero images are s ⊗ e₀⁻ ~ s ⊗ e₀⁺ and X ⊗ e₀⁻ ~ X ⊗ e₀⁺.
1. *Reduction.* Fix a = q_t ⊗ c and α, and put y_j := p(⟨a⟩^α_j), where ⟨a⟩ is the atom in T. Then y_{|a|} = a. Atoms of a loop-free complex are cells (Steiner 2004), so ∂⟨a⟩^α_j = ⟨a⟩⁺_{j−1} − ⟨a⟩⁻_{j−1}, and hence ∂y_j = p(⟨a⟩⁺_{j−1}) − p(⟨a⟩⁻_{j−1}). Both terms are ≥ 0. If their supports are disjoint, they are the positive and negative parts of ∂y_j, so y_{j−1} = ∂^α y_j. By downward induction y_j is then the K-atom ⟨a⟩^α_j, and ε(⟨a⟩^α_0) = ε(p(⟨a⟩^α_0)) = ε(⟨a⟩^α_0) = 1, since p preserves ε and T is unital. Atoms of the basis elements s of Γ and of X are their atoms in Γ, which is unital (a subcomplex of Γ ⋆ D⁰, with the same differential). So it suffices to show that p(⟨a⟩⁺_j) and p(⟨a⟩⁻_j) have disjoint supports for every j < |a|.
2. *Disjointness.* In T, ⟨a⟩⁺_j and ⟨a⟩⁻_j are the positive and negative parts of ∂⟨a⟩⁻_{j+1}, so they are disjoint. A collision after p therefore needs s ⊗ e₀^β ∈ ⟨a⟩^α_j and s ⊗ e₀^{β′} ∈ ⟨a⟩^{−α}_j with β ≠ β′, for some s in Γ or s = X. By Steiner's tensor formula ⟨x ⊗ y⟩^α_j = Σ_{i+l=j} ⟨x⟩^α_i ⊗ ⟨y⟩^{(−)^i α}_l, an element s ⊗ e₀^β (with |s| = j) occurs in ⟨q_t ⊗ c⟩^α_j only through the term i = j, l = 0, and then s ∈ ⟨q_t⟩^α_j. So a collision needs s ∈ ⟨q_t⟩⁺_j ∩ ⟨q_t⟩⁻_j in the join Γ ⋆ D⁰. That intersection is empty, for the same reason as in T (Γ ⋆ D⁰ is loop-free; for j = |q_t| there is nothing to check). ∎

The proof never uses globularity of Γ, only that Γ ⋆ D⁰ is strong Steiner, so it covers the same Γ as the loop-freeness argument above. **Check:** `tools/transposed_cocone_unital_lift.py` builds Γ ⋆ D⁰, T and K and confirms, on the same 20 + 197 × 3 = 611 cases as before, that p sends every tensor atom ⟨q_t ⊗ c⟩^α_j to the K-atom and that ⟨q_t⟩⁺_j, ⟨q_t⟩⁻_j are disjoint in the join. So in P, Lemma U4.6's hypotheses hold for the transposed cocone context of every Γ with Γ ⋆ D⁰ strong Steiner (for globular Γ, every strong Steiner Γ, by Prop. 2.5 and AM Cor. 6.21; strong loop-freeness alone is not enough, since Cor. 6.21 needs Γ unital). The remaining gap for non-globular Γ is only Prop. 2.5 itself (identifying the cocone context with the join), not unitality.

**Independent check of the unitality proof (2026-12-14, thread "Review cocone unitality and S40(c) results") [passes].** This reviewer did not write the proof.
- *Pushout and p.* K is T/((Γ ⊔ D⁰) ⊗ Dⁿ) ⊕ (Γ ⊔ D⁰) with the induced differential, and p is id ⊗ (Dⁿ → D⁰) on the collapsed part. It is a chain map (e.g. p∂(s ⊗ e) = ±(s − s) = 0) and preserves ε.
- *Step 1.* Correct. The only facts about T used are ∂⟨a⟩^α_j = ⟨a⟩⁺_{j−1} − ⟨a⟩⁻_{j−1}, which holds because T is strong Steiner, and that p sends ≥ 0 chains to ≥ 0 chains. Given disjointness, the positive and negative parts of ∂y_j are p(⟨a⟩^±_{j−1}), so y_{j−1} = ∂^α y_j, and unitality follows from ε ∘ p = ε. No same-side doubling occurs: in ⟨q_t ⊗ c⟩^α_j an element s ⊗ e₀^β has β fixed by the factor ⟨c⟩^{(−)^j α}_0, so p does not merge two terms of one side.
- *Step 2.* Correct. Steiner's atom formula (components of degree i vanish above dim x) forces i = j, l = 0 for s ⊗ e₀^β. ⟨q_t⟩⁺_j and ⟨q_t⟩⁻_j are disjoint for j < |q_t|: if they shared an element, the negative part of ⟨q_t⟩⁺_j − ⟨q_t⟩⁻_j = ∂⟨q_t⟩⁻_{j+1} would be strictly smaller than ⟨q_t⟩⁻_j there, contradicting ⟨q_t⟩⁻_j = ∂⁻⟨q_t⟩⁻_{j+1}. The X-collision is the case j = 0.
- *Script.* `tools/transposed_cocone_unital_lift.py` re-run: `ok 611`, in about a second. It builds K with the independent code of `tools/transposed_cocone_steiner.py` and T from the join and tensor, so the comparison p(T-atom) = K-atom is not circular. Mutation test: flipping the sign of the t-term in the join differential makes it fail at once.
- *Wording fixed.* The closing sentence said "every strongly loop-free Γ"; AM Cor. 6.21 needs Γ strong Steiner (unital too). Changed above.

**What S37(e′) needs in L (Conjecture U4.6-L).** Replace F by 𝔉 throughout Lemma U4.6. Then the proof goes through verbatim given two properties of two-tier L in each context Δ used:
- FULL(Δ): every cell of 𝔉(Δ) between images of terms is the image of a term of exactly that type (this replaces Lemma 2);
- EL(Δ): parallel terms with equal 𝔉-images are joined by a term (this replaces RC). The joining term is then `inv` by (F1), since its 𝔉-image is an identity.

It also needs θ to be an isomorphism of 𝔉-images. Lemma U4.5 is stated in the strict Gray model, so this is the orientation check of step 4 carried to every dimension, where the Leibniz signs fix the direction of each mixed cell. Both properties are proved only on **pasting** contexts (`lax-sc-completeness.md` Theorem 1; relative-coherence r9 Response 1). Cocone contexts and their cylinders are not pasting contexts. The general question, FULL and EL for two-tier L in every finite context with a loop-free presentation (with the cocone family only as fallback), was posed in `conjectures/outbox/gray-catt-relative-coherence-steiner.md`, answered 2026-12-14, partial (`conjectures/answered/gray-catt-relative-coherence-steiner-2026-12-14.md`: EL and FULL in every dimension on all finite globular contexts and one-cut strong-Steiner computads, Q3 for some cocone families; mixed contexts such as ΣD¹ ∨ ΣD⁰ open). Round 2 answered 2026-12-14, partial (`conjectures/answered/gray-catt-relative-coherence-steiner-r2-2026-12-14.md`): ELid ⟺ FULL ⟺ the strictification unit is a homwise weak equivalence, in every finite context; the cocone and all relative cylinders over every single-suspension base ΣΘ have FULL and ELid; ΣD¹ ∨ ΣD⁰ reduces to one lifted-multitensor pushout comparison. The in-house attempt continues in this thread. Until then, couni's coTr_n premise is derived syntax over INIT only in P, and in L a level-n cocone transfor is given to the kernel as a model in [⟦Dⁿ⟧, c], as decision C2 already allows. The decision C2 itself is unaffected: it rests on Lemma U4.5 and INIT's soundness, not on U4.6.

**Consequence of the answer for couni's coTr_n in L (2026-12-14, thread "Review Lemma U4.6 context equivalence") [argument level, resting on Response 1 Part VII as verified].** For every **one-dimensional** Γ (a finite graph, loops and parallel edges allowed) and every n, couni's coTr_n premise is derived syntax over INIT's level n in **two-tier L**. The argument:
- *Both contexts are in Part VII's class.* The transposed cocone context and coTr_n(Γ; c)[γ] (taken generic in Γ) are sink extensions of the graph Γ at the apex: their only zero-variables are Γ's objects and the apex, Γ's arrows keep their types, and every other entry is a cell of some 𝒦(γx, c), so its zero-target is the apex.
- *The images agree.* Part VII Lemma 2.1: 𝔉(Δ) → F(Δ) is an isomorphism for every sink extension of a graph. So the strict isomorphism θ of Lemma U4.5 is an isomorphism of 𝔉-images, and the orientation check of the previous paragraph is automatic here.
- *Strong Steiner.* The transposed context's strict quotient is strong Steiner (loop-freeness above, unitality by ORPH's proof). coTr_n's is the same complex, because θ identifies the generators of the two free strict ω-categories.
- *EL and FULL.* Part VII §6 gives FULL and identity-image EL in every dimension on these contexts, with base-preserving substitutions (fixing Γ and the apex, which is Fix 2 above). The connecting terms have identity 𝔉-image, so they are `inv` by (F1).
- So Lemma U4.6 with 𝔉 in place of F applies, and Lemma U4.3 transports the universal property.

Limits:
- **Uniform V + S:** this needs `ord` on c, reducing to two-tier L by (COH-ord). Mixed atoms do not occur, since every composition domain has at most one non-discrete factor. Inner letters inside one hom 𝒦(γx, c) are not excluded.
- **Γ with 2-cells:** Γ = ΣD¹ ∨ ΣD⁰ at n = 0 and Γ = ΣD¹ at n = 1 are the smallest open cases. There, mixed atoms between a hom cell of Γ and a sink cell appear (Part VII §7). This is Part XII item 2, and the general form is item 1. A retract onto the globular theorem is impossible (Part VIII).

**Update after the r2 answer (2026-12-14, thread "Take over orphaned invertibility and colimit items") [sketch; independent check below passes at argument level].** `conjectures/answered/gray-catt-relative-coherence-steiner-r2-2026-12-14.md` Part XV proves ELid and FULL in every dimension for the cocone context and every relative n-cylinder over every **single-suspension** base Γ = ΣΘ (this settles ΣD¹ at n = 1). It also gives actual weak attaching terms compatible with the globe face inclusions. Then coTr_n would be derived syntax over INIT in two-tier L for every ΣΘ and every n, by the route above, provided both contexts have ELid and FULL, the substitutions are base-preserving, and θ is an isomorphism of 𝔉-images.
- The first two conditions come from Part XV for the transposed context. For coTr_n they need the same for chapter 5's Tr_n-built context, which Part XV covers only if its cylinders are identified with coTr_n's.
- The third is no longer automatic, since 𝔉 ≠ F once Θ has positive-dimensional cells. *Sketch:* Lemma U4.5's transposition 𝒦(B, [Dⁿ, A]) ≅ Hom_oplax(Dⁿ, 𝒦(B, A)) is a statement about Gray-enriched cotensors. If it holds naturally in every strict Gray-enriched A, and coTr_n corepresents the same Gray-enriched functor (Theorem A of `limits-metatheory.md`, stated only for strict ω-Cat, would need to hold in every Gray-enriched A), then both contexts corepresent one functor on Gray-enriched categories. Their free Gray-enriched categories are then isomorphic by Yoneda, and θ is an isomorphism of 𝔉-images. The step to check is that extension of Theorem A, equivalently the Leibniz orientation of every mixed cell in every dimension.
- Status: open, owner ORPH. Γ with two or more suspensions and a positive-dimensional cell (ΣD¹ ∨ ΣD⁰ at n = 0) reduces, by r2 Part XVI, to one E′ pushout comparison: the same derived multitensor step as Q1 (Part XIV).

**Independent check of the θ step and of the coTr_n coverage (2026-12-14, thread "Review Lemma U4.6 context equivalence") [passes at argument level, with a weaker requirement than stated].** This reviewer did not write the sketch above.
- *Theorem A in every Gray-enriched A is more than is needed, and false as worded.* A general strict Gray-enriched category has no lax limits or cotensors, so 𝒦(c, L_Γ) ≅ Cone_Γ(c, D) cannot even be stated there. What the Yoneda argument uses is only the cone side of Theorem A, the iterated pullback Cone_Γ(c, D) = Cone_{Γ_{j−1}} ×_{⟦∂Dᵏ, H⟧} ⟦Dᵏ, H⟧ with H = A(c, D b) and boundary maps S_j made from earlier data by A's Gray composition. That formula lives in ωCat and uses A only through its hom ω-categories and composition Gray-functors.
- *Both model functors are hom-local.* In any strict Gray-enriched A, a model of Tr_n(Γ; c) is an n-cell of that pullback, transfor index first. This is how Tr_n is built, as the iterated relative cylinder, with no limit in A. A model of the transposed cocone context is the same kind of pullback of ⟦Dᵏ ⊗ Dⁿ, A(γx, c)⟧, entry index first, with Leibniz boundaries whiskered through A's composition. coTr_n = O(Tr_n(O–)), and the odd dual O is a functor on strict Gray-enriched categories reversing ⊗ (AM Prop. A.20–A.22). So the generator-wise swap ⟦Dⁿ ⊗ Dᵏ, H⟧ ≅ ⟦Dᵏ ⊗ Dⁿ, H^co [corrected 2026-12-22, see the odd-dual check below; was H^O]⟧ is a candidate natural bijection Mod_{coTr_n}(A) ≅ Mod_{transposed}(A). It is one formula in every A. What must be checked is that it commutes with the boundary maps S_j.
- *That compatibility transfers from ωCat.* Each compatibility is an equality of two composites built from A's Gray composition. Let Y : A → ωCat be the Gray-functor a ↦ ∏_{a₀} A(a₀, a), acting by composition. It is strict and injective on cells of every hom, since f ↦ (1_a ∗ f) at a₀ = a. So an equality of composites holds in A if it holds after Y, that is, in ωCat for the diagram Y ∘ D. In ωCat it is Theorem A together with Lemma U4.5 for every diagram over a finite computad. The orientation side is AM's tensor dualities, which are proved. The arrow-level check of U4.5 step 4 is the case k = 1. The ω-Cat self-enrichment has to be taken on the side matching A's composition order (⟦–,–⟧ʳ or ˡ). That is a convention to fix, not a gap.
- *Yoneda.* Natural bijections of model sets in every strict Gray-enriched A, with strict Gray-functors, give inverse strict Gray-functors 𝔉(coTr_n) ⇄ 𝔉(transposed) by evaluating at A = 𝔉(–). So θ is an isomorphism of 𝔉-images. The argument uses U4.5 only in ωCat, where it is already argued, so it adds no new dependency.
- *coTr_n is covered by Part XV.* The sketch's first bullet worried that Part XV covers coTr_n only if its cylinders are identified with coTr_n's. Part XV's own mechanism (r2 §3.11) handles arbitrary *actual* attaching terms. It pushes them through a weak map r : U → A₀ and needs only that the resulting computad has the canonical strong Steiner basis and atomic boundaries in the Gray image. Given θ as above, coTr_n's attaching terms have exactly those Gray images. Independently, r2 proves ELid ⟺ FULL ⟺ the strictification unit is a homwise weak equivalence, and that condition is invariant when an attaching term is replaced by one joined to it by an invertible cell. By induction over the declarations, ELid on the lower part supplies such cells. So ELid and FULL pass from the canonical cylinder to coTr_n either way.
- *Verdict.* For every single-suspension Γ = ΣΘ and every n, couni's coTr_n premise is derived syntax over INIT in two-tier L [argument level]. It rests on r2 Part XV (verified as filed) and on Lemma U4.5 in ωCat. In V + S, `ord` on c is still needed, as for graphs. Γ with two or more suspensions and a positive-dimensional cell stays open (r2 Part XVI's E′ comparison; owner ORPH).

**S37(e′) after the E5 round-5 answer (2026-12-15, thread "Take over orphaned invertibility and colimit items") [sketch; independent check below passes with three amendments].** The relative-coherence r2 answer names one remaining step (Part XIV): the BCW-lifted raw multitensor E′ must send the inverse-package trivial cofibration A → A⁺ of a cofibrant unary input to a weak equivalence, E′₂(A, B) → E′₂(A⁺, B), with boundaries respected. Its verification says this "gives Q1 for homwise strong-Steiner contexts and Q3 for all bases". The E5 r5 answer (`conjectures/answered/gray-catt-invertible-mixed-cells-r5-2026-12-15.md` §3, eq. (3.1)) proves that E′_r preserves weak equivalences **and homotopy colimits** separately in every input, for every r ≥ 1 and arbitrary Q-algebra inputs. It is the same E′: the BCW lift to algebras of the full unary theory Q of raw L (its Appendix A2 Part A §5; BCW arXiv 1106.1979).
- *Part XIV's step.* A → A⁺ is a weak equivalence between cofibrant Q-algebras (r2 Part XIV §1, §7), so (3.1) gives (2.1) for it, in every arity. FHM weak equivalences are defined by lifting relative to prescribed boundaries, so "boundaries respected" is part of the conclusion.
- *Q1 for homwise strong Steiner Δ.* By the Q2 criterion (r2 Part III), it suffices that the unit η_Δ : A_Δ → R𝔉(Δ) is a homwise weak equivalence. Homwise strong Steiner with a finite presentation forces an acyclic endpoint graph (r2 Part V's cycle rejection). Then each raw hom A_Δ(a, b) is a free full-Q computad (Part XIII): the declared a → b variables, attached along their boundaries, together with E′ of the adjacent raw homs along the intermediate vertices.
  - By induction on the endpoint order, assume every shorter raw hom maps by a weak equivalence to its strict Gray hom.
  - Then (3.1) makes the E′ part weakly equivalent to E′ of the strict homs. The declared attachments are cofibrations along which (3.1)'s homotopy-colimit preservation applies, so no ordinary pushout preservation is needed (Part XII).
  - On strict strong Steiner homs, E′ computes the strict Gray tensor up to weak equivalence (E5 r5 §3, "the strong Steiner tensor comparison").
  - The declared generators then form a single-hom CaTT attachment over a strong Steiner hom, where SSC gives the comparison.
  - So A_Δ(a, b) → 𝔉(Δ)(a, b) is weak.
- *Q3 for every pasting base Γ and every n.* The canonical cocone and relative-cylinder homs are strong Steiner with explicit bases (R1 Parts III, VI), so they are covered by the previous point. In particular r2 Part XVI's E′ pushout comparison for ΣD¹ ∨ ΣD⁰ at n = 0 is (3.1)'s homotopy-pushout preservation.
- *coTr_n.* The θ check above is hom-local and Γ-independent. With Q3 for every Γ, couni's coTr_n premise is derived syntax over INIT in two-tier L **for every pasting Γ and every n**. In V + S it still needs `ord` on c.
- *Conditions.* This rests on E5 r5 §3, whose all-arity step is pending its independent review, and on this sketch's induction, which needs its own independent check. The strict-quotient form of Q1 (F(Δ) strong Steiner, without homwise Steinerness, as in R1 Part II's 17-variable context) is not covered and stays open in house. No merged prompt for S37(e′), S46 and E5 is needed now.

**Independent check of the paragraph above (2026-12-15, thread "Review Lemma U4.6 context equivalence") [passes at argument level with three amendments; conditional on E5 r5 §3].** This reviewer did not write the sketch.
- *Same E′: yes.* Relative-coherence r2 Parts XII–XIV define E′ as the Batanin–Cisinski–Weber lift, to algebras of the full unary monad Q = E₁ of raw L, of the multitensor E_n(X₁, …, X_n) = L(ΣX₁ ∨ … ∨ ΣX_n)(0, n). E5 r5 §1 and Appendix A2 Part A §5 use the same Q (the full unary raw theory, not its suspended-CaTT subtheory) and the same lift. r5 (5.1), the crossing hom of the path computad, is r2 Part XIII's identification. r5 §3 works with raw L, so no L⁺ inverses enter E′.
- *Part XIV's step: yes.* A → A⁺ is a weak equivalence between cofibrant Q-algebras, so (3.1) gives (2.1). FHM weak equivalences are defined by prescribed-boundary lifting, so the relative-boundary form is part of the conclusion, which answers the question left open in r5's verification. r2 Part XVI's open comparison (6.2) is also settled: B₁ = B₀ ⊔_{K₀} K₁ is a pushout along a cofibration between cofibrant objects, hence a homotopy pushout. (3.1) preserves it, and r5 (5.2) makes E′₂(A, K₀) → E′₂(A, K₁) a cofibration, so the ordinary pushout in (6.2) is already the homotopy pushout.
- *Induction for homwise strong Steiner Δ: correct in outline.* Acyclicity follows from r2 Part V §1. The fibration half of the unit is automatic (r2 Part II), so only the weak-equivalence half needs the induction. Three points must be stated for the step to be a proof:
  1. **The crossing part is a colimit, not one E′.** The non-declared generators of A_Δ(a, b) are whole raw roots grouped by the set of intermediate vertices used at the root (r5 §3, third step; r2 Part XVI §§2–4). So the crossing part is a colimit, over the chains a < v₁ < … < v_k < b, of E′_{k+1} applied to the **full** shorter homs (declared generators included), glued by exact computadic pushouts. These are pushouts of cofibrations between cofibrant Q-algebras (r5 (5.2)), so the colimit is a homotopy colimit. (3.1) then compares it, term by term, with the same diagram on any weakly equivalent inputs.
  2. *[Amended 2026-12-22: the strict-side homotopy-pushout step below is replaced by the r5-internal argument in 'Independent check of point 2 (strong Steiner tensor comparison), 2026-12-22' (c), items 1–4; Campion and Chanavat are stated in flagged (∞, ω)-categories, and no comparison of those with Q-algebras is available.]* **The strong Steiner tensor comparison is proved in r5 only for free pasting inputs** (Appendix D4: "only about free pasting inputs"). The induction needs it for inputs that are strict homs ν(K_i) with K_i strong Steiner. The extension: replace each ν(K_i) by the finite Q-computad C_i on its strong Steiner basis, which is weak by Q-SSC. Each C_i is a cell complex of globes, so by (3.1) E′(C₁, …, C_r) is the iterated homotopy colimit of E′ on globes, which is ν(D^{k₁} ⊗ … ⊗ D^{k_r}) by the pasting case. On the strict side, ν(K₁ ⊗ … ⊗ K_r) ≅ ν(K₁) ⊗ … ⊗ ν(K_r) (AM Thm. A.15) is the strict colimit of the same atom attachments. These are homotopy pushouts by Campion's pasting theorem (arXiv 2311.00200) and the strong Steiner Gray tensor comparison (Campion arXiv 2311.00205, Ex. 3.2, Cor. 3.5; Chanavat arXiv 2603.22242, Thm 3.29), carried to Q-algebras by the unary Quillen equivalences (r5 Appendix A2 Part C §6). r2 Part VIII uses the same inputs. This step is not in the sketch and is not trivial, but it uses only cited results.
  3. **Declared a → b generators attach along actual raw terms.** The comparison is r2 Part XV's mechanism. The crossing part is a face-closed based strong Steiner subcomplex of the word basis: a word through an intermediate vertex has only such words in its boundary. Its finite Q-computad A₀ receives a weak map r from the raw crossing part, by cofibrancy and the fibration property. The actual attaching terms are pushed through r, cofibrant gluing keeps the map weak, and Q-SSC applies to the resulting finite Q-computad on the whole word basis. That needs every declared generator's complete actual face table to equal its Steiner atom table, which is exactly what r2 Part V's homwise test certifies. "Single-hom CaTT attachment, where SSC gives the comparison" is this argument compressed.
- *Q3 for every pasting base, and coTr_n.* R1 Part III gives finite strong Steiner presentations of every hom of the canonical cocone and relative-cylinder Gray models, for every Γ = ΣΘ₁ ∨ … ∨ ΣΘ_m and every n. These are the free Gray homs' word bases, so with the previous point Q3 holds for every pasting Γ. R1 Part III §7's caveat applies: an actual L-context is covered when its declared boundary terms evaluate to the canonical faces, mixed corrections included. For the transposed context and coTr_n this is the θ check above, which is hom-local and uses no hypothesis on the number of suspensions. So **couni's coTr_n premise is derived syntax over INIT in two-tier L for every pasting Γ and every n** [argument level], and V + S still needs `ord` on c.
- *What it rests on.* E5 r5 §3, whose all-arity step and sliced statement its verification marks for independent review, and the extension in point 2. *(Update 2026-12-15: that independent review passed with no gap, covering the all-arity step and the sliced statement; see the "Independent review" section of `conjectures/answered/gray-catt-invertible-mixed-cells-r5-2026-12-15.md`. The extension in point 2 is not covered by it. Update 2026-12-22: point 2 checked separately, below; its Campion/Chanavat step (c) does not reach Q-algebras and is replaced by an r5-internal gluing argument.)* The strict-quotient form of Q1, R1 Part II's 17-variable context, stays open, as the sketch says.

**Independent check of the odd-dual argument (2026-12-22)** *[(A) passes, with a proof for all n and all based Γ; (B) passes for the odd dual only; (C) passes with an amended proviso. Overall: pass with amendments]*. This reviewer did not write the claim. It was checked against `tools/cone_cocone_odd_dual.py`, `tools/trn_relative_tensor_slf.py`, `tools/transposed_cocone_steiner.py`, r3 §1, and the two paragraphs above.
- **(A) Conventions.** Both tools use the Ara–Maltsiniotis signs. For the join, ∂(x ⋆ y) = ∂x ⋆ y + (−1)^{|x|+1} x ⋆ ∂y, with ∂ of a vertex read as its augmentation. So ∂(c ⋆ v) = v − c ⋆ ∂v, ∂(c ⋆ x) = x − c, ∂(t ⋆ X) = ∂t ⋆ X + (−1)^{|t|+1} t, and ∂(t ⋆ X) = X − t for a vertex t. For the tensor, ∂(a ⊗ b) = ∂a ⊗ b + (−1)^{|a|} a ⊗ ∂b. Q_n puts Dⁿ on the left and K puts it on the right. Both quotients kill (fixed part) ⊗ (cells of Dⁿ of positive dimension) and identify both vertices of Dⁿ with the fixed generator. This matches the claim.
- **(A) Proof for every n and every based complex Γ.** Write a dual as d^J z = ε(|z|) dz, where ε(m) = −1 exactly for the reversed dimensions m ≥ 1. The augmentation is never changed. The odd dual is ε(m) = (−1)^m.
  - *Tensor.* The unsigned swap a ⊗ b ↦ b ⊗ a is a based isomorphism (A ⊗ B)^op ≅ B^op ⊗ A^op. Both differentials send a ⊗ b to (−1)^{|b|} ∂b ⊗ a + (−1)^{|a|+|b|} b ⊗ ∂a. The same swap works for the even dual. For the total dual, the order-preserving identity works instead: (A ⊗ B)° ≅ A° ⊗ B°.
  - *Join.* The unsigned swap x ⋆ y ↦ y ⋆ x is a based isomorphism (A ⋆ B)^op ≅ B^op ⋆ A^op, by the same two-line computation with |x ⋆ y| = |x| + |y| + 1. The augmentation terms match because the odd dual leaves ε = d₀ unchanged. The even and total duals would have to negate the augmentation, so they do not reverse the join.
  - *Globe.* (Dⁿ)^op ≅ Dⁿ by swapping s_j ↔ t_j for even j < n.
  - *Explicit isomorphism.* Q_n(Γ)^op → K(Γ^op, n) is given by x ↦ x, c ↦ X, and e ⊗ (c ⋆ t) ↦ (t ⋆ X) ⊗ σ(e), with σ the globe swap. It sends the killed generators e ⊗ x (x ∈ {c} ⊔ Γ, dim e > 0) to the killed generators x ⊗ σ(e) of K. The identification s₀ ⊗ x = t₀ ⊗ x = x is symmetric in s₀ and t₀, so σ's swap at level 0 is harmless. Hence the isomorphism descends to the based quotients.
  - So (A) holds for **every** n and every based augmented directed complex Γ. Strong Steinerness is not used. It is only needed afterwards, so that both sides are strong Steiner.
- **(A) Computation, extended.** `tools/cone_cocone_odd_dual.py` reruns as reported: ALL ISO on 6 shapes for n ≤ 3, and 12 non-isomorphisms in the undualized control. An independent script (run from /tmp, not filed) checks the explicit map above coefficient by coefficient. It covers the 6 shapes and the 23 pasting trees with at most 4 nodes from `transposed_cocone_steiner_trees.py`, for n ≤ 5: 174 cases, no failure. Replacing the odd dual by the even dual or by the total dual gives no based isomorphism in any of the 18 cases tried (6 shapes, n ≤ 2), not even at n = 0. So "odd" in the claim is forced.
- **(B) Which dual of a Gray-enriched category.**
  - Reversing the 1-cells of a Gray-enriched G means G′(x, y) = G(y, x)^d. Composition then needs (A ⊗ B)^d ≅ B^d ⊗ A^d, so d must reverse the AM Gray tensor.
  - By the computation in (A), a positive based duality reverses ⊗ exactly when ε(m) = ±(−1)^m (d = op or co). It preserves ⊗ exactly when ε is constant (d = id or total).
  - Measured in G's dimensions (a hom k-cell is a (k+1)-cell of G), the duals that give Gray-enriched categories with the same tensor convention are: the identity, reversing every dimension ≥ 2 (hom total dual), reversing {1, 3, 5, …} (1-cells with hom co), and reversing {1, 2, 4, 6, …} (1-cells with hom op).
  - **So the odd dual of G is the enriched opposite with the even (co) dual on homs, and it works.** The even dual of G (homs op, 1-cells kept) and the total dual (1-cells reversed, homs total) both fail.
  - Amendment to the θ check of 2026-12-14: its "⟦Dᵏ ⊗ Dⁿ, H^O⟧" should read H^co. The hom dual induced by the global odd dual is the even one. Since (Dᵐ)^co ≅ Dᵐ, the argument is unchanged.
- **(B) Interchanger, checked by hand on ΣD¹ ∨ ΣD¹.** The Gray cell α ⊗ β has ∂ = f′⊗β − f⊗β − α⊗g′ + α⊗g. Its source is (f ◁ β) ; (α ▷ g′) and its target is (α ▷ g) ; (f′ ◁ β), which is r3's direction.
  - *Odd dual.* P^op = ΣD¹ ∨ ΣD¹ with vertex order a₂, a₁, a₀ and α, β unchanged. The 3-cell is reversed, so its image runs (g ◁ α) ; (β ▷ f′) → (β ▷ f) ; (g′ ◁ α). That is exactly the directed interchanger of P^op.
  - *Even dual and total dual.* In both, the image is the **reverse** of the interchanger of the dual context. This confirms that those two duals fail.
- **(B) Invariance of L under the odd dual O.**
  - *Pasting contexts.* (ΣΘ₁ ∨ … ∨ ΣΘ_m)^O = ΣΘ_m^co ∨ … ∨ ΣΘ₁^co. A dual sends globes to globes and source/target inclusions to source/target inclusions, possibly swapped. So it sends globular sums to globular sums, and Θ^co is a pasting scheme.
  - *Contexts.* Δ^O keeps the variable order, since reversing types does not change which variables they mention. P^O must, however, be re-sorted into a Finster–Mimram ps-order. The syntactic map t ↦ t^O therefore includes a fixed renaming P^O ≅ P′. This is harmless because both side conditions are invariant under renaming.
  - *Free models.* 𝔉(Δ^O) ≅ 𝔉(Δ)^O, because O is an involutive automorphism of strict Gray-enriched categories over the odd dual of computads, and the free functor commutes with it.
  - *Homs.* 𝔉(P)^O(a_j, a_i) = ν(λΘ_{i+1} ⊗ … ⊗ λΘ_j)^co ≅ ν(λΘ_j^co ⊗ … ⊗ λΘ_{i+1}^co), via a based isomorphism. So the total cell goes to the total cell. If its dimension is odd, source and target swap, and so does the type of the dualized term.
  - *Side conditions.* The operation case goes to the operation case. The coherence case also goes to itself: images stay equal, and variable use is a bijection. By induction, ⟦t^O⟧ = ⟦t⟧^O.
  - *Properties.* ELid(Δ) ⇒ ELid(Δ^O): when the connecting dimension is reversed, apply ELid(Δ) to the pair (u, t). FULL transfers the same way, using cells of both orientations. Both transfers hold dimension by dimension.
- **(C) Γ^op is pasting**, by the above. **The strict isomorphism (A) does not by itself transport the L-context.** It identifies only the strict quotients F. Declared boundary terms with equal strict images can have different 𝔉-images, which differ by mixed corrections; this is R1 Part III §7's caveat. What does the transport is definitional. By spec §5.4.3, coTr_n(Γ; c) := O(Tr_n(OΓ; c)), and O is involutive on syntax up to the ps renaming above. So **Tr_n(Γ; c) = O(coTr_n(Γ^op; c)) as L-contexts**, declared boundary terms included, and (B) carries ELid and FULL across. (A) is then the consistency check that F(Tr_n(Γ)) = ν(Q_n(Γ)) and F(coTr_n(Γ^op)) ≅ ν(K(Γ^op, n)) correspond.
  - *Amended proviso.* No separate proviso on Tr_n is needed, beyond the one already discharged for coTr_n(Γ^op; c) by the θ check: coTr_n's declared boundary terms have the canonical Gray images of the R1 Part III cocone-cylinder model over Γ^op. Equivalently, Tr_n's declared boundaries evaluate in 𝔉 to the **O-image** of those canonical faces, i.e. to the canonical faces of the cone-cylinder Gray model. Faces that are merely canonical in F do not suffice. If Tr_n is ever re-implemented without passing through the definition by O, this 𝔉-level condition has to be rechecked.
  - *Scope.* B23's L reading then holds for every pasting Γ and every n, with exactly the status of the coTr_n result above: argument level, resting on E5 r5 §3 (independently reviewed) and on point 2 of the 2026-12-15 check (the extension of the strong Steiner tensor comparison; *update 2026-12-22: independently checked, pass with amendments, with its strict-side step replaced; see 'Independent check of point 2' below*). For non-pasting strong Steiner Γ, (A) still holds. The [round 3 answer](conjectures/answered/gray-catt-relative-coherence-steiner-r3-2026-12-22.md#6-cylinders-and-the-quantifier-in-q2) gives counterexamples to FULL on these contexts.

**Independent check of point 2 (strong Steiner tensor comparison), 2026-12-22** *[the conclusion holds at argument level, but step (c) as written does not: the Campion/Chanavat route has no bridge to Q-algebras. A replacement argument using only r5-internal results is given below. Overall: pass with amendments; the amendment to (c) is substantive]*. This reviewer did not write point 2. It was checked against r5 §3, (3.1), (5.2), Appendices A2 Part A §5 and Part C §§3, 6, D2–D4 and D6 §0, against r5's two independent reviews, against r2 Parts VIII, X, XIII and XV, and against the arXiv pages of 2311.00200, 2311.00205 and 2603.22242.
- **What is needed.** The sketch's induction (S37(e′), fourth sub-bullet) needs the strict-image map E′_r(νK₁, …, νK_r) → ν(K₁ ⊗ … ⊗ K_r) to be weak, for finite strong Steiner K_i and r ≥ 1. It is used only after (3.1) has replaced the raw shorter homs by their strict homs. The inputs νK_i are not cofibrant Q-algebras.
- **(a) Replacement by C_i: passes.** The form needed is Q-SSC as in r5 Part C §3.1, in its trivial-fibration form (r5 §2, SSC: RC_id(∞) ⇔ Free(Λ) → νK is a globular trivial fibration). It says: a finite Q-computad with one generator per basis element of K, each of whose actual attaching terms has the atom boundary as strict image, maps to νK by a globular trivial fibration. Such a C_i exists. The simplest choice is C_i = α!C_i^W, for a native basis computad C_i^W: it exists by ordinary SSC applied by induction over a face-closed ordering of the basis, and α!C_i^W → νK_i is weak by unary rectification, exactly as in D4 (3). So C_i → νK_i is weak and C_i is cofibrant. (3.1) holds for **arbitrary** inputs (D6 §0, independently reviewed), so E′(C₁, …, C_r) → E′(νK₁, …, νK_r) is weak. Strict images are natural, so by 2-out-of-3 it suffices to prove that E′(C₁, …, C_r) → ν(K₁ ⊗ … ⊗ K_r) is weak. Cofibrancy of νK_i is not needed.
- **(b) Use of (3.1): passes, read as a cellular induction.** C_i is a finite composite of pushouts along α!F_W∂D^k → α!F_WD^k. These are cofibrations between cofibrant objects, so each square is a homotopy pushout in the Q left semimodel structure. (3.1) preserves homotopy colimits separately in each slot, and r5's review (point 6) confirms that the empty diagram and coproducts are included. Varying one slot at a time with the others fixed is enough. However, "E′(C) is the iterated homotopy colimit of E′ on globes" is only true inductively. The attaching maps ∂D^k → C_i^{<} are maps into earlier stages, not maps between globes. So the squares have corners E′(…, C_i^{<}, …) and E′(…, ∂D^k, …), and these must also be compared with their strict models. Knowing the globe corners from the pasting case does not suffice.
- **(c) The strict side: fails as written; repairable.**
  - *Strict colimit: correct.* νK is the polygraph on its atoms (Steiner), and the strict Gray tensor is biclosed on ω-Cat, so it preserves colimits in each variable. Hence ν(K₁ ⊗ … ⊗ K_r) is the strict colimit of the same attachments. This colimit is in ω-Cat, not in Q-Alg.
  - *Homotopy pushout: the cited route does not reach Q-Alg.* Campion's Cor. 5.12 (2311.00200), the monoidal comparison (2311.00205, Ex. 3.2: strongly loop-free complexes form a monoidally suitable site; Cor. 3.5: S → Cat^f_ω is strong monoidal) and Chanavat (2603.22242) are statements in Campion's ∞-category Cat^f_ω of flagged (∞, ω)-categories (presheaves of spaces on Θ localized at spine inclusions), or in its localizations. None of them mentions FHM, CaTT or globular-operad weak ω-categories.
  - The "unary Quillen equivalences (r5 Appendix A2 Part C §6)" are α!/α* and β!/β* between **W-Alg and Q-Alg**. They do not relate either category to Cat^f_ω or to strict ω-categories with the folk structure, so they carry nothing from Campion's setting to Q-algebras.
  - r2 Part VIII says this explicitly: its Theorem 1.1 is a pushout in Cat^f_ω, and "it does not assume a comparison from L-models to that localization". r2 §3.6 adds that "the analogous statement for raw L homs does not follow formally". So "r2 Part VIII uses the same inputs" is true, but r2 did not claim the transfer that point 2 needs.
  - In the repository, no comparison between Q-Alg (FHM coinductive weak equivalences) and Cat^f_ω is proved or cited, and none is known to this reviewer in the literature.
  - *Replacement argument (r5-internal).* This replaces the Campion/Chanavat sentence. It needs only SSC/Q-SSC, D2–D4, D6 and (3.1).
    1. *Reduce to binary.* D6 makes m_r : T_r → E′_r weak on all inputs, where T_r is the left-associated iterated binary E′₂ (reviewed, point 6). Then iterate as in D4. Suppose B_{j−1} → ν(K_{1…j−1}) is a globular trivial fibration with B_{j−1} cofibrant. Lift the basis computad α!C_{1…j−1} → ν(K_{1…j−1}) through it, as in D4 (4), and apply (3.1). This reduces the claim to: **for finite strong Steiner L and M, E′₂(α!C_L, α!C_M) → ν(L ⊗ M) is weak.** Its target is gaunt, so it is then a globular trivial fibration and the iteration continues.
    2. *Second slot a globe.* For M = λD^m this is D4's inductive step verbatim. D4 uses nothing about K_{1…j−1} except that it is finite strong Steiner with a native basis computad, and D3 allows an arbitrary finite strong Steiner L.
    3. *General M: induction on cells in the second slot.* Order M's basis so each declaration uses earlier generators. Write M″ = M′ ∪ {x}, with x of dimension m attached by f : ∂D^m → M′ (the ADC map adjoint to the strict boundary, using λν∂D^m ≅ ∂D^m). Then ν(L ⊗ M″) is the strict pushout of ν(L ⊗ M′) ← ν(L ⊗ ∂D^m) → ν(L ⊗ D^m). By (3.1) the E′₂(α!C_L, −) square is a homotopy pushout. Its corners with ∂D^m and M′ are covered by the induction: for ∂D^m, induct on m; ∅ is trivial; for M′, induct on basis size.
    4. *The strict square is a homotopy pushout in Q-Alg (the crux).* Take a Q-SSC basis computad B′ for L ⊗ M′, B_∂ for L ⊗ ∂D^m, and B_D ⊇ B_∂ for L ⊗ D^m. The last is obtained from B_∂ by adjoining l ⊗ e_m, as in D3 §2. Since B_∂ is cofibrant and B′ → ν(L ⊗ M′) is a trivial fibration, lift ν(L ⊗ f) to g : B_∂ → B′. Set B″ = B′ ⊔_{B_∂} B_D. This is a finite Q-computad with one generator per basis element of L ⊗ M″. The attaching terms of its new generators l ⊗ x are g-images of B_D's attaching terms. Their strict images are the atom boundaries of l ⊗ x, because ν(L ⊗ D^m) → ν(L ⊗ M″) is ν of an ADC map sending l ⊗ e_m to l ⊗ x. So Q-SSC makes B″ → ν(L ⊗ M″) a trivial fibration. The B-square is a pushout along a cofibration between cofibrant objects, hence a homotopy pushout, and it maps by objectwise weak equivalences onto the strict square. So the strict square is a homotopy pushout in Q-Alg, and the cube lemma closes the induction.
  - This mirrors D3 §2, which does the same gluing in the first slot with a pasting parameter. With it, the Campion and Chanavat citations are unnecessary for point 2.
- **(d) Citations.**
  - *Campion 2311.00200 (Cor. 5.12, Rem. 5.13):* the abstract and r2 Part VIII agree. Strict ω-pushouts of torsion-free (in particular loop-free Steiner) complexes along monic folk cofibrations are preserved by the inclusion into flagged (∞, n)-categories. Correctly cited, but for Cat^f_ω only.
  - *Campion 2311.00205, Ex. 3.2 and Cor. 3.5:* as quoted above, and correct for Cat^f_ω.
  - *Chanavat 2603.22242:* Thm 3.29 is the strong monoidality, for the Gray tensor, of ι_s Mol/(−) on directed complexes with acyclic atoms, again in flagged (∞, n)-categories. It is a reasonable citation for the tensor comparison there. r2 Part VIII cites Thms 3.15/3.17 for the pasting part, so point 2's Thm 3.29 is a different and complementary result, not a misnumbering.
  - *AM 1607.00668, Thm A.15:* the appendix text could not be retrieved here, so the number is not verified. The fact used, ν(K ⊗ L) ≅ νK ⊗ νL for strong Steiner K and L, is the standard result of AM's Appendix A, where the Gray tensor is defined (A.16 is the definition cited in AM Rem. 1.10). In the replacement argument it serves only to identify the strict Gray hom with ν(K₁ ⊗ … ⊗ K_r). D3/D4 already use ν(L ⊗ K) as the strict target in this sense.
- **(e) Circularity and hidden hypotheses.**
  - *No circularity.* The replacement uses neither the sketch's Q1 induction, nor r2 Part XV's mechanism (point 3 above, which consumes point 2), nor any L⁺ inverse.
  - *Cofibrancy of νK_i:* not needed, as in (a).
  - *Arities:* r = 1 is Q-SSC itself, since E′₁ = id. r = 0 never occurs: chains a < v₁ < … < b give E′_{k+1} with k ≥ 0. An empty input hom gives ∅ on both sides.
  - *Hidden hypotheses:*
    1. (3.1) for non-cofibrant inputs, used in (a). It is proved and reviewed in D6, so it is available, but it is essential.
    2. Strict-image naturality of E′ in Q-maps of every slot. This is reviewed in r5 point 4.
    3. The use of D6's T_r → E′_r on all inputs, and not only D4's free-pasting statement. Point 2 does not mention it, but it is needed for r > 2.
  - *Scope:* the extension covers finite strong Steiner K_i whose basis computads exist, which is all that the S37(e′) induction and the Q3/coTr_n consequences need.
- **Consequence.** With (c) replaced as above, point 2 holds at argument level, resting only on SSC, Q-SSC and the reviewed r5 §3 appendices. The dependence on Campion and Chanavat, and on any comparison between Q-Alg and Cat^f_ω, should be removed from point 2 and from the "Scope" line of the odd-dual check, which calls point 2 "not independently reviewed". The replacement in (c) should itself be written out once in house before this status is upgraded from argument level. *(Done 2026-12-22: 'Theorem HSS' below, which also corrects (c)3–4 for non-globe atoms.)*

**Theorem HSS (homwise strong Steiner contexts are coherent): consolidated statement and proof (2026-12-22, thread "Take over orphaned invertibility and colimit items") [argument level; written out in house as the point 2 check asked; independent check of this write-up requested].** This section collects the 2026-12-15 sketch, its independent check (amendments 1–3), and the check of point 2 with its replacement step (c). Where these differ, this section supersedes them. It cites no result about flagged (∞, ω)-categories.

*Statement.* Let Δ be a finite two-tier L-context that passes r2 Part V's homwise strong Steiner test. That is, its endpoint graph is acyclic, and every hom 𝔉(Δ)(a, b) has a word basis K(a, b) that is a finite strong Steiner complex, in which every declared generator's actual face table equals its Steiner atom table. Then the unit η_Δ : A_Δ → R𝔉(Δ) is a homwise FHM weak equivalence. Hence, by r2 Parts II–III, **ELid(Δ) and FULL(Δ) hold in every dimension.**

*Inputs.* All are proved or reviewed, and are cited in the form used:
- **(3.1):** E′_r preserves weak equivalences and homotopy colimits separately in each slot, for arbitrary Q-algebra inputs. Source: E5 r5 §3 and App. D6 §0, reviewed, including the empty diagram and coproducts.
- **(5.2):** E′ sends cofibrations between cofibrant objects in one slot to cofibrations.
- **D6:** m_r : T_r → E′_r is weak on all inputs, where T_r is the left-associated iterated E′₂.
- **D3 and D4:** E′₂(α!C_L, α!F_W D^m) → ν(L ⊗ D^m) is weak, for every finite strong Steiner L with a native basis computad C_L.
- **Strict-image naturality** of E′ in every slot (r5, review point 4).
- **Q-SSC** in trivial-fibration form (r5 Part C §3.1). If a finite Q-computad has one generator per basis element of a finite strong Steiner K, in a face-closed order, and each attaching term has the atom boundary as strict image, then it maps to νK by a globular trivial fibration. Such a computad is a *basis computad* for K.
- **Steiner and AM.** νK is the polygraph on the atoms of K. The strict Gray tensor preserves colimits in each variable. ν(K ⊗ M) ≅ νK ⊗ νM. Atoms of K ⊗ M are the tensors ⟨k⟩ ⊗ ⟨m⟩ of atoms. Strong Steiner is closed under ⊗ (AM Prop. A.3).
- **r2 Parts II, III, V, XIII and XV.**

*Lemma B (basis computads restrict).* Every finite strong Steiner K has a basis computad B_K in which the attaching term of each generator y lies in the sub-computad on the basis of ⟨y⟩ − {y}. For such a B_K and any face-closed subcomplex S ⊆ K, the generators in S form a sub-computad B_S, which is a basis computad for S.
- *Proof.* Build B_K along a face-closed order. At y, the generators of ⟨y⟩ − {y} already form a basis computad for that face-closed subcomplex. So by Q-SSC they map to its ν by a trivial fibration. The attaching term of y is a lift of the atom boundary ∂⟨y⟩ through that map, which exists because the source globe boundary is cofibrant. The restriction claim holds because face-closed subcomplexes contain ⟨y⟩ with each y.

*Lemma G (strict covers are homotopy colimits).* Let K be finite strong Steiner, covered by face-closed subcomplexes S_i, and let 𝒮 be the poset, under inclusion, of the nonempty intersections of the S_i. Then the derived colimit in Q-Alg of the diagram S ↦ νS over 𝒮 is νK. That is, for any Reedy-cofibrant diagram X with an objectwise weak map X → ν(−), the induced map colim X → νK is weak.
- *Proof.* Take B_K as in Lemma B. Then S ↦ B_S is Reedy cofibrant: each latching object is the sub-computad on the union of the smaller S, and its inclusion into B_S is a sub-computad inclusion. Its colimit is B_K, because sub-computads of one computad form a distributive lattice, as face-closed subcomplexes do. The map B_S → νS is a trivial fibration for every S (Lemma B), and B_K → νK is one too.
- So colim B is the derived colimit of ν(−), and it maps by a weak map to νK. Homotopy invariance of colimits of Reedy-cofibrant diagrams in the left semimodel structure (Ken Brown) gives the same conclusion for any X.

*Lemma T (strong Steiner tensor comparison).* For finite strong Steiner K₁, …, K_r with r ≥ 1, the map E′_r(νK₁, …, νK_r) → ν(K₁ ⊗ … ⊗ K_r) is weak.
- *Reduction to basis computads.* Choose native basis computads, C_i = α!C_i^W → νK_i, which are weak by unary rectification (D4 (3)). By (3.1) on arbitrary inputs, E′(C) → E′(νK) is weak. By naturality and 2-out-of-3, it suffices to treat E′(C₁, …, C_r).
- *r = 1* is Q-SSC, since E′₁ = id.
- *Reduction to binary.* Suppose T_{r−1}(C₁, …, C_{r−1}) → ν(K_{1…r−1}) is weak. Its source is cofibrant by (5.2), and the basis computad α!C_{1…r−1} → ν(K_{1…r−1}) is a trivial fibration. So the source lifts to a map into α!C_{1…r−1} over ν, and that lift is weak. Apply (3.1) in slot 1, then the binary case. By D6, T_r ≃ E′_r. So it suffices to show:
- *Binary claim.* For finite strong Steiner L and M, E′₂(α!C_L, B_M) → ν(L ⊗ M) is weak, for some basis computad B_M of M. Any two choices are joined over νM by a weak map (cofibrancy and lifting), so by (3.1) the choice does not matter.
- *Proof of the binary claim,* by induction on (dim M, size of the basis of M), lexicographically. If M = ∅, both sides are empty. If M = D^m, this is D4. Otherwise there are two cases.
  - **Case 1: M is an atom, M = ⟨x⟩ with dim x = m.** Here ∂⟨x⟩ := ⟨x⟩ − {x} is face-closed and strictly smaller. νM is ν∂⟨x⟩ with the polygraph generator x attached along its boundary (Steiner), so νM is the strict pushout of ν∂⟨x⟩ ← ν∂D^m → D^m. Since ⊗ preserves colimits, ν(L ⊗ M) is the strict pushout of the span
    𝒫 : ν(L ⊗ ∂⟨x⟩) ← ν(L ⊗ ∂D^m) → ν(L ⊗ D^m).
    - *E′ side.* Take B_M = B_{∂⟨x⟩} ⊔_{α!F_W∂D^m} α!F_W D^m, a pushout along a generating cofibration. By (3.1) in slot 2, E′₂(α!C_L, B_M) is the derived pushout of the E′₂(α!C_L, −) span. That span maps objectwise to 𝒫 by maps that are weak: at ∂⟨x⟩ by induction (smaller size), at ∂D^m by induction (dimension m − 1), and at D^m by D4.
    - *Strict side: 𝒫's derived pushout is ν(L ⊗ M).* Take basis computads B′ for L ⊗ ∂⟨x⟩ and B_∂ for L ⊗ ∂D^m. Form B_D ⊇ B_∂ for L ⊗ D^m by adjoining the generators l ⊗ e_m, as in D3 §2. Lift ν(L ⊗ ∂x) through B′ → ν(L ⊗ ∂⟨x⟩) to g : B_∂ → B′, and set B″ = B′ ⊔_{B_∂} B_D.
    - The span B′ ← B_∂ → B_D is cofibrant and maps objectwise to 𝒫 by trivial fibrations (Q-SSC), so B″ is 𝒫's derived pushout.
    - B″ has one generator per basis element of L ⊗ M. The attaching term of a new generator l ⊗ x has strict image (νL ⊗ ⟨x⟩)(∂(⟨l⟩ ⊗ e_m)) = ∂(⟨l⟩ ⊗ ⟨x⟩) = ∂⟨l ⊗ x⟩. This is AM's description of the atoms of a tensor, and it is computed with ω-functors, so no chains can cancel. So Q-SSC makes B″ → ν(L ⊗ M) a trivial fibration.
    - Hence the map E′₂(α!C_L, B_M) → ν(L ⊗ M) is weak.
  - **Case 2: M is not an atom.** Let x be last in a face-closed order, and M′ = M − {x}. Then M = M′ ∪ ⟨x⟩ with M′ ∩ ⟨x⟩ = ∂⟨x⟩, and all three are face-closed, so L ⊗ M is covered by L ⊗ M′ and L ⊗ ⟨x⟩, which meet in L ⊗ ∂⟨x⟩.
    - By Lemma G, the strict span ν(L ⊗ M′) ← ν(L ⊗ ∂⟨x⟩) → ν(L ⊗ ⟨x⟩) has derived pushout ν(L ⊗ M).
    - With B_M as in Lemma B, B_M = B_{M′} ⊔_{B_{∂⟨x⟩}} B_{⟨x⟩} is a pushout along a sub-computad inclusion. So by (3.1), E′₂(α!C_L, B_M) is the derived pushout of the E′ span.
    - The three corner maps are weak by induction, since M′, ∂⟨x⟩ and ⟨x⟩ ≠ M are all smaller. ∎

*Proof of the theorem.* The fibration half of η is automatic (r2 Part II), and the endpoint graph is acyclic (r2 Part V §1). Induct on the endpoint order. Endohoms are point homs.

Fix a < b, and assume that A_Δ(u, v) → ν K(u, v) is weak for every shorter pair.
1. **Crossing part.** Let 𝒮 be the poset of nonempty chains V = {v₁ < … < v_k} of intermediate vertices, and S_V ⊆ K(a, b) the words through every vertex of V. S_V is the image of K(a, v₁) ⊗ … ⊗ K(v_k, b), and it is face-closed. S_V ∩ S_W is S_{V ∪ W} if V ∪ W is a chain, and empty otherwise. The S_{{v}} cover the crossing part K_×(a, b).
   - The raw crossing part A_×(a, b) is the colimit over 𝒮 of V ↦ E′_{k+1}(A_Δ(a, v₁), …, A_Δ(v_k, b)), glued by exact computadic pushouts. This diagram is Reedy cofibrant (r5 §3 third step, r2 Part XVI §§2–4, (5.2)).
   - Termwise, E′(A_Δ(…)) → E′(νK(…)) is weak, by (3.1) and the induction hypothesis. E′(νK(…)) → νS_V is weak by Lemma T. Both maps are natural in V.
   - By Lemma G, **A_×(a, b) → νK_×(a, b) is weak.**
2. **Declared generators.** By Lemma B, take a basis computad B for K(a, b) that restricts to a basis computad B_× for K_×(a, b). The raw A_×(a, b) is cofibrant and B_× → νK_× is a trivial fibration, so there is a weak map r : A_×(a, b) → B_× over ν.
   - A_Δ(a, b) is A_× with the declared a → b generators attached in context order along their actual attaching terms, which are cofibrant cell attachments (r2 Part XIII). Push these terms along r, and attach the same generators to B_× along the images. This gives a Q-computad B̃ and a weak map A_Δ(a, b) → B̃, by the gluing lemma for pushouts along cofibrations between cofibrant objects.
   - B̃ has one generator per element of the word basis K(a, b). The strict image of each declared generator's attaching term is its actual face table. By the homwise test (r2 Part V), that table is its atom table. So Q-SSC makes B̃ → νK(a, b) = 𝔉(Δ)(a, b) a trivial fibration. This is r2 Part XV's mechanism.
   - Hence **A_Δ(a, b) → 𝔉(Δ)(a, b) is weak**, which closes the induction. ∎

*Consequences, unchanged in content.* Q3 holds for every pasting base and every n (R1 Parts III and VI give homwise strong Steiner presentations; R1 Part III §7's proviso is the θ check). couni's coTr_n is derived in two-tier L for every pasting Γ, and so is B23's L reading via the odd dual. The status of all of these is that of this theorem.

*What changed relative to the earlier text.*
- **(i) The atom step in Lemma T.** The point 2 check's (c)3–4 attached x along ∂D^m → M′ and used ν(L ⊗ D^m) as the new corner. That is correct only when x's atom is a globe, which holds for example in globular and one-cut homs. Case 1 above (attach inside the atom) and Case 2 (glue atoms by Lemma G) replace it. This was found while writing the proof out. It is a gap in the check's replacement argument, not in its conclusion.
- **(ii)** The crossing-part step goes through Lemma G, instead of "compare term by term with the same diagram on weakly equivalent inputs". That form needed the strict chain colimit to be a homotopy colimit in Q-Alg, which is now proved, and not assumed.
- **(iii)** The Campion/Chanavat citations are no longer used.

**The 17-variable context has ELid and FULL in every dimension (2026-12-22, thread "Take over orphaned invertibility and colimit items") [sketch; checked below; its one conditional step, r2 Part X for CaTT's full unary theory Q_C, is now Proposition X_C, also checked].** This is r3's test case: R1 Part II's context Δ, whose strict quotient is strong Steiner but whose Gray hom 𝔉(Δ)(x, z) is not Steiner, because c : J ; a ⇛ J ; b keeps the common whisker J.

*Lemma SS (source–sink attachment).* Let Δ = Δ⁻ + c, where c is a declared generator whose 0-source a has no incoming and whose 0-target b has no outgoing positive-dimensional variable. Then:
1. **Raw side.** A_Δ(a, b) is A_{Δ⁻}(a, b) with c freely attached along its actual raw attaching terms, a cell attachment of Q-computads and hence a homotopy pushout. Every other hom is unchanged.
   - Reason (amended after the check): by r2 Part XIII, a raw hom is the free Q-computad on its declared variables and its crossing roots (roots through an intermediate vertex). By Part XIII §2's monotonicity, every subterm's endpoints lie inside its term's interval. A crossing root's arguments lie in [a, v] or [v, b] with a < v < b, so none contains c, whose interval is [a, b]. Degenerate blocks at a or b are endpoint-only Q-constructors with universal point terms. The source–sink hypothesis is what keeps the other homs unchanged.
2. **Strict side.** 𝔉(Δ)(a, b) is the strict pushout 𝔉(Δ⁻)(a, b) ⊔_{∂Dᵏ} Dᵏ. Every other hom is unchanged, since nothing composes before a or after b.
3. **Consequence.** If η_{Δ⁻} is weak, then η_Δ is weak if and only if the strict hom pushout in 2 is a homotopy pushout of Q-algebras. Equivalently, for any cofibrant model, such as the Q-SSC basis computad of 𝔉(Δ⁻)(a, b) with c attached along any lift of the strict attaching map, the map to the strict pushout is weak. Being a homotopy pushout is a property of the strict square alone. This uses 2-out-of-3, the cube lemma and, to pass to CaTT, Part X's Quillen equivalence α! ⊣ α*.
4. **The same lemma in plain CaTT (the conditional step).** The Part XIII parse is syntactic and carries over to CaTT, so homs of free CaTT algebras are free computads over CaTT's full unary theory Q_C = CaTT(ΣX)(−, +). Q_C is larger than CaTT: for example comp(1₋, x) is a degree-0 operation. Item 3 in CaTT then needs r2 Part X for Q_C: a left semimodel structure on Q_C-algebras, Q_C-SSC, and α_C! ⊣ α_C* a Quillen equivalence. This is not proved anywhere yet. It looks routine: Part X §3.1 goes through with CaTT's SSC on ΣΓ in place of L's one-cut theorem, and §4's degree-0 base is still needed.

*Application, three times.*
- **(i) In Δ.** x has no incoming variable and z no outgoing one, and c runs from x to z. The rest, Δ⁻ = Δ − {c}, is homwise strong Steiner, and it passes r2 Part V's test.
  - The bases of its homs: 𝔉(Δ⁻)(x, y) and 𝔉(Δ⁻)(y, z) are 2-globes. 𝔉(Δ⁻)(x, z) has words
    - in degree 0: f, g, uv, u′v, uv′, u′v′;
    - in degree 1: Ξ, Ζ, Δ, A₀ = α ▷ v, A₁ = α ▷ v′, B₀ = u ◁ β, B₁ = u′ ◁ β;
    - in degree 2: (α, β), a, b.
  - The complete tables of a and b are atomic. Their actual source is S₁ = Ξ A₀ B₁ Ζ, with chain Ξ + A₀ + B₁ + Ζ, which is the negative part of da = Δ − Ξ − A₀ − B₁ − Ζ. (α, β) is a tensor atom.
  - Strongly loop-free: f < Ξ < uv < B₀ < uv′ < A₁ < (α, β) < A₀ < u′v < B₁ < u′v′ < Ζ < g, together with Ξ, A₀, B₁, Ζ < a, b < Δ.
  - So η_{Δ⁻} is weak by the homwise result above, and by Lemma SS it remains to show that the CaTT context C = 𝔉(Δ⁻)(x, z) + c is homotopical.
- **(ii) In C.** C's 0-cells are the six paths. Nothing enters f and nothing leaves g. c's 0-endpoints in C are f and g, since J ; a, J ; b : S₀ ⇒ Δ are 2-cells between 1-cells from f to g.
  - C − {c} is ν of a strong Steiner complex, so SSC holds for it.
  - Lemma SS in CaTT reduces the question to the hom C(f, g). Before c, that hom is the free category on the graph S₀ →J S₁ ⇉(a, b) Δ: the 1-paths f → g are S₀ = Ξ B₀ A₁ Ζ, S₁ and Δ, and the only 2-cells are the whiskered J and a, b.
  - So C is homotopical if and only if the CaTT context C′ = (S₀, S₁, Δ : ⋆; J : S₀ → S₁; a, b : S₁ → Δ; c : J ; a ⇒ J ; b) is.
- **(iii) In C′.** S₀ has no incoming 1-cell, Δ has no outgoing one, and c runs from S₀ to Δ. Before c, the hom C′(S₀, Δ) is the discrete pair {J ; a, J ; b}: its free CaTT hom is contractible onto this pair, by SSC for a graph. Attaching c gives a free Q_C-computad that is weakly equivalent, by the cube lemma, to Q_C D¹ on the arrow J ; a → J ; b, whose strict model is ν(D¹). So C′ is homotopical, given item 4.

Hence η_Δ ∈ W_O, and by r2's characterization **ELid(Δ) and FULL(Δ) hold in every dimension** [argument level, conditional on item 4's Part X for Q_C, and on the same inputs as the homwise result]. The context that separates the two Steiner hypotheses is therefore not a counterexample to r3's Q1.

*What this suggests for Q1 (not yet an argument).* Homwise Steinerness fails exactly when a declared generator's actual table differs from its atom table, as with common whiskers. Lemma SS handles such generators when they sit at a source–sink pair, and it passes the question down into a single hom, where it becomes plain CaTT. A general proof would need two things:
- (P) every finite CaTT polygraph whose linearization is strong Steiner, with the generators as basis, is homotopical. Eckmann–Hilton is excluded, since there dA = 0 is not unital;
- the crossing-part comparison of item 8 for strict homs of that kind.

(P) is a single-hom statement about plain CaTT. Iterating Lemma SS proves it whenever every generator can be peeled off at a source–sink pair of some iterated hom and each remainder satisfies SSC, given item 4's Part X for Q_C, as here.

**Independent check of the 17-variable argument (2026-12-22)** *[Lemma SS 1–3, step (i) and the strict computations in (ii) and (iii) pass with minor amendments. Lemma SS 4 fails as written: CaTT's unary theory is not CaTT itself. The repair needs a CaTT version of r2 Part X, which is not in the repository. Overall: **fail as an argument-level proof; the conclusion is conditional** on that one step, which looks like a direct specialization of Part X]*. This reviewer did not write the argument. It was checked against R1 Part II, r2 Parts I, III, V, X (§§1–3, 5), XIII and XV, the two preceding paragraphs, and r3 §1 (items 3, 6–8 and 10). A small script (run from /tmp, not filed) recomputes the Δ⁻ hom data in (d).
- **(a) Lemma SS 1: passes. The stated reason should be replaced.** r2 Part XIII applies: G_Δ is acyclic (x → y → z, x → z) and x ≠ z. Its generators are the declared variables in hom (a, b) and the whole raw applications whose outer zero-substitution leaves {a, b}.
  - *No crossing generator contains c.* "A root containing c has c's block running from a to b" only covers c at the outer root, but c can sit deep in an argument. The correct reason is Part XIII §2's monotonicity. Every subterm of a term with endpoints (p, q) has endpoints in [p, q] in the topological order. A crossing generator's arguments are terms on slices of a nondecreasing sequence a, …, v, …, b with a < v < b, so every argument lies in [a, v] or [v, b], and neither contains c's interval [a, b]. This part needs no source–sink hypothesis.
  - *Degenerate blocks.* A root with an identity or other point block at a or b (for example c whiskered by 1_b) has zero-labels in {a, b}. It is therefore an endpoint-only Q-constructor whose inactive slices carry universal point terms (Part XIII §§2–3; Part X §2's example 1₋ ; f). By §2 point terms contain no declared positive variable, so c cannot hide in them. Such roots are Q-operations applied to c, not new generators. This is correct.
  - *Other homs unchanged.* This is where the source–sink hypothesis is used. A term containing c in hom (p, q) ≠ (a, b) would need a slice ending at a from some p′ < a, or starting at b. A positive term with distinct endpoints uses a declared variable ending at a (or starting at b), and there is none.
  - *Homotopy pushout.* c's actual source and target (J ; a and J ; b) are raw terms of A_{Δ⁻}(a, b), and the crossing generators and their attaching types are those of Δ⁻. So A_Δ(a, b) = A_{Δ⁻}(a, b) ⊔_{Q∂Dᵏ} QDᵏ, along the actual raw attaching map, with k the hom dimension of c. The pushout is along a generating cofibration with cofibrant source, into a free Q-computad, which is cofibrant. In the left semimodel structure of Part X §5 (all objects fibrant) it is therefore a homotopy pushout. It depends on Part X's premises, as everything in the S37 line does.
- **(b) Lemma SS 3: passes, with one clarification.** The raw square maps to the strict square (ν∂Dᵏ → νDᵏ, ν∂Dᵏ → 𝔉(Δ⁻)(a, b)) in Q-Alg, viewed through R. The corner maps Q∂Dᵏ → ν∂Dᵏ and QDᵏ → νDᵏ are weak by Q-SSC, and the third corner is weak by the hypothesis on η_{Δ⁻}. Homotopy invariance of homotopy pushouts (the cube lemma for cofibrant squares) and 2-out-of-3 then give both directions of "η_Δ weak ⇔ the strict square is a homotopy pushout". R does not preserve pushouts, so the square must be read in Q-Alg.
  - *The "equivalently" clause needs to be stated precisely.* Being a homotopy pushout is a property of the strict square alone. So it can be tested on **any** cofibrant model: a Q-computad B⁻ with a weak map B⁻ → 𝔉(Δ⁻)(a, b) (here the Q-SSC basis computad on the word basis, a trivial fibration), with c attached along **any** lift of the strict attaching map. The raw terms J ; a and J ; b need not be carried over. The clause makes sense only when such a B⁻ exists, as it does here. In general the lemma should say "for a cofibrant model of the strict hom".
  - *From Q to CaTT.* Take B⁻ = α!C⁻_W, with C⁻_W the CaTT basis context and c attached by CaTT terms with the right strict images. By Part X's Quillen equivalence α! ⊣ α* (C_W cofibrant, every algebra fibrant, α*R_Q = R_W), α!C_W → H is weak iff C_W → H is weak. The step "it remains to show that the CaTT context C is homotopical" is therefore correct, but it uses this, and it should say so.
- **(c) Lemma SS 4 (CaTT): fails as written; repairable, but not proved anywhere.**
  - *The false claim.* "CaTT's unary theory, which is CaTT itself" is wrong. Let Q_C be the full unary theory of CaTT, the terms of CaTT(ΣX) from − to +. It contains the non-suspended heads with point substitutions on inactive slices, for example comp(1₋, x) on a 0-cell x of X: a unary operation producing 0-cells. Literal (suspended) CaTT, W, has none of these. The sketch's own phrase "endpoint-only roots are unit/whisker constructors" names exactly these operations, so the identification with CaTT contradicts the parse it relies on. The homs of a free CaTT algebra on a multi-object context such as C are free **Q_C**-computads, not CaTT computads. Q_C sits between W and Q (α = γ α_C, and β restricts to Q_C with βα_C = 1).
  - *What does transfer.* The Part XIII parse is purely syntactic. It uses only that raw terms are equationless, that every head spans its generic zero-interval (the total-cell condition and full support, which CaTT heads satisfy), and that G is acyclic (C's graph on the six paths is). So "the hom of Free_W(C) is the free Q_C-computad on the declared and crossing generators" holds verbatim, and so does Lemma SS 1 with Q_C in place of Q.
  - *What is missing.* Lemma SS 3 in CaTT needs a homotopy theory for Q_C-algebras: a left semimodel structure created by α_C*, Q_C-SSC (for ∂Dᵏ, Dᵏ and the basis computads), and the Quillen equivalence α_C! ⊣ α_C*. This is r2 Part X for Q_C instead of Q, and it is not stated or proved in the repository.
    - Part X's construction looks generic. Its §5 already specializes it to Q = W.
    - Q_C-SSC follows as in Part X §3.1, with L's one-cut FULL replaced by CaTT SSC on the two-vertex context ΣΓ, whose strict quotient ΣνK is strong Steiner with the variables as basis.
    - §4's degree-zero base is needed for Q_C too, since Q_C has degree-zero heads.
  - So the repair is very likely routine, but it is a real step. Until it is written out, steps (ii) and (iii) are conditional. FHM's coinductive definition gives the CaTT form of the homwise criterion (C homotopical ⇔ every hom map is weak, the homs read as W-algebras through α_C*). Nothing further is needed there.
- **(d) Homwise strong Steiner test for Δ⁻: passes.** The word basis of 𝔉(Δ⁻)(x, z) is the declared x → z part (f, g, Ξ, Ζ, Δ, a, b) plus the words of the 2-globe homs: u, u′, α in (x, y) and v, v′, β in (y, z). In degree 0 that gives 2 + 4 paths, in degree 1 it gives 3 + 4 whiskers, and in degree 2 it gives a, b and α ⊗ β. These are the lists in (i). AM signs give ∂(α ⊗ β) = A₀ + B₁ − B₀ − A₁ = dI.
  - Actual tables. I: B₀ ; A₁ ⇒ A₀ ; B₁, with 0-row uv | u′v′. a, b: source S₁ = ξ ; ((α ▷ v) ; (u′ ◁ β)) ; ζ, i.e. Ξ + A₀ + B₁ + Ζ, target Δ, 0-row f | g. Each equals the recursively computed atom, and the script confirms this. With c removed, J no longer occurs in any declared face, so the Part II defect disappears.
  - Unitality holds for every generator. The strong incidence relation is acyclic, as the script confirms. The listed order omits the required f < Δ < g, but adding it creates no cycle: Δ has only g above it, and g is maximal.
  - The homs (x, y) and (y, z) are 2-globes, and G_{Δ⁻} is acyclic. So Δ⁻ passes r2 Part V, and η_{Δ⁻} is weak by the homwise result, with that result's status (argument level, amended).
- **(e) Steps (ii) and (iii): the strict claims pass. The reductions inherit (c).**
  - *(ii).* In C nothing enters f (only Ξ and Δ leave it) and nothing leaves g (only Ζ and Δ enter it). The 1-paths f → g are exactly S₀ = Ξ B₀ A₁ Ζ, S₁ = Ξ A₀ B₁ Ζ and Δ. The 2-dimensional basis elements are I, a and b. I can be whiskered into hom (f, g) only by Ξ on the left and Ζ on the right, and no two of them are 0-composable. So the strict hom νK⁻(f, g) is the free category on S₀ →J S₁ ⇉ Δ, with only identities above. C⁻'s declared faces are atomic, so C⁻ satisfies CaTT SSC. C itself is not Steiner (its strict model is H of Part II §3), which is why the reduction is needed. The single-hom context of Lemma SS 3 is indeed C′, given any CaTT bracketing of J ; a and J ; b with the right strict images, by (b).
  - *(iii).* S₀ is a source, Δ is a sink, and c runs from S₀ to Δ. C′⁻ is a loop-free graph, so SSC holds for it. Strictly, C′⁻(S₀, Δ) = {J ; a, J ; b}, and the strict pushout with D¹ is νD¹. The phrase "attaching c gives the free CaTT algebra on the arrow" is literally false: the hom is a free Q_C-computad with many crossing generators (comp(J, a), comp(J, 1_{S₁}, a), …) plus c. It is, however, weakly equivalent to Q_C D¹ by the cube lemma, since Q_C∂D¹ → C′⁻(S₀, Δ) is weak. Q_C D¹ → νD¹ is weak because D¹ is a pasting context. So C′ is homotopical, given (c).
- **(f) Conclusion.** The homs (x, y) and (y, z) are unchanged, and hom (x, z) is handled by (i)–(iii). Endohoms are point homs. So η_Δ ∈ W_O, and r3 item 3 (r2 Parts II–III) gives ELid(Δ) and FULL(Δ) in every dimension, **conditionally on the CaTT version of r2 Part X for Q_C**. The inputs are the same as those of the homwise result (E5 r5 §3, the replaced point 2, Part X's premises) plus SSC. Amendments:
  1. Change the status from [argument level] to [conditional on Part X for CaTT's full unary theory Q_C].
  2. In Lemma SS 1, replace the "block" reason by the interval argument in (a).
  3. In Lemma SS 3, state the "equivalently" clause for a cofibrant model, and state the use of α! ⊣ α*.
  4. In Lemma SS 4, replace "CaTT itself" by Q_C, and add the missing step.
  5. In (iii), replace "is the free CaTT algebra on the arrow" by "is weakly equivalent to Q_C D¹".
  6. In the closing remark on (P), "iterating Lemma SS" also needs, at each stage, the remainder to satisfy SSC (as C⁻ and C′⁻ do here) and the same Q_C step.

  The example remains a strong piece of evidence that r3's Q1 holds for this context. It is not yet a proof at the status claimed.

**Proposition X_C: r2 Part X for plain CaTT's full unary theory (2026-12-22, thread "Take over orphaned invertibility and colimit items") [argument level, by transcription; independent check below: pass with amendments, applied].** This closes the conditional step, item 4 of Lemma SS above.

Let Q_C = W(ΣX)(−, +) be the full unary monad of CaTT, and α_C : W → Q_C literal suspension. Then the following hold, exactly as in r2 Part X §1:
- there is a monad map β_C : Q_C → W over the strict monad with β_C α_C = 1;
- Q_C-Alg carries the left semimodel structure created by α_C*;
- α_C! ⊣ α_C* and β_C! ⊣ β_C* are Quillen equivalences;
- for every finite Q_C-computad Γ, the free Q_C-algebra maps weakly to W(β_C Γ), with the translated attaching terms.

*Proof.* Part X transcribed section by section, with L replaced by CaTT. Only one premise changes.
- **§2, raw heads and β.** Every CaTT pasting arity is a wedge ΣΘ₁ ∨ … ∨ ΣΘ_r. In the two-vertex crossing situation its zero-labels weakly increase, so there is a unique crossing index j, and the inactive inputs are point terms over − or over +. The parse is purely syntactic, so it is unchanged.
  - β_C comes from the suspension model: a W-algebra A gives a two-vertex CaTT-algebra with hom(−, +) = A and terminal endhoms. A head acts on its crossing block Θ_j by a native coherence over Θ_j, with its boundary interpreted first.
  - *(Amended.)* Take w_{H,j} by ordinary CaTT FULL on the pasting context Θ_j, as r2 Part VI §5 (3) does for L. This transcribes verbatim. The sharper choice w = coh_{Θ_j}(b⁻ → b⁺)[id] is also legal, with a free-variable lemma proved by raw-tree induction. The operation case projects to the operation case only when dim ΣΘ_j = dim P. Otherwise b^± are full in Θ_j, and the coherence case applies.
  - As in L, Q_C is not normalized in degree 0: comp(1₋, x) is a degree-0 operation.
- **§3.1, Q_C-SSC.** For a finite Q_C-computad Γ with strict quotient νK, K strong Steiner with the variables as basis, ΣΓ is a CaTT context with strict quotient ΣνK, which is strong Steiner. This is the one premise that changes: CaTT's SSC, in its prescribed-boundary FULL form with arbitrary attaching terms (Benjamin–Markakis–Sarti 2405.00398, Benjamin–Markakis 2406.12127, as in r5 §2), applies to ΣΓ directly, in place of L's one-cut FULL theorem. It gives prescribed-boundary FULL in the crossing hom. By §2's parse, that crossing hom is literally the free Q_C-computad on Γ. So Q_C-SSC holds, with nonnative attaching terms allowed.
- **§3.2, §4, §5, §6.** These use only three inputs: Q_C-SSC on the finite strong Steiner computads Dᵏ, D¹, each globular arity Θ, and CΘ (whose strict presentation is I ⊗ λΘ); native FHM (arXiv 2406.13240, 2511.09849); and the identity φ_C α_C = α_C. So they transcribe verbatim, including the degree-0 prism (4.2) for the nonnative point operations.
- **§7.** For a finite Q_C-computad Γ, W(ΣΓ)(−, +) → W(β_C Γ) is weak.

*Use in Lemma SS 4 and the 17-variable argument.*
- Homs of free CaTT algebras are free Q_C-computads, by the same parse as r2 Part XIII.
- A declared generator at a source–sink pair is a cell attachment of Q_C-computads, hence a homotopy pushout in Q_C-Alg. Item 3 of Lemma SS then holds in CaTT, with α_C! ⊣ α_C* in place of α! ⊣ α*.
- Steps (ii) and (iii) need nothing further *(amended)*. A hom of a multi-object Q- or Q_C-algebra is an algebra over a larger unary theory. So the question is always tested on a cofibrant model α!(W-computad) or α_C!(W-computad), and the Quillen equivalence makes it a plain CaTT context before any hom is taken. Step (i) → (ii) uses L's Part X §6 (α! ⊣ α*), and step (ii) → (iii) uses α_C! ⊣ α_C*. The homs taken are homs of W-algebras, hence Q_C-algebras. No higher unary theory appears.

**So the 17-variable context has ELid and FULL in every dimension** [argument level]. It rests on: Proposition X_C (checked, below); L's r2 Part X with its one-cut and SSC premises; CaTT SSC in the FULL form; r2 Parts III, V and XIII; FHM and the mixed-cells R4 Proofs A–C; and the inputs of the homwise result, namely E5 r5 §3 and point 2 as replaced, which is argument level and written out in its check.

**Independent check of Proposition X_C (2026-12-22)** *[**pass with amendments**. §2's β_C exists, and the native-coherence choice is legitimate, but the stated reason is incomplete: it needs a free-variable lemma proved by induction, and in one case it names the wrong side-condition case. §3.1 and §3.2–§6 transcribe. Nothing in them uses a property of L that CaTT lacks. The "Use in Lemma SS 4" conclusion is right, but its citation of Part X §7 and "β C" is wrong. The bold conclusion follows at argument level, on a longer list of inputs than it states]*. This reviewer did not write the proposition. It was checked against r2 Parts VI (§§2–7, the suspension-obstruction part), X (all sections), XIII (§§1–3), r3 §2 items 1 and 7–8, and the two 17-variable paragraphs above.
- **(a) §2: β_C and the native coherence on Θ_j. Passes, with the argument completed as follows.**
  - *The parse.* Every CaTT arity of dimension ≥ 1 is ΣΘ₁ ∨ … ∨ ΣΘ_r. There are no 0-dimensional coherences, and W(ΣX)(+, −) is empty. So the zero-labels of any well-typed assignment into the two-vertex model weakly increase, and a crossing head has a unique index j. By Part XIII §2's monotonicity, the inactive inputs are universal point terms. A head on the arity D⁰ has equal endpoints, so it never crosses. This is right as stated.
  - *What r2 actually does.* Part VI §5 (3) does not argue by restricting the side condition. It chooses w_{H,j} by **ordinary CaTT FULL on the pasting context Θ_j**, with any term allowed. The same choice transcribes verbatim to CaTT heads, using the strict functor F(P) → ΣF(Θ_j) that sends inactive slices to identities. This is the minimal transcription, and it already gives β_C. So "this is the argument of r2's suspension-obstruction part with CaTT's side condition in place of L's" misdescribes Part VI. What X_C asserts is a sharper choice: w_{H,j} = coh_{Θ_j}(b⁻ → b⁺)[id].
  - *The sharper choice is legitimate, but the sentence "s and t project to full terms over Θ_j" needs a lemma.* Write ev for evaluation in S(T_C(Θ_j)) under the formal assignment of Part VI §5. **Lemma:** if every lower-stage w is a variable (the n = 1 point) or a single coherence with identity substitution, then for every crossing subterm u over P, FV(ev u) is the desuspension of FV(u) ∩ Var⁺(ΣΘ_j). *Proof by raw-tree induction.* For a crossing root H′[σ] with index k, ev u = w_{H′,k}[γ], so FV(ev u) = ⋃_{y ∈ Θ′_k} FV(ev σ(y)), because a coherence with identity substitution uses all of its arity's variables. The σ(y) outside the active slice are terms whose endpoints carry the same colour. By monotonicity they lie in slices of P other than j, so they contain no variable of ΣΘ_j. This is a simultaneous induction with the choice of w, and the proposition should state it.
  - *The side-condition cases.* Let d = dim P.
    - Coherence case: s and t are full in P, so b⁻ and b⁺ are full in Θ_j, and coh_{Θ_j}(b⁻ → b⁺) is a legal coherence-case head. ✓
    - Operation case with dim ΣΘ_j = d: Var(∂⁻P) ∩ ΣΘ_j = Σ∂⁻Θ_j, so b^∓ are full in ∂^∓Θ_j (strengthen to the subcontext ∂^∓Θ_j). The output dimension d − 1 equals dim Θ_j, so this is a legal operation-case head. ✓
    - **Operation case with dim ΣΘ_j < d: X_C is wrong here.** A block with no d-variable lies entirely in both ∂⁻P and ∂⁺P, so b⁻ and b⁺ are both **full in Θ_j**, not "over ∂^∓Θ_j". The operation case is not available (its output dimension would be dim Θ_j < d − 1). The coherence case is, so the head exists, but via the other rule.
  - *Strict images.* In the coherence case c_{H,j} is an identity. In the operation case it is the total cell of Θ_j when dim ΣΘ_j = d, and an iterated identity on it otherwise. In each case it matches the image of the chosen coherence. So β_C is over the strict monad, as Part VI §6's last paragraph requires.
  - *Degenerate blocks.* If Θ_j = D⁰ and n = 1, the head is a 1-dimensional operation (for example comp(1₋, x)), and w is the formal point x. This is Part VI's n = 1 prescription. If Θ_j = D⁰ and n ≥ 2, every term over D⁰ is full, and the only 0-term is x. So w = coh_{D⁰}(b⁻ → b⁺) is legal (for n = 2 it is the identity on x, as for the unitor coh_{D¹}(1 ; f → f)). No term of negative dimension is used.
  - *Literal suspended heads.* For H = ΣH₀, Part VI's (4) gives b^± = s₀, t₀ by induction, and coh_{Θ}(s₀ → t₀) = H₀. So the sharper choice agrees with w_{ΣH₀,1} = H₀, and β_C α_C = 1. ✓
  - *Monad map.* Exact typing, substitution and naturality are Part VI §6 verbatim. So β_C : Q_C → W is a monad map over the strict monad with β_C α_C = 1. ✓
  - **Amendment 1.** Either cite Part VI's FULL-on-Θ_j choice, which suffices, or keep the native coherence and add the lemma above and the corrected case split ("projects to the operation case when dim Θ_j = dim P − 1, and to the coherence case otherwise"). Drop the claim that this is "the argument of r2's suspension-obstruction part".
- **(b) §3.1, Q_C-SSC: passes, with two clarifications.**
  - *ΣΓ is a CaTT context.* Prove it by induction on the declarations of Γ, simultaneously with "the crossing hom of ΣΓ_{<x} is the free Q_C-computad on Γ_{<x}". The attaching terms of x are elements of the free Q_C-algebra on Γ_{<x}. By the inductive identification they are CaTT terms over ΣΓ_{<x} with endpoints −, +, and they are parallel. So (ΣΓ_{<x}, x : s → t) is well formed, nonnative attaching terms included.
  - *The identification is literal.* CaTT raw syntax has no equations. The endhoms of ΣΓ contain no declared variable, so the inactive inputs are universal point terms over − or +. Part XIII §3's constructor presentation therefore applies verbatim, and the crossing hom is the free Q_C-computad on Γ in both directions. ✓
  - *Strict quotient.* F(ΣΓ) = ΣF(Γ) = ΣνK = ν(ΣK). Suspension preserves strong Steiner complexes (atoms are suspended atoms together with the two new points, and the order puts − below and + above everything). The basis is {−, +} together with the shifted variables. This is the same assertion r2 Part X §3.1 makes. ✓
  - *Form of SSC.* r3 §2 item 1 states SSC as relative coherence. What is used is its trivial-fibration form, prescribed-boundary FULL in every hom, for an **arbitrary** CaTT context whose strict quotient is strong Steiner on its variables, with arbitrary weak attaching terms (r5 §2; r2 Part X §1's premise "ordinary SSC fullness including actual weak attaching terms"). That is a hypothesis on F(ΣΓ) only, so arbitrary Q_C attaching terms are allowed. Restricting the trivial fibration W(ΣΓ) → F(ΣΓ) to the hom (−, +) gives Q_C-SSC. ✓ This is the premise Part X already uses for W, so no new premise enters. The citation should be "Benjamin–Markakis–Sarti 2405.00398, Benjamin–Markakis 2406.12127 (r3 §2 item 1), in the FULL form of r5 §2", not "Benjamin–Markakis" alone.
- **(c) §3.2–§6: pass. No property of L is used.** Each L-specific input was checked:
  - The one-cut theorem occurs only in §3.1, where (b) replaces it.
  - I ⊗ λΘ in §4 is the Steiner/Ara–Maltsiniotis tensor of augmented directed complexes. It presents the **strict ω-categorical** cylinder ν(λD¹ ⊗ λΘ) on the native prism generators (R4 Proof A). It does not involve Gray enrichment of homs, and Q and Q_C have the same strict monad (F(ΣX)(−, +) = F(X)). So the claim that CΘ is finite strong Steiner on its prisms is the same statement in both theories.
  - The remaining inputs are generic:
    - §3.2 uses Q_C-SSC, β_C's strict-image preservation from (a), and native FHM Thm 2.4.8.
    - §4 uses FHM's native cylinders, the choice φ_C α_C = α_C, and Q_C-SSC on CΘ and on D¹ for (4.2).
    - §5 uses the small object argument for the finitary monad Q_C (terms are finite) with generators α_C! I and α_C! J, and the fact that all algebras are fibrant because fibrations are created by α_C*.
    - §6 uses only α_C* β_C* = 1 and β_C* α_C* = φ_C*.
  - **Amendment 2 (minor).** The list "Dᵏ, D¹ and CΘ" omits Q_C-SSC on the free Q_C-computad on each globular arity Θ, used in §3.2 for the padded boundaries. Part X §3.1 covers it ("in particular on each globular arity"), and so does (b).
- **(d) "Use in Lemma SS 4": the conclusion is right. The stated route is miscited.**
  - *Why no higher unary theory appears.* The trap is real. A hom of a multi-object **Q**-algebra (for example A_Δ(x, z), whose 0-cells are the six paths) or of a multi-object Q_C-algebra carries operations that come from heads with two crossing levels. That is the unary theory of Q or Q_C, not Q_C. The argument never takes such a hom. At each stage the homotopy-pushout question is tested on a cofibrant model that is the image under α! (or α_C!) of a W-computad, and the Quillen equivalence turns it into a question about that W-computad, a plain CaTT context. Only then is a hom taken, and it is a hom of the W-algebra W(C) or W(C′), which is a Q_C-algebra.
    - (i) → (ii): Lemma SS 3 in L, with B = α!(C⁻_W + c) (c attached by native CaTT terms with the right strict images) and L's Part X §6 α! ⊣ α*.
    - (ii) → (iii): Lemma SS 3 in CaTT on W(C), whose hom (f, g) is a Q_C-algebra, with B′ = α_C!(C′⁻ + c) and X_C's α_C! ⊣ α_C*.
    - (iii) ends with Q_C D¹ → νD¹, which is Q_C-SSC on D¹.
  - *The miscitation.* "Step (ii) passes from the L-hom question to the CaTT context β C through r2 Part X §7" is wrong. §7 concerns two-vertex suspended contexts L(ΣΓ)(−, +), and A_Δ(x, z) is not of that form. The passage is Part X §6's Quillen equivalence applied to the cofibrant model, as the amended Lemma SS 3 and (b) of the previous check already say. "β C" is harmless only because β α = 1 makes it C_W.
  - **Amendment 3.** Replace that sentence by the two-stage route above. State explicitly that every hom taken is a hom of a W-algebra, and that this is why the Quillen-equivalence step comes before each hom is taken.
  - *Other CaTT inputs, all present.* η_{C⁻} and η_{C′⁻} are weak by SSC (C⁻ is ν of a strong Steiner complex, and C′⁻ is a loop-free graph). FHM's hom-wise criterion for W-algebras holds with objects fixed. The source–sink hypotheses hold in C and C′ (checked in the previous review, (e)).
- **(e) The bold conclusion follows at argument level. Its "rests on" line is incomplete.** With Amendments 1–3, Lemma SS 4 holds, and so do (ii) and (iii), so η_Δ ∈ W_O and r2 Part III gives ELid(Δ) and FULL(Δ) in every dimension. The conclusion rests on:
  1. X_C, which is a transcription and not written out section by section;
  2. L's r2 Part X with its premises (the one-cut FULL theorem and ordinary SSC), used in (i) and in Lemma SS 3;
  3. CaTT SSC in the FULL form with arbitrary attaching terms, used for Q_C-SSC, C⁻ and C′⁻;
  4. r2 Parts III, V and XIII;
  5. FHM (2406.13240, 2511.09849) and R4 Proofs A–C for the native cylinders;
  6. E5 r5 §3 and the replaced point 2 for the homwise step (i). The point 2 check asked for its replacement to be written out once in house before its status is upgraded.

  **Amendment 4.** List these inputs. Change X_C's status to "argument level, independently checked (pass with amendments)". The 17-variable header's "**conditional** on r2 Part X redone for Q_C" can then be lifted, and S37's entry in `open-issues.md` should be updated to match (not done here).

**Strict-quotient counterexample (2026-12-22, argument level).** The [round 3 analysis](conjectures/answered/gray-catt-relative-coherence-steiner-r3-2026-12-22.md) applies the suspension comparison before each of two hom calculations. A shared directed interchanger realizes the middle-wire obstruction, with first failures ELid₆ and FULL₇. This refutes both the strict-quotient conjecture and (P) above. Every relative cylinder retains the base hom, so full relative coherence cannot establish U4.6 for all strong Steiner bases in L. The counterexample does not decide the existence of a direct equivalence fixing the base.

**After the round-3 counterexample: what is lost, and the base-fixing route (2026-12-22, thread "Take over orphaned invertibility and colimit items").** The answer (`conjectures/answered/gray-catt-relative-coherence-steiner-r3-2026-12-22.md`) was re-run, and its script reproduces. It was then independently checked, with the verdict pass with amendments and no conclusion changed; the check is appended to that file.

The answer gives a 25-variable L-context Γ with three properties:
- its strict quotient is strong Steiner;
- η_Γ ∉ W_O, with first failures ELid₆ and FULL₇;
- every relative cocone or cone cylinder on Γ contains the failing (x, z)-hom unchanged.

It uses this thread's Lemma SS and Proposition X_C in finite-degree form. It also refutes statement (P) above, already on the ordinary middle-wire context M.

*What is unaffected.* Everything proved through homwise strong Steinerness:
- couni's coTr_n for every pasting Γ and every n;
- the single-suspension and one-dimensional cases;
- B23's L reading for every pasting Γ, by the odd dual;
- the 17-variable result.

The cocone cylinders over pasting bases are homwise strong Steiner, by R1 Part III.

*What is lost.* The whole-context route, ELid/FULL on all of coTr_n(Γ; c) or Tr_n(Γ; c), is false for some strong Steiner Γ that is not pasting, for every n. Its uses beyond pasting Γ:
1. **couni's coTr_n premise as derived syntax for non-pasting Γ** (spec §6.3; kernel summary item 4; `grpd-locality.md` row 11). The colimit heads stay in chapter 1's table for such Γ, and INIT's levels remain the universal property. Nothing is unsound.
2. **B23's L reading for non-pasting strong Steiner Γ** (`limits-free-soundness.md` §12.10).
3. Spec §9's span translation, which was already P-only.

The Chapter 8 instances that once fell back to U4.6-L were settled by the one-cut theorem (`chapter8-brep.md` §7.8), so they lose nothing.

*The weaker statement suffices.* Both uses need only a **base-fixing equivalence**.
- couni needs σ, τ between coTr_n(Γ; c)[γ] and the transposed cocone context, identity on Γ and X, with invertible comparisons κ that are identities there. Lemma U4.3 then transports INIT's universal property. That lemma uses nothing else.
- B23 is the statement Tr_n(Γ; c) ≃ Cone((Dⁿ)° ⊗ Γ; c)[π], which is again a base-fixing context equivalence. The L reading needed FULL only to build it by Corollary G′.
- The counterexample does not touch this. The failure sits in the shared base hom, which σ, τ and κ never move. This agrees with the check's item (5).

*A caution on the form of the general statement.* "Two sink extensions of Γ with the same strict image relative to 𝔉(Γ) are equivalent under A_Γ" is probably **false** for this Γ. Its (x, z)-hom contains two parallel 6-cells with the same strict image and no 7-cell between them. Two sink extensions that attach a variable along one or the other would have equal strict images, but would plausibly not be equivalent under A_Γ. (Not proved; the obstruction would need the attachment to detect the missing 7-cell.) So the base-fixing statement must use the fact that both contexts are built by **the same syntactic decoration of Γ's actual terms**, not merely that their strict images agree.

**Proposition U4.6-rel (base-fixing equivalence by generic decoration) [sketch; independent check 2026-12-22: **fails at steps 3–4 as written**; open, reduced to the marked input (G⁺) or the horn route, see the check below; posed in general form as `conjectures/outbox/gray-catt-base-fixing-decorations.md`].** For every finite L-context Γ and every n, there are σ, τ and κ as above between coTr_n(Γ; c)[γ] and the transposed cocone context, so colim's couni is derived at level n. *(Amended.)* B23 would follow from the repaired statement together with L-existence of (Dⁿ)° ⊗ Γ and of π, and the contravariant (REP) Morita lemma.

*Construction.* Both contexts are **decorations** of Γ: Γ followed by new variables N_i(v, l), one for each variable v of Γ and each basis cell l of the parameter. Their types are instances of templates over the universal disk D^{dim v}, with v's actual boundary terms w and their decorations decor_i(w) substituted in.
- Decorations of composite terms come from generic decorated heads. For each head h over its pasting arity Q, there is a fixed term over the decorated cylinder Cyl_i(Q). This is spec §5.4.2's P(coh) := Π(Q, B)[Cone(γ)] for the cone side, and the r3 answer §7 "Decorating the heads" for the cocone cylinders.
- Lemma U4.5 shows that the transposed context has this form, with Gray cylinder entries t ⊗ Dⁿ of the decorated cocone entries.

Then build σ, κ (and symmetrically τ) **by the same pattern, once per arity, then substitute.**
1. *Generic comparison context.* For a pasting arity Q, let G(Q) be Q, then both decorations Cyl₁(Q)|_new and Cyl₂(Q)|_new over the same Q and X, then a comparison variable κ(q, l) : N₁(q, l) → N₂(q, l)-as-transported for each variable q of Q. Its strict model is the relative cylinder of the cocone over Q with parameter (λDⁿ ⊗ λD¹)°, which is strong Steiner. Its homs are R1 Part III's C(T) ⊗ D with D now the strong Steiner complex (λDⁿ ⊗ λD¹)°.
   - **Input (G):** G(Q) is homwise strong Steiner for every pasting Q, so ELid/FULL hold there by item 8. R1 Part III is stated for the parameter (λDⁿ)°; its construction uses only that D is finite strong Steiner, but this has not been re-checked.
2. *Generic head comparisons.* For each head h over Q, choose once, by FULL in G(Q) at the identity strict image, an invertible cell ρ_h between decor₁(h)[σ_Q] and decor₂(h), whiskered by the κ's of h's inputs, together with its higher coherences. Here σ_Q is the generic σ on Cyl₁(Q), built in increasing dimension of Q's variables by FULL in G(Q). These choices restrict on faces, because they are made in the parameter face globe and in increasing dimension of Q's variables, as in r3 §7 steps 1–4.
3. *Substitution into Γ.* Define σ(N₁(v, l)) as the generic top term over D^{dim v}, with the base variables sent to v's actual boundary terms, N₁(b) ↦ σ(decor₁(w_b)), N₂(b) ↦ decor₂(w_b), and κ(b) ↦ the comparison κ(w_b) that ρ assembles on composite w_b.
   - Its type is literally σ applied to N₁(v, l)'s type, because σ(decor₁(w)) = decor₁(w)[σ] by definition of substitution, and decor₁ is itself defined by substituting generic head terms.
   - Define κ(N₁(v, l)) the same way, and τ and the second comparison symmetrically.
   - Every choice is a generic term over a pasting-arity context G(Q) or G(D^m), substituted along Γ's actual terms. So substitution compatibility is associativity of raw substitution, and nothing is ever lifted in a hom of Γ itself.
4. *Invertibility.* κ's components are invertible because their generic versions are invertible in G(Q) (identity strict image and ELid there, so inverse data come from FULL), and substitution preserves inverse data.

*Status and inputs (amended after the check).* (G) holds at argument level, but it is not enough. σ on top entries needs transport against κ, which is directed and unmarked in G(Q). So the missing input is (G⁺), FULL/ELid for G(Q) with κ marked `inv` relative to the collapsed model, plus a composition of comparisons for Lemma U4.3. Steps 1–2 never use coherence of Γ. What needs checking:
- (G) itself;
- that "decorations of Γ" really describes both contexts, since spec §5.4.2 builds cones over arbitrary Γ by exactly this recursion and Lemma U4.5 identifies the transposed context;
- the face-compatibility bookkeeping in step 2, which is the same as in r3 §7.

If the check fails, the general form to pose is: generic decorations that agree over every pasting arity give base-fixing equivalent decorations of every finite L-context (standard 11).

**Independent check of Proposition U4.6-rel (2026-12-22)** *[**fail as written; the strategy survives, with a repair route**. (G) is plausible and almost provable from R1 Part III and item 8. Face bookkeeping (step 2) passes with wording fixes. But step 3 cannot produce σ on the top entries of Γ's variables from G(Q): the needed generic term does not exist in G(Q)'s strict model, because κ there is a directed, unmarked variable. Step 4's reason for invertibility is wrong. Lemma U4.3's hypothesis, comparisons of the composites τ[σ] and σ[τ] with the identity, is not supplied. So the coherence input is not only (G). The status should go back to "open", reduced to the input (G⁺) below]*. This reviewer did not write the proposition. It was checked against the two paragraphs above, Lemmas U4.3, U4.5 and U4.6 with the U4.6 check, the θ-step check, spec §5.0 and §§5.2–5.4.3, `specified-cones.md` §4 and §9, R1 Part III §§1–7, r3 §§6–7 with r3's check (item (5)), and `design-decisions.md` §6 (F1). Nothing was machine-checked.

- **(a) "Both contexts are decorations of Γ": true in P, by definition in L, with three amendments.**
  - *coTr_n in P.* It is a decoration. Cones over arbitrary Γ use P(coh_{Q,B}[γ]) = Π(Q, B)[Cone(γ)] (spec §5.4.2). The cylinder recursion lifts by (coh_P[δ])↑ = (coh_{P↑Y})[δ↑] (`specified-cones.md` §9). So by induction on terms, L^k(t[δ]) = L^k(t)[δ↑…↑], and the level-n decoration of h[γ] is one generic term over Tr_n(Q; c) (O(Tr_n(OQ; c)) for cocones), substituted. O is a syntactic duality and OQ is pasting, so this passes to coTr_n. The variables over v are indexed by the basis of λDⁿ, as the proposition says.
  - *coTr_n in L: not yet defined for n ≥ 1 (defined 2026-12-22: 'Definition of coTr_n(Γ; c) in two-tier L for every finite Γ' below).* `specified-cones.md` §9 says "under L the shapes are the same contexts", but its fillers are CaTT RC and N fillers across objects. Spec §5.0 accepts those in L only with `ps`/`inv` marks and E5 ("cones over arbitrary Γ, higher: as RC across objects"; "N with objects in Y: `ps` on the squares + E5"). For pasting Γ the earlier checks avoid this: they presuppose an L-presentation of coTr_n with the right Gray images, which FULL on homwise strong Steiner contexts provides. **Amendment 1:** define coTr_n(Γ; c) in L as the decoration whose generic heads are chosen in L over the pasting-arity contexts coTr_n(Q; c), by FULL there (item 9 via the odd dual, R1 Parts III, V and VI), with the Gray images fixed by θ. Then it is a decoration by definition. Its identity with spec §5.4.3's O(Tr_n(OΓ; c)) then holds in P only.
  - *The transposed context.* Lemma U4.5 is a statement about strict models. It does not show that any syntactic context "has this form". The syntactic transposed context for arbitrary Γ is **defined** by r3 §7's recipe: disk templates, then decorated heads, then substitution. **Amendment 2:** say so. Also, r3 §7 builds decorated heads only for the heads its Γ uses: one-hom binary heads, path composition, whiskerings and I, on one- and two-factor arities. "For every finite L-context" needs the m-factor version of Φ in (5). Iterating the right-to-left gluing H_i = C(T_{i+1}) ⊔ (T_{i+1} ⊗ H_{i+1}) gives the candidate, and r3 §7 item 1's naturality argument should go through. It has not been written.
  - *Faces of decorated heads.* Both decorations satisfy "the face of decor_i(h) is literally decor_i of the face expression". For decor₂ this is r3 §7 items 2 and 4. For decor₁ it holds because the types of lifts are built from the lifts of their boundaries (`specified-cones.md` §4.1, Lemma 1). That part passes.

- **(b) G(Q): well defined, and (G) is essentially provable. But G(Q) is the wrong generic context for σ.**
  - *Variables and types.* G(Q) consists of Q and X, then N₁(q, l) and N₂(q, l) for q ∈ Q and l in the basis of λDⁿ, then κ(q, l). For the strict model to be the D′ := (λDⁿ ⊗ λD¹)° cylinder, κ(q, l) must be the generator q_q ⊗ (l ⊗ e). Its type is therefore the Leibniz boundary in D′: it contains κ(∂q, l), as "as transported" says, and also κ(q, ∂l), which the text omits. It runs from a pasting of N₁(q, l) with κ's to a pasting of κ's with N₂(q, l), not N₁ → N₂. These declared types must be realized as L-terms with atomic face tables before G(Q) is a context. r3 §7's prefix lifting does this, by FULL on based-subcomplex prefixes.
  - *The strict model and (G).* R1 Part III §2 (the gluing lemma for any finite strong Steiner H), §3, and §4 (H_i^{(n)} ≅ H_i ⊗ D, the universal property with νD → E(a_i, X)) use only that D is a finite strong Steiner complex. I re-read them for this. D′ is strong Steiner: AM Prop. A.3, and (K ⊗ L)° ≅ K° ⊗ L° because the total dual negates every differential. Both ends are identified with the canonical model by θ, which is an isomorphism of 𝔉-images for pasting Q (θ-step check), and θ sends generators to generators, hence atoms to atoms. So G(Q) is homwise strong Steiner, and item 8 gives ELid/FULL. **(G) passes at argument level**, given Amendment 1 and the realization of κ's types above.
  - *The κ typing.* κ must live in the second context. Its source is σ of the first decoration, and its target is the second decoration. In G(Q) the variables N₁(q, l) stand for those σ-images, and that is the right reading for the **inputs** of a head. But then "σ_Q, the generic σ on Cyl₁(Q), built by FULL in G(Q)" (step 2) is vacuous: in G(Q), σ_Q is the identity. The generic σ that is actually needed is on the **top entries of a disk**. See (c).

- **(c) Steps 2–3: the head comparisons pass; σ on variables fails.**
  - *Step 2 (ρ_h).* By FULL in G(Q), ρ_h exists at the image of the D′-cylinder cell q_h ⊗ l ⊗ e under the head's classifying map. That image is **not** an identity: it is a composite of κ generators and directed mixed cells (R1 §5's M, with B replaced by κ). "At the identity strict image" is wrong. "Whiskered by the κ's of h's inputs" should read "with boundary built from κ(∂h), which is assembled recursively from ρ on h's boundary expressions, and from κ(h, ∂l)". With that type, face restriction is r3 §7's bookkeeping, done in the parameter face globe and in increasing dimension. That part passes.
  - *Step 3: the gap.* For a variable v of Γ, σ(N₁(v, l)) must be a term **of the second context**. Its boundary has the first shape (decor₁(w)[σ]). The only available cell with the right "body" is N₂(v, l), whose boundary has the second shape (decor₂(w)). In the generic version, the base is D^m with the top entries N₁(top, ·) and κ(top, ·) removed, and every lower κ is a directed variable. To reach a first-shape boundary from N₂(top, l), one side must be transported **against** κ. Smallest instance (m = 1, n = 0, before the vertex κ's are trivialised): the hom (x, X) of the generic context is the free category on N₁x →κ_x N₂x →N₂f f;N₂y ←f▹κ_y f;N₁y. It has no arrow N₁x → f;N₁y, so FULL gives nothing. In Γ itself the vertex κ's can be taken to be identities, but κ(w) on a composite face w is a substituted ρ_h and is not an identity. So the same obstruction appears one dimension up for every v with a composite boundary, for example τ : f ∗₀ g ⇒ h at n ≥ 1, or at n = 0 whenever the two decorations bracket P(f ∗₀ g) differently. The text's "generic top term over D^{dim v}" therefore has no generic source in G(D^m).
  - *What would be needed instead.* Either inverses of the lower κ's, or FULL in the second context at its (v₀, X)-homs. The latter is exactly what the proposition sets out to avoid, and it is not known for the round-3 Γ (r3 check (5)).
  - *Literal typing.* Given a σ on variables, "σ(N₁(v, l))'s type is literally σ of the declared type" holds, by associativity of substitution and because decor_i is defined by substituting generic heads. That claim passes, but it is conditional on the step above.
  - *Hidden coherence in Γ.* None in steps 1–2. The repair below also avoids it. As written, step 3 would need it, through FULL in the second context.

- **(d) Higher coherence and Lemma U4.3: not supplied.**
  - *Step 4's reason is wrong.* In G(Q) the κ's are unmarked variables. So neither they nor ρ_h are invertible there, and "substitution preserves inverse data" has no inverse data to preserve.
  - *A correct reason, once σ exists.* If σ is built so that σ(N₁(v, l)) has the same 𝔉-image as N₂(v, l) (θ, inductively), then the substitution G(Q) → (second context) factors through the collapse D′ → (λDⁿ)°, which sends κ to identities. So every κ(v, l) and every substituted ρ_h has identity 𝔉-image in the second context. By (F1) and `design-decisions.md` Prop. 6.1 in two-tier L, it is then `inv`. In V + S this needs `ord` on X, as in the U4.6 check (b). This also explains why the mixed interchangers between Γ's cells and κ cause no trouble: after the collapse they are identities.
  - *Composites.* Lemma U4.3 needs invertible comparisons τ[σ] ⇒ id and σ[τ] ⇒ id. The construction gives κ : σ(N₁) ⇒ N₂ in the second context and κ′ : τ(N₂) ⇒ N₁ in the first. The composite cylinder κ′[σ] followed by κ needs a generic vertical composition of cylinders over D′ ⊗ (λD¹ ∨ λD¹). That is the same kind of construction, but it is not stated. A cleaner alternative is to restate U4.3 for a span Δ₁ → G(Γ) ← Δ₂ whose legs are invertible-horn extensions (route (ii) below).
  - *Naturality in the carrier* is automatic once everything is a substitution fixing Γ and X. That part passes.

- **(e) The caution paragraph: plausible, and consistent with this check.** The two parallel identity-image 6-terms s, s′ of the (x, z)-hom have no 7-term between them (r3 §5 and check (3)). Sink extensions that attach a variable along s ▷ q_z and along s′ ▷ q_z have equal relative strict images. An equivalence under A_Γ would plausibly force a connecting cell between the whiskered terms in the (x, X)-hom. That hom contains E′ of the (x, z)-hom, and E′ preserves weak equivalences in each input, so the missing 7-cell should persist. This is not proved, as the paragraph says. The lesson stands: the construction must recurse on the **syntax** of Γ's terms and never compare two different terms of Γ. Steps 1–2 respect that, and so does the repair.

- **(f) B23: not justified by "the same construction".**
  - *Two missing steps.* Cone((Dⁿ)° ⊗ Γ; c)[π] is a three-stage decoration: tensor templates C_h (spec §5.3.2), then P, then π. Two steps are missing beyond (G)'s cone analogue, which follows by the odd dual.
    - (Dⁿ)° ⊗ Γ must exist as an L-context for arbitrary Γ. Spec §5.3.2 is CaTT, and across objects it is "as RC across objects".
    - π must be an L-substitution. For a variable t with a composite face w, π(t ⊗ l) needs a cell between the collapses of the C-templates of w. Built generically, its context has free cells between parallel terms of equal image, which is R2 Part VI's non-homotopical shape and is not covered by (G). So π meets the same generic-versus-actual mismatch as σ in (c).
  - *Morita direction.* B23 is about cones, so its transport uses the contravariant (lim/REP) form of Morita, not Lemma U4.3 as stated for μ.
  - *Status.* B23 for non-pasting Γ is at most as good as the repaired couni result, plus these two steps.

**A repair route (not carried out).**
- **(G⁺).** Let G(Q)^inv be G(Q) with every κ marked `inv`. Ask for FULL/ELid of G(Q)^inv relative to the collapsed strict model 𝔉(Cyl₂(Q)), with κ ↦ identity.
  - Then the generic top terms exist: σ(N₁(top, l)) is the transport of N₂(top, l) along the lower κ's and their inverses, κ(top, l) is its cancellation filler, and the inverse data exist too, all over pasting arities.
  - Steps 3–4 then go through as written, with invertibility from (F1) as in (d).
  - Candidate sources: (G) together with the inverse-package trivial cofibration A → A⁺ (r2 Part XIV, with E′ preserving it by E5 r5 (3.1)), or r5 §§4 and 7 (raw cylinder operations; neutrality of an ambient package). Neither is checked here. Note that 𝔉(G(Q)) → 𝔉(Cyl₂(Q)) is not itself a weak equivalence, because κ is directed there. The comparison must go through the marked or localized side.
- **(ii) Horn route.** Δ₂ ↪ G(Γ)^inv ↩ Δ₁ add the pairs (N_i(v, l), κ(v, l)) in which N_i(v, l) is a free face of an invertible κ(v, l). A Morita lemma for such invertible-horn extensions needs only transport along invertible cylinders over disks, which is again a pasting-arity statement. It would also remove the composite problem in (d).

Either is a good candidate for the standard-11 question. The current wording, "generic decorations that agree over every pasting arity", should name the invertible comparison context explicitly.

**Amendments to make.**
1. Change the status tag to "sketch; independent check 2026-12-22: fails at steps 3–4 as written; open, reduced to (G⁺)". Change "its only coherence input is (G)".
2. Add Amendments 1–2 of (a): the L definition of coTr_n as a decoration, and the transposed context defined by r3 §7 extended to m-factor heads.
3. Correct κ's type in step 1 (κ(q, ∂l); cylinder shape, not N₁ → N₂). In step 2, replace "at the identity strict image" and "κ's of h's inputs". Delete the generic σ_Q.
4. Replace step 4's invertibility argument by the collapse and (F1) argument in (d), conditional on σ preserving 𝔉-images.
5. Add the composition of comparisons (or route (ii)) needed for Lemma U4.3.
6. Weaken the B23 sentence to "B23 would follow from the repaired statement together with L-existence of (Dⁿ)° ⊗ Γ and of π, and the contravariant Morita lemma".

**In house, the horn route (2026-12-22, thread "Take over orphaned invertibility and colimit items") [sketch].** This concerns Q2(b) of the sent prompt `conjectures/outbox/gray-catt-base-fixing-decorations.md`. Let G(Γ)^inv be the context formed from the second decoration Cyl₂(Γ) by adding the first decoration's variables N₁(v, l) together with the comparison cells κ(v, l), marked invertible. These are added in context order. Each κ(v, l) has Leibniz-cylinder type, and N₁(v, l) is a free face of it.

*Semantically the route works for every Γ.* Each step attaches a free end and an invertible cylinder cell along a boundary that already exists. That is a cell attachment along a generating equifibration map, of the kind used in r2 Part X §5 and the raw cylinder functor R_L of E5 r5 App. E1. So it is a trivial cofibration of raw L-algebras.
- Hence A_{Cyl₂(Γ)} → A_{G(Γ)^inv} is a weak equivalence under A_Γ, and so, symmetrically, is A_{Cyl₁(Γ)} → A_{G(Γ)^inv}.
- This uses no coherence of Γ: every lift is in the target algebra, through the endpoint maps d₀ and d₁ being trivial fibrations.
- One step still needs a check: the marked syntax A_{G(Γ)^inv} must present the algebra with these invertible cells, meaning the `inv` marks with their (DES) inverse data must give FHM coinductive invertibility. E5 r5 gives this for its contexts; here it is not yet checked.

*What this does not give.* The zigzag gives the semantic Morita statement, Mod_{Δ₁}(A) ≃ Mod_{Δ₂}(A) under γ. But couni's soundness is already known from INIT's own levels (spec §6.3). What is open is the **syntactic** derivation of couni's premise: σ, τ and κ as substitutions. For that the zigzag has to be realised by syntactic transport. Concretely, N₁(v, l) := the transport of N₂(v, l) along κ⁻¹, with its cancellation fillers, as terms of L⁺ with (DES). This is Q2(b)'s Morita lemma for invertible-horn extensions, now with researchers. The in-house attempt continues with the transport terms over disks, where L⁺ relative coherence over pasting contexts (E5 r5, Conjecture 3.2) is available.

**Definition of coTr_n(Γ; c) in two-tier L for every finite Γ (2026-12-22, thread "Take over orphaned invertibility and colimit items") [definition; well-formedness proved below at argument level].** This carries out amendment 1 above. The pattern is spec §5.4.2's (cones over arbitrary contexts, P(coh_{Q,B}[γ]) := Π(Q, B)[Cone(γ)]), with prescribed-boundary FULL over pasting arities in place of RC. It is instance (I) of the sent prompt `conjectures/outbox/gray-catt-base-fixing-decorations.md`.

*Data.* Fix n and a fresh object variable c. Let 𝓛 be the basis of the parameter (λDⁿ)°, in a face-closed order. For a pasting context Q, coTr_n(Q; c) is the L-context with the following variables:
- Q, then c : ⋆;
- for each variable q of Q and each l ∈ 𝓛, in face order, a variable N(q, l).

The type of N(q, l) is a type whose 𝔉-image is the boundary of the generator of the canonical strong Steiner complex K_n(Q) (the odd dual of Dⁿ ⊗ (c ⋆ Q) relative to {c} ⊔ Q, R1 Part III). Its source and target are terms in the earlier variables.

These types exist and are fixed once:
- K_n(Q) is homwise strong Steiner with the canonical basis (R1 Parts III and VI).
- So, by induction along the face order, the earlier part of coTr_n(Q; c) is coherent (Theorem HSS).
- Hence the prescribed-boundary FULL step provides boundary terms with the canonical 𝔉-images. For globular Q these can be read off from spec §5.3.1 and §5.4.1.

Only the types for disks are used in what follows:
- **Types.** T_{m,l} := the type of N(top, l) in coTr_n(D^m; c), a type over coTr_n(D^m; c) minus N(top, l).
- **Heads.** For each L-head coh_{Q,B} (Q pasting) and each l ∈ 𝓛, H_{Q,B,l} is a term of coTr_n(Q; c), chosen by recursion on l and on the size of terms:
  - its type is T_{m,l} instantiated at the decorations already defined, where m = dim B + 1, for the classifying substitution of the cell coh_{Q,B}[id] and its boundary terms, and for H_{Q,B,∂l};
  - its 𝔉-image is the canonical cell l ⊗ coh_{Q,B}[id] of 𝔉(coTr_n(Q; c)).

  The term exists by prescribed-boundary FULL in coTr_n(Q; c), once the boundary already has the canonical image. That holds by induction, since the canonical faces are the θ check's, which is hom-local. The term is fixed once per (Q, B, l).

*Recursion on Γ.* For any finite L-context Γ, define the decoration 𝒟(t, l) of every term t of Γ and the context coTr_n(Γ; c) together, along Γ's context order:
- 𝒟(x, l) := N(x, l) for a variable x;
- 𝒟(coh_{Q,B}[δ], l) := H_{Q,B,l}[δ̂], where δ̂ : coTr_n(Q; c) → coTr_n(Γ; c) sends q ↦ δ(q), c ↦ c, and N(q, l′) ↦ 𝒟(δ(q), l′);
- for each variable v of Γ of dimension m, add N(v, l) : T_{m,l}[χ̂_v] for each l ∈ 𝓛 in face order. Here χ_v : D^m → Γ classifies v (top ↦ v, boundary ↦ the boundary terms of v), and χ̂_v is its decoration as above.

coTr_n(Γ; c) is Γ, c, and these N(v, l). **For pasting Γ it is literally the context coTr_n(Q; c) above,** because each variable's boundary is a variable there, so 𝒟 never calls a head.

*Well-formedness.* Every δ̂ and χ̂_v is a well-typed substitution, by simultaneous induction on Γ's order and on terms. The one identity needed is that decoration commutes with substitution:

𝒟(t[ρ], l) = 𝒟(t, l)[ρ̂] for every substitution ρ.

- For variables, this is the definition of ρ̂.
- For t = coh_{Q,B}[δ], both sides are H_{Q,B,l}[(δ ∘ ρ)^], because (δ ∘ ρ)^ = ρ̂ ∘ δ̂ by the inductive case on the δ(q).
- So N(q, l′)'s type in coTr_n(Q; c), which is T[χ̂_q], is carried by δ̂ to T[(δ ∘ χ_q)^] = T[χ̂_{δ(q)}]. That is the type of 𝒟(δ(q), l′):
  - when δ(q) is a variable, by the definition of N;
  - when δ(q) is a coherence, by the choice of H's type.
- The marks needed are those of two-tier L for heads over pasting arities: H is a term of coTr_n(Q; c) found by FULL there, so its heads are accepted in Q. Substitution preserves acceptance.

*Strict image.* η(coTr_n(Γ; c)) is the cotensor model: by structural induction, every N(v, l) and every 𝒟(t, l) has the canonical image, because every H does. So F(coTr_n(Γ; c)) presents the strict cocone transfor shape for every Γ. This is what couni's semantics reads.

*Relation to the other forms.*
- In P (plain CaTT), the same recursion with RC fillers gives spec §5.4.3's O(Tr_n(OΓ; c)). The two agree there up to RC, and literally on globular Γ when the same fillers are chosen.
- In L, different choices of the H differ by ELid comparisons in coTr_n(Q; c). This is the pasting-equivalence of the sent prompt. A base-fixing comparison of the resulting contexts over a non-pasting Γ is the open Q1 there, with the in-house sketch 'Base-fixing equivalence by cylinder lifting' above under check.
- Instance (II) (the transposed cocone context) is a decoration in the same sense, with heads from R3 §7.

*What is not claimed.* There is no coherence of coTr_n(Γ; c) for non-pasting Γ; R3's context refutes it. Only well-formedness, the strict image, and independence of the choices up to the base-fixing question are claimed.

**Base-fixing equivalence by cylinder lifting (2026-12-22, thread "Take over orphaned invertibility and colimit items") [sketch; independent check requested].** This is a candidate in-house answer to Q1 of the sent prompt `conjectures/outbox/gray-catt-base-fixing-decorations.md`, for every finite Γ. It goes through Q2(a) at pasting arities only. It never uses coherence of Γ or of 𝒞ᵢ(Γ). The idea is that σ is not chosen generically. It is built by lifting cylinders in the target syntax, which works in any L-algebra. Generic choices are needed only for the comparison cylinders of heads and types, and those live over pasting arities, where everything is coherent.

*Notation.*
- Yᵢ := P(𝒞ᵢ(Γ)) is the L⁺ syntax (with DES) of the i-th decoration. It is a raw L-model.
- R_L is E5 r5 §4's reversible-cylinder functor on raw L-models, with R_L(C)(a, b) = R_W(C(a, b)). Its endpoints d₀, d₁ are homwise globular trivial fibrations, and (d₀, d₁) is a homwise equifibration, **on every raw L-model**. Cylinders are taken in the R_W padding form (r5 App. B2 (1.1)): endpoints x, y, lower cylinder faces, and an invertible top γ : Pₙ(x) → Qₙ(y).
- All new cells of a sink extension lie in homs (a, X), so every cylinder below is a cylinder in a hom Yᵢ(a, X).

*Step 0 (the comparison context, with the comparisons as cylinders).* For a pasting Q, let G(Q) be Q, X, both decorations of Q, and, for each variable q and basis cell l, a variable κ(q, l). Its type is the R_W cylinder type from N₁(q, l) to N₂(q, l), whose lower faces are:
- κ(q, ∂l);
- the type comparison K^T_{m,l}, a cylinder from the face terms T¹_{m,l}[…] of N₁ to the face terms T²_{m,l}[…] of N₂.

K^T is itself a term over G(D^m)^inv, chosen in Step 1. The recursion is well-founded in m. G(Q)^inv marks every κ `inv`. For pasting Q, G(Q) is homwise strong Steiner (prompt item 2, the (G) check). In the strict model, padded and Gray-cylinder forms agree, so this is the same G(Q) up to the generic comparison of padding formulas, which is a hom-internal native coherence over the cylinder classifier V_i of r5 (4.1).

*Step 1 ((G⁺) at pasting Q): P(G(Q)^inv) → S_c is a homwise globular trivial fibration*, where S_c is the strict model with κ collapsed. (S_c is 𝔉(Cyl₂(Q)), with N₁ sent to N₂ through θ.) The proof is r5 §§6–8 verbatim, with X = A_{G(Q)} and S = S_c, once X → S_c is an L-local equivalence (r5 (5.1)). That replaces r5's (2.5). The local equivalence holds for three reasons:
- A_{Cyl₂(Q)} → X is an L-local equivalence. For a local Y, maps X → Y that send κ to invertible cells are maps from A_{Cyl₂(Q)} together with fillers of invertible horns. The space of such fillers is a fibre of d₁ : R_L(Y) → Y restricted to prescribed lower faces, which is contractible because d₁ is a globular trivial fibration.
- A_{Cyl₂(Q)} → S_c is weak by Theorem HSS (Cyl₂(Q) is homwise strong Steiner, R1 Part III).
- 2-out-of-3 for L-local equivalences.

In §8, the marked ambient one-cells are loops at Γ's objects, as in r5: no κ is an ambient one-cell, because X and Γ's objects are shared. Consequences:
- **ELid and FULL relative to S_c in every dimension, with prescribed boundaries.**
- Over each disk and each head arity, choose K^T_{m,l} and K^H_{Q,B,l}. These are cylinders, from T¹/H₁ applied to the N₁ data to T²/H₂ applied to the N₂ data, with prescribed lower faces. Each top cell has identity S_c-image, so it is marked and invertible. The two sides have equal S_c-image by θ for instances (I) and (II); for general decorations, this equality is the pasting-equivalence hypothesis.
- The prompt's Q2(a) asks for this in general; here it is at argument level, on the inputs listed below.

*Step 2 (σ for every Γ, by lifting in Y₂).* By induction along Γ's context order and the face order on l, define:
- a substitution σ on the N₁(v, l), with values in Y₂;
- for every variable or term t of Γ, a cylinder c(t, l) in Y₂ from σ(𝒟₁(t, l)) to 𝒟₂(t, l).

The cases:
- *Terms.* c(coh_{Q,B}[δ], l) := K^H_{Q,B,l} transported along the map P(G(Q)^inv) → Y₂ that sends
  - Q to δ,
  - N₁ to σ𝒟₁δ,
  - N₂ to 𝒟₂δ,
  - κ to the tops of c(δ).

  On the raw part this map is a substitution. It extends to the DES fields by exact package lifting in Y₂, because the images of marked terms are invertible. This is because P_pos(G(Q)^inv) is the L-localization of A_{G(Q)} at κ (r5 §6), and the raw map sends κ to invertible cells. The endpoints are d₀ = H₁[δ, σ𝒟₁δ] = σ𝒟₁(coh[δ]) and d₁ = 𝒟₂(coh[δ]), literally.
- *Variables.* For v of dimension m, the lower faces are c(v, ∂l) together with K^T_{m,l} transported along (v, ∂v, σ𝒟₁∂v, 𝒟₂∂v, c(∂v)). By induction these are cylinders of R_L(Y₂)(a, X) whose d₁ is the boundary of N₂(v, l). Lift through d₁ : R_L(Y₂)(a, X) → Y₂(a, X), a globular trivial fibration, at the cell N₂(v, l) with these prescribed lower faces. Set σ(N₁(v, l)) := d₀ of the lift, and c(v, l) := the lift.
- The boundary of d₀ is the d₀ of the lower faces, which is T¹[v, ∂v, σ𝒟₁∂v]. So σ(N₁(v, l)) has the type σ(T¹[…]), and **σ is a well-typed substitution 𝒞₁(Γ) → Y₂ that is literally the identity on Γ and X.**

τ is built the same way, lifting through d₀ in Y₁.

*Step 3 (comparisons).* In Y₁, τ(c₂(v, l)) is a cylinder from τσN₁(v, l) to τN₂(v, l), and c₁(v, l) is a cylinder from τN₂(v, l) to N₁(v, l). Their composite is an invertible cylinder from τσ to id, relative to Γ and X. σ applied to τ is handled symmetrically. Composites of reversible cylinders exist by lifting against the joint endpoint equifibration (d₀, d₁), applied to a cylinder between cylinders, as in r5 App. B1–B2. So σ, τ form a **base-fixing equivalence**, with cylinder-shaped comparisons.

*Conclusion, if the check passes.* Q1 holds for every finite Γ and every pair of decoration systems whose comparison cylinders K^T, K^H exist over pasting arities. Instances (I) and (II) have them for every n, by Step 1. The consequences:
- couni's coTr_n premise is derived syntax in two-tier L for **every** Γ, given the definition of coTr_n as a decoration (the earlier amendment 1);
- B23's L reading holds for every Γ, via the odd dual.

*Inputs.* Theorem HSS; r5 §§4–8 (R_L on every raw L-model, the L-local package resolution, the destructor tower) and App. B1–B2; FHM exact package lifting; r2 Part II rigidity (used only to see that lifted tops have identity strict image); θ for instances (I) and (II).

*Points the check should test.*
1. The L-local equivalence in Step 1, which is the contractibility of invertible-horn fillers stated through d₁.
2. That R_W padding cylinders can serve as the κ types, which needs the comparison with the Leibniz/Gray cylinder form, generically over V_i.
3. That the images of marked terms are invertible under the Step 2 maps (localization argument), and that algebra maps out of P(G(Q)^inv) may be used in place of kernel substitutions.
4. Composition of reversible cylinders in Step 3.
5. That §8's tower applies to G(Q)^inv with S = S_c.

*Why this does not contradict the round-3 counterexample.* Strict images play no role in Step 2: σ(N₁(v, l)) is lifted against N₂(v, l) itself, through cylinders whose lower faces come from the same terms of Γ. This is prompt item 4's requirement, that both decorations decorate the same terms. The earlier failure of Proposition U4.6-rel at steps 3–4 came from building σ on top entries generically in G(Q), where κ is directed. Here the top entries are never chosen generically.

**Lemma U4.5 also settles S23's higher levels.** With Δ = Δ_Γ (B = ⊤), the n-cells of Diag(Γ, C) are Γ ⊗ Dⁿ relative to Γ ⊗ ∂Dⁿ, entry index first, which is chapter 7's description of LIFT_n's premises (spec §7.2, cylinders Γ ⊗ Dᵏ). So LIFT_n is INIT's derived level n for μ(Δ_Γ), for every n, at argument level.

**Finding: chapter 6's lax cotensor is indexed by Θ°.** A cone over the constant diagram at c on Θ with apex W has p_f : p_y ⇒ p_x ∗₀ 1_c ≅ p_x for f : x → y, and p_α : p_g ⇛ p_f for α : f ⇒ g (spec §5.4.1 with the diagram constant). So every direction is reversed: lim_Θ(const c) represents W ↦ Hom(W ⊗ Θ°, c), where ° is the total dual. Hence lim_Θ(const c) ≃ c/⟦Θ°⟧, not c/⟦Θ⟧, and its elements are Θ°-diagrams. For globes, (Dⁿ)° ≅ Dⁿ with source and target swapped at every level, so INIT's levels are unaffected once the ends are named. For a general pasting shape the two differ (D¹ ∨ D² against D² ∨ D¹). Fix (spec §6.5, §6.6): define [⟦Θ⟧, C] := lim_{Θ°}(const C). Θ° is again a pasting context.

**Corollary U4.2 (S23) [by definition].** Define ⟦Γ⟧ := μ(X, Γ placed in 𝒦(⊤, X)). The context is positive: each object variable becomes an element ⊤ → X, each cell a cell between composites with target X. FREE, GEN and LIFT_0 are INIT-form and INIT-J1. LIFT_1 at strong cells is INIT-J2, and at lax cells it is INIT's derived level through [⟦D¹⟧, C]. So S23's question, whether every free object is an INIT instance, is answered yes by taking this as the definition. The comparison with chapter 7's computad reading uses Hom(⊤, C) ≃ C (spec §6.6).

**Lemma U4.3 (Morita) [proved].** Let Δ, Δ′ be positive in X, and suppose there are context morphisms F : Δ → Δ′ and G : Δ′ → Δ over X whose composites are related to the identities by invertible cells, naturally in the carrier. Then μΔ ≃ μΔ′.

*Proof.* Precomposition with F and G gives an equivalence between the model ω-categories Mod_Δ(A) and Mod_{Δ′}(A), natural in A. Both initial models represent their model functors (INIT-J1, J2 and the derived levels). Representing objects of equivalent functors are equivalent (Yoneda). ∎

**Consequence for §7.4 [reduction].** "⟦Γ⟧ ≃ laxcolim_Γ(const ⊤)" is open from dimension 3 (B6, B20, B21), including higher cocone morphisms. Under U4 both sides are INIT instances: μ(Γ placed in 𝒦(⊤, X)) and μ(Cocone(Γ; X)[const ⊤]). A lax cocone over the constant point has legs q_x : ⊤ → X and cells q_f : q_x → 1_⊤ ∗ q_y, so the two contexts agree up to unitors. By Lemma U4.3 the theorem reduces to a context equivalence whose cells are unitor coherences. RC (§5.1) supplies those in every dimension. The higher cocone morphisms disappear: they are INIT's derived levels on both sides.

### 5.4 What U4 does not cover

- **DESC** is about families p : E → X, not about a represented object. It states its gluing and uniqueness by the same filler pattern, but over a category of fibrations, which is not an object of the theory. It stays a rule (F12 shows it is independent of INIT).
- **GB-shape** identified two kinds of context entries, a probe and a diagram of its shape. *Retired 2026-12-14:* chapter 8 now has one sort (`design-decisions.md` §10), so there is nothing to bridge.
- **L-×** becomes a locality statement (§4.2 item 4), not a representability.

### 5.5 Could limits be the one schema, with initial objects a special case? (Anthony, 2026-12-14)

*Thread "Decide colimit and free-object primitives" (T3).* The question: make (∞,∞)-limits (lax, weighted) the one universal construction, so that initial objects, colimits and free objects are special cases rather than INIT being a separate primitive.

**Which limit an initial object is.** An initial object is not the limit of the empty diagram (that is the terminal object ⊤). It is the colimit of the empty diagram, or equivalently the **limit of the identity diagram** (Freyd): in a category M with lim(id_M), that limit is initial. For INIT the relevant M is Mod_Δ, the models of Δ with strong morphisms, and the limit form is μΔ := lim of the forgetful diagram U : Mod_Δ → 𝒦 (the impredicative reading ∀Δ. X of spec §9.3, with strong naturality).

**Proposition U4.4 [proved here, sketch].**
- (a) For arbitrary Δ, lim U is strictly weaker than an initial model. Take Δ = (X, t : ⊤ → ⊤ ⊔ ⊤). X does not occur in t, so Mod_Δ ≃ 𝒦 ⊔ 𝒦 and U is the codiagonal. Then lim U = lim(id_𝒦) × lim(id_𝒦) = ∅ × ∅ = ∅ exists, but Mod_Δ has two components and no initial object.
- (b) For Δ positive in X (spec §9.3), lim U, if it exists, carries a model structure and is initial, and conversely μΔ with its legs rec_σ is lim U. *Argument.* Structure: for an operation o : S(X) → T(X), define o on L := lim U by its legs, S(L) → S(A) → T(A) at each model (A, σ), followed by T applied to the limit legs. S is covariant (sources may use any covariant operation) and T preserves limits (the target condition), so T(L) = lim T(A) and the legs assemble; naturality along strong model morphisms comes from theirs. Cell variables transfer the same way. Initiality is Freyd's argument: the leg π_L : L → L at L itself is a model morphism with π_A ∘ π_L ≅ π_A for every model, so π_L ≅ 1_L by uniqueness of factorization through the limit; then for any model morphism h : L → A, h ≅ h ∘ π_L ≅ π_A by naturality of the cone along h. Higher levels go through cotensors on both sides. Conversely a limit of a diagram with an initial object is its value there. ∎

So the target condition of positivity is exactly what makes the limit form correct. On positive contexts the two forms are interderivable, and they are two presentations of one rule.

**Comparing the two presentations.**

| | INIT form (maps out) | limit form (maps in) |
|---|---|---|
| introduction | μΔ, generic model η (INIT-form) | lim U, legs π_σ for each model σ (one leg head per model, like `ucone`) |
| universal property | J1: one model σ gives rec_σ; J2: two model morphisms out of μΔ are equal | factorization: a cone, i.e. a family W → A **natural in every strong model morphism**, factors uniquely through lim U |
| premise of the universal property | one model σ : Δ[A/X] (a substitution) | a family indexed by a generic model (A, σ), with naturality cells along every model morphism and their coherences at every level |
| ℕ = μ(X, z, s) | recursion from (A, a, f); uniqueness from J2 | a cone is a family W → A for every model (A, a, f), natural in model morphisms; z and s on lim U are derived (Proposition U4.4 (b)) |
| Δ = (X, t : ⊤ → ⊤ ⊔ ⊤) | rejected by positivity | must also be rejected: otherwise the rule gives ∅, a wrong answer (U4.4 (a)) |
| universes, definitional equalities | none | none (the generic model is a bound variable, as in INIT) |
| what the kernel must supply | nothing beyond substitution | naturality of an arbitrary kernel term in a bound model, along model morphisms, coherently at every level |

The last row is the deciding difference. A cone premise is a term t(A, σ) over the generic model together with its naturality along every strong model morphism h, and their coherences. The kernel has a construction for the naturality of a term in its context variables only for coherences (chapter 5, §5.2, through RC). It has none for terms built from object formers (lim, INIT, GB-cuts) or for terms over a bound object. So either the user supplies the whole coherent family, which is infinite data for a finite rule, or the kernel needs a new parametricity principle, which is a new kind of rule. The INIT form needs neither, because its premise is a single model. *Update 2026-12-14:* the parametricity principle is now under study as ledger S46 (`parametricity.md`). Directed (cylinder) naturality cannot supply the premise: a subterm that uses X through [X, X] blocks it. Relational naturality over spans of models can, at level 1, through Reynolds' arrow for the internal homs (its graph lemma gives h ∘ t⁻ ≅ t⁺ along strong model morphisms). The coherence at every level is open (S46(b)). If S46 closes, the limit form becomes a second *usable* presentation, and the comparison above should be redone with it.

**Can a finitely indexed limit do it?** Every limit rule of chapter 6 is indexed by a finite context Γ. Initial models are not limits or colimits indexed by finite contexts: INIT is not derivable from finite limits, finite colimits and DESC (researcher answer verified 2026-11-22, `conjectures/answered/universe-free-initial-models-r2-2026-11-22.md`; spec §9.3). The index Mod_Δ is large, and the only finite syntax that names it is Δ with X bound. That is INIT's binding form (spec §0.2), not a universe: no object classifies models.

**What the uniform view does buy.** The common pattern is a representability statement over a finite context with one distinguished object, which is U4 (§5.2):
- **Contravariant instance (REP):** maps *into* the universal object are Δ-data. lim_Γ[γ] is REP over Cone(Γ; X)[γ]. ⊤, ×, pullbacks, commas, homs and cotensors are its instances (chapter 6), and weighted limits are lim over a display (spec §6.4).
- **Covariant instance (INIT):** maps *out of* the universal object are Δ-data, with Δ positive in X. colim_Γ[γ] is INIT over Cocone(Γ; X)[γ] once Proposition U4.1 holds at every level (ledger S37(e)), and ⟦Γ⟧ is INIT over Δ_Γ (Corollary U4.2, adopted in the Agda binder kernel).
- By U4.4 (b), every covariant instance is *also* a limit in the large sense, lim U over its models. So the statement "every universal construction is a limit" is true semantically. The kernel states the covariant ones in the maps-out form because that form needs no parametricity.

Why colimits do not come from limits by duality of derivations: under L, full duality reverses the interchanger (spec §6.3). colim in 𝒦 is lim in 𝒦^{op₁}, which has the other Gray orientation. The design handles this at the level of shapes: Cocone(Γ; c) = O(Cone(OΓ; c)) and coTr_k = O(Tr_k(O–)) (spec §5.4.3). With U4.1 the separate colimit rule disappears anyway, as an INIT instance.

**Conclusion (by the evidence).** Initial objects are limits (of the identity of the model category), and on positive contexts the limit form and INIT are interderivable (U4.4). As a kernel rule the maps-out form is the one to state, because the limit form's premise is a coherent natural family over all models, which needs a parametricity principle the kernel lacks. The uniform schema the kernel can actually have is U4 with two variances: lim as REP, and INIT, colim and ⟦Γ⟧ as covariant instances. That last step is S37(e), which this thread owns.

**Redone 2026-12-15 after S46 (ledger S52, `binder-representability.md`).** The conclusion above is superseded. The limit form can be the primitive, as one schema BREP (representability with a binder; chapter 6's REP is its instance with an empty bound part). The reason given above, that the limit form's premise needs a parametricity principle, applies only to *deriving* the limit form from INIT (Proposition B.3, which uses S46). In the other direction, BREP with its cone rule derives INIT-form, J1 and J2 by Freyd's argument in syntax, with no parametricity (Proposition B.1, proved; Agda `CaTTExp.HIT.LimFormInit`). The cone rule is the part the table above calls "naturality cells along every model morphism". It is one finite rule, the legs-form-a-cone part every limit has, not a family the user supplies. Without it J2 fails (B.2, the System F term model). The suspected circularity (the span translation is derived from INIT) does not arise: the translation is used only in B.3, and over a BREP kernel its clauses for BREP's own heads use only BREP and the cone rule (B.4, sketch). Decision by the evidence: the kernel states BREP (`binder-representability.md` §5–6; spec §9.3 "One schema: BREP").

**(∞,∞) versus (∞,ω).** The semantics in the notes is Cat_(∞,ω) in Campion's inductive and coinductively complete models (spec §9.6). "(∞,∞)" usually names the coinductive completion. Nothing above depends on the choice. INIT's soundness proof works in any presentable carrier category, which covers both.

## 6. U5. Naming cells that are not forced

Three parts of the kernel name a cell of a decision device:
- (coh) with the forced lift (D): a head names a cell only when its type has a single filler after loop removal (spec §2.2);
- the fallback (E): forced heads, plus a head for each native letter of V, named by its tag (`design-decisions.md` §5.8);
- dcoh_S (spec §9.8): a cell between parallel lax-functor images, named by its support S, a set of simplices of the nerve. In O₃ there are two distinct 2-cells f₀₁ ; f₁₂ ; f₂₃ ⇒ f₀₃, so this type has two fillers, and dcoh_S names both.

These are one principle: **a head is a context, a type and an intrinsic name, and the name is empty exactly when the filler is forced.** The name must be determined by the free model, not by an enumeration. A native letter's tag is such a name. So is a support in a loop-free Steiner complex, where a cell is determined by its support. (C) in `design-decisions.md` §5.3 (the lift as part of the term) is rejected because a path of letters is not intrinsic. Neither a tag nor a support is a path.

**Finding [for S11].** The kernel already contains an (E)-style rule, dcoh_S: it names a filler that is not forced by an intrinsic name, its support. So (E) would not be a new kind of rule. It is **not** an inhabitation loss for (D): both O₃ fillers of f₀₁ ; f₁₂ ; f₂₃ ⇒ f₀₃ are composites of two single-simplex cells (through f₀₂ or through f₁₃), each with a unique filler, so the type stays inhabited without naming either composite as a primitive. Also, dcoh_S lives on lax-functor images in the ambient category, not on heads over F_{V+S}. So it is a precedent for the form of (E), not evidence on S11's open question (i′), which stays open with B's boundary (the smaller bridge b) as the first test. (Corrected 2026-11-25 after review by S11's owner; an earlier draft claimed an inhabitation loss.) If (E) is adopted for V + S, dcoh_S and the letter heads should be stated as one rule. The decision stays with S11's owner.

## 7. Context classes

The kernel checks four classes of contexts: pasting contexts (⊢ps), positive contexts (INIT), the sort discipline of chapter 8, and, above the kernel, ⊢hpol. Under U4 the second and third are both the variance check of the representability schema: INIT asks X to be covariant, REP asks it to be contravariant, and chapter 8's sort discipline is the same check for multimap entries. ⊢ps and ⊢hpol are about something else, which free objects are combinatorially describable, and stay as they are.

## 8. Open items and owners

| Item | What | Owner |
|---|---|---|
| S37(a) | **Settled for the kernel 2026-12-14** (T1M, `design-decisions.md` §6, after the verified r2 answer): exact at 𝔉, clause list + (INN-fac_χ) + (COH-cert) in V + S; open: decidability in V + S (`outbox/free-model-invertibility-r3.md`, in house continues). History: Conjecture U1.3 is **refuted** over all admissible E (2026-11-29, `conjectures/answered/free-model-invertibility-2026-11-27.md`). Proved through dimension 3 in house (Proposition U1.4, 2026-11-29: letterwise, the same in all five theories, decided by an ℕ-valued weight; one input marked, the degree-3 letter inventory). Open: U1.3′ from dimension 4, the same for the five fixed theories V + S and 𝔉. Outbox `conjectures/outbox/free-model-invertibility-r2.md` (ready to send); in-house attempt continues (first step: the 2-dimensional pasting diagrams in V, where the letters are known) | this thread |
| S37(b) | **Done 2026-12-14** (thread "Settle the uniform-L mark judgment", = S38): spec §2.3 one (coh) rule over F(Δ, μ_Δ^eq), spec ch. 3 one (COH) judgment with clauses. Was: Spec: restate chapter 3's propagation rules as clauses of (COH), and §3.6/(COH-ord) as U2. Unblocked: PR #627 (S36) merged 2026-11-25 | this thread |
| S37(c) | **Coherence clauses done 2026-12-14** (`Gray/MarksClauses`, `Uniform/MarksRepairedClauses`, `PosFormula`; remainder in the ledger). Was: Agda: re-express the separate mark encodings (`Gray/Marks`, `Uniform/MarksRepaired`, `Uniform/SplitMarks`) as clause lists over `FreeModelMark`, so that one substitution proof covers them; then honesty review | this thread |
| S37(d) | (PW) is the single input for S36(a) and S36(b) (Proposition U3.2) | MKL (S36), notified |
| S37(e) | U4: REP soundness, Proposition U4.1 at level n, the §7.4 reduction. **Level n done at argument level (2026-12-14, Lemma U4.5)**: cotensor transposition, orientation checked against coTr₁ by the Leibniz formula. Decision: colim := μ(Cocone(Γ; X)[γ]) (`design-decisions.md` §7). Remainder S37(e′): the syntactic context equivalence coTr_n(Γ; c)[γ] ≃ transposed cocone context by RC, for every Γ (B23-type). Lemma U4.6 settles it in P only; in L it is open (independent check 2026-12-14, §5.3), reduced to Conjecture U4.6-L, answered partially 2026-12-14 (`conjectures/answered/gray-catt-relative-coherence-steiner-2026-12-14.md`; mixed contexts open) | "Decide colimit and free-object primitives" (T3); (e′) in L and unitality of the transposed context: "Review Lemma U4.6 context equivalence" |
| S37(f) | dcoh_S as an (E)-style rule: precedent for (E)-style intrinsic naming; not an inhabitation loss for (D), since both O₃ fillers are composites of forced cells; (i′) stays open | S11 owner ("Settle the designated-lift choice"), notified |
| S37(g) | U4 for the Agda binder kernel: lim, colim and ⟦Γ⟧ as INIT/REP instances instead of separate head families (relevant to S26g, S26k, S26m) | COLIM, evaluated 2026-11-25 (PR #630): ⟦Γ⟧ := μ(Δ_Γ) adopted, colim as μ(Cocone) held until S37(e), lim unchanged; 2026-12-14 (T3): colim adopted as μ(Cocone) in the spec, Agda binder kernel follows (S26g) |

## 9. Sources

- Spec chapters 1–9; `invertibility-markings.md` §2; `uniform-marks.md` §8; `marking-alternatives.md` §§3, 9–10; `mark-schemes.md` §4; `design-decisions.md` §5; `universe-free-principles.md` §4; `object-marks.md` (PR #627).
- Researcher answers: `invertibility-in-directed-interchange-2026-11-21.md` and `-r2-2026-11-25.md`; `invertibility-certificates-r3-2026-11-23.md`; `forced-lift-generation-2026-11-25.md`.
- Benjamin–Markakis, *Invertible cells in ω-categories*, arXiv 2406.12127 (Prop. 16, Thm 33).
- Campion, arXiv 2311.00205 (Gray tensor on Cat_n, used for L-×).
- Adámek–Rosický, *Locally presentable and accessible categories* (orthogonality classes of maps between presentable objects are reflective, accessible, and closed under limits and filtered colimits).
