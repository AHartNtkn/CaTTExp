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
- *Both model functors are hom-local.* In any strict Gray-enriched A, a model of Tr_n(Γ; c) is an n-cell of that pullback, transfor index first. This is how Tr_n is built, as the iterated relative cylinder, with no limit in A. A model of the transposed cocone context is the same kind of pullback of ⟦Dᵏ ⊗ Dⁿ, A(γx, c)⟧, entry index first, with Leibniz boundaries whiskered through A's composition. coTr_n = O(Tr_n(O–)), and the odd dual O is a functor on strict Gray-enriched categories reversing ⊗ (AM Prop. A.20–A.22). So the generator-wise swap ⟦Dⁿ ⊗ Dᵏ, H⟧ ≅ ⟦Dᵏ ⊗ Dⁿ, H^O⟧ is a candidate natural bijection Mod_{coTr_n}(A) ≅ Mod_{transposed}(A). It is one formula in every A. What must be checked is that it commutes with the boundary maps S_j.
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
  2. **The strong Steiner tensor comparison is proved in r5 only for free pasting inputs** (Appendix D4: "only about free pasting inputs"). The induction needs it for inputs that are strict homs ν(K_i) with K_i strong Steiner. The extension: replace each ν(K_i) by the finite Q-computad C_i on its strong Steiner basis, which is weak by Q-SSC. Each C_i is a cell complex of globes, so by (3.1) E′(C₁, …, C_r) is the iterated homotopy colimit of E′ on globes, which is ν(D^{k₁} ⊗ … ⊗ D^{k_r}) by the pasting case. On the strict side, ν(K₁ ⊗ … ⊗ K_r) ≅ ν(K₁) ⊗ … ⊗ ν(K_r) (AM Thm. A.15) is the strict colimit of the same atom attachments. These are homotopy pushouts by Campion's pasting theorem (arXiv 2311.00200) and the strong Steiner Gray tensor comparison (Campion arXiv 2311.00205, Ex. 3.2, Cor. 3.5; Chanavat arXiv 2603.22242, Thm 3.29), carried to Q-algebras by the unary Quillen equivalences (r5 Appendix A2 Part C §6). r2 Part VIII uses the same inputs. This step is not in the sketch and is not trivial, but it uses only cited results.
  3. **Declared a → b generators attach along actual raw terms.** The comparison is r2 Part XV's mechanism. The crossing part is a face-closed based strong Steiner subcomplex of the word basis: a word through an intermediate vertex has only such words in its boundary. Its finite Q-computad A₀ receives a weak map r from the raw crossing part, by cofibrancy and the fibration property. The actual attaching terms are pushed through r, cofibrant gluing keeps the map weak, and Q-SSC applies to the resulting finite Q-computad on the whole word basis. That needs every declared generator's complete actual face table to equal its Steiner atom table, which is exactly what r2 Part V's homwise test certifies. "Single-hom CaTT attachment, where SSC gives the comparison" is this argument compressed.
- *Q3 for every pasting base, and coTr_n.* R1 Part III gives finite strong Steiner presentations of every hom of the canonical cocone and relative-cylinder Gray models, for every Γ = ΣΘ₁ ∨ … ∨ ΣΘ_m and every n. These are the free Gray homs' word bases, so with the previous point Q3 holds for every pasting Γ. R1 Part III §7's caveat applies: an actual L-context is covered when its declared boundary terms evaluate to the canonical faces, mixed corrections included. For the transposed context and coTr_n this is the θ check above, which is hom-local and uses no hypothesis on the number of suspensions. So **couni's coTr_n premise is derived syntax over INIT in two-tier L for every pasting Γ and every n** [argument level], and V + S still needs `ord` on c.
- *What it rests on.* E5 r5 §3, whose all-arity step and sliced statement its verification marks for independent review, and the extension in point 2. *(Update 2026-12-15: that independent review passed with no gap, covering the all-arity step and the sliced statement; see the "Independent review" section of `conjectures/answered/gray-catt-invertible-mixed-cells-r5-2026-12-15.md`. The extension in point 2 is not covered by it.)* The strict-quotient form of Q1, R1 Part II's 17-variable context, stays open, as the sketch says.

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
