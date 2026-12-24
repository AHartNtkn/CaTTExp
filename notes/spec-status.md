# Status and sources of the spec chapters

*Moved out of the chapters on 2026-12-23, so that they state only the system. For each section: what is proved, checked or argued, by whom it was read, what is open (ledger ids are in `open-issues.md`), and the notes it comes from. The labels are explained below. Section numbers are those of the chapters. The chapters as they were before are `git show 8bd203c1:spec/<file>`. When a rule changes, its entry here is updated in the same PR.*

| Label | Meaning |
|---|---|
| **Agda-checked** | Stated and proved in `archive/agda/src/` under `--safe` with no postulates. The module is named. |
| **proved** | Proved on paper in a note, or a verified researcher answer, but not machine-checked. |
| **paper only** | Stated in a note, with an argument that is a sketch or with a step still open. The open step has a ledger ID. |
| **stated here** | The notes support the rule but do not state it in this form. The spec's formulation is new, and its agreement with the notes is a ledger item. |
| **open** | Not settled. Ledger ID given. |

## Chapter 0. Principles

### 0.1 What the system is about

*Source:* `notes/pseudo-vs-gray.md` §0, §2.1–2.2; `notes/conventions.md` §4; ledger S32 (no mechanism for choosing a class of models).

### 0.2 No universe yet

*Source:* project standard 5, as changed on 2026-12-23: a universe is a research goal, S139. Until then the standard was "no universes, ever", and `notes/pseudo-vs-gray.md` §4.7 records the reasons given for it.

**Rocq status.** The S139 branch checks literal generation and mere-closure
declarations in the ordinary kernel table. The external slot reader has
a declarative specification, and Rocq proves both directions of its
correctness. The representation morphism context and the relative image
conclusion have structural typing proofs. Covers pull back over a
groupoid, monic maps pull back and compose, and the relative image
comparison has inverse maps over a groupoid base. A monic map into a
groupoid gives both groupoid witnesses on its source.
Membership descends for declared representation projections given the
typed covering comparison triangle. Constructing that comparison from
reindexed presentations, closed monic detection, and dependent
local-presentation elimination remain open in Rocq.
[Rocq formalization status](../rocq/README.md)


### 0.3 Universal properties are witnessed by cells

*Source:* project standard 5; `notes/archive/design-decisions.md` §1.1 (laws of T are never definitional); ledger S6, S19 (surface conveniences).

### 0.4 Lax by default, the most general version first

*Source:* project standard 4; `notes/pseudo-vs-gray.md` §2.5, §3; `notes/design-decisions.md` §17; `notes/archive/kernel-uniform-vs-two-tier.md` (uniform L does not match the intended model, so two-tier L is the kernel).

### 0.5 The kernel and the surface are kept apart

*Source:* `notes/trust-policy.md` (the checker re-checks producer output, with sharing; proofs about producers are confidence, not trust; ledger S62); `notes/surface-conservativity.md` §4.4, §5 (which strictifications would be conservative); `notes/surface-decisions.md` §11 (kernel and surface kept apart; Q0.3 open; ledger S6, S19).

### 0.6 Decidability of checking

*Source:* `notes/design-decisions.md` §0, §2.7; for uniform L, `notes/archive/design-decisions.md` §1.5, §1.7.

### 0.7 When a rule belongs in the kernel

*Source:* this section was written by Claude on 2026-12-23, as an account of its own mistakes in judging additions to the kernel, when Anthony asked what had gone wrong. The items under review by this standard are listed in `notes/ad-hoc-primitives.md`.

## Chapter 1. Core syntax

### 1.1 Raw syntax

**Status.** Agda-checked: raw syntax and substitution, `CaTTExp.Syntax` (de Bruijn levels, so extending a context never renames); with binders, `CaTTExp.Binder.Syntax` (locally nameless) and `CaTTExp.Binder.Subst`. The Agda development has an earlier form of the rule of §9.3, one former ∀Δ.Φ for a cone Φ over a bound signature Δ (chapter 9, §9.3, "The binder of older notes"). Below it is called BREP. It is an instance of the generic binder interface, `CaTTExp.Binder.Brep` (∀ and π for every diagram Θ, Λ at dimension 0 for every Θ; for the one-object diagram also Λ on cells, β, η and the cone rule), with comparison cells at general diagrams of dimension ≤ 1, the inverse laws and the coherence clauses (C1)–(C3) at the one-object diagram in `CaTTExp.Binder.BrepCoh`. INIT's formers (`CaTTExp.Binder.Init`, with laws in `InitLaws`) and the limit operation symbols (`CaTTExp.Binder.LimHeads`) translate into BREP terms with their stated types, checked on examples (`Binder/BrepInit`, `BrepInitExamples`, `BrepInitCohExamples`, `Binder/BrepLim`). Open (ledger S52(b1), (b2′), (b3), (b5′)): BinderLaws (substitution stability) for BREP's interfaces, cones over diagrams of dimension ≥ 2, uni_y, and the clauses (C1)–(C4) at a general diagram. Displayed boundaries in Rocq: a former's rule is computed from its name and index without typing (`rule_of`, `rocq/Kernel`), so every type that a rule mentions is in the index or the arity. Certificate rows display their types too (`Kernel/Certificates.v`: inv-intro rows carry the subject's type, which fixes those of s, s′, l and r; conjugation rows carry the type of t and t′ and the direction of θ). These rows and the tree-shaped `Ev` of `Kernel/Evidence.v` belong to the former kernel with marks (ledger S101). The positivity check covers the fragment whose sources are X or X-free and whose targets are X or ⊤ (the other targets of §9.3: ledger S77(q)). **Source:** `notes/archive/agda-sketch-findings.md` "What is formalized"; `notes/binder-representability.md` §1–2.

### 1.2 Judgments / Rules for contexts, types, terms and substitutions

**Status.** For constants: Agda-checked, `CaTTExp.TypingWith` (parameterised in 𝕊 and in the side condition). For operation symbols with a non-empty arity: Agda-checked in the kernel with binders, where an operation symbol is a binder with empty telescope and closed data and its binder rule is (op) (`CaTTExp.Binder.HonestHeads`; families given by arities and types, `CaTTExp.Binder.HeadSpec`; lim_Γ and the universal cone, `CaTTExp.Binder.LimHeads`; ledger S27b). uni^w and uni^y are operation symbols too, generic over the horn shape (`CaTTExp.Binder.UniHeads`), instantiated for the horns built so far, the arrow with n ≤ 1 (S27 (e)). The checker `CaTTExp.CheckWith` is certified (every success returns a derivation) and complete (`CaTTExp.Completeness`), so all five judgments are decidable, given that equality of constants is decidable and `valid?` is complete. **Source:** `notes/archive/agda-sketch-findings.md`; ledger A1, A2 (closed).

### 1.3 Pasting contexts

**Status.** Agda-checked: the judgments `CaTTExp.Pasting`; tree construction `CaTTExp.PastingTrees` (`psOf`); deterministic decision `CaTTExp.PastingCheck`. **Source:** `notes/archive/agda-sketch-findings.md`; Finster–Mimram, *A type-theoretical definition of weak ω-categories* (LICS 2017).

### 1.4 The coherence rule

**Status.** Agda-checked for every decidable SC: `CaTTExp.TypingWith` (the rule), `CaTTExp.Typing` (the CaTT instance), `CaTTExp.Gray.Typing` (the L instance, chapter 2). Operation-free types in the kernel with binders (S69): `CaTTExp.Binder.Typing` (`cattSide` = `headFree` ∧ the variable check), with the defect and the repair machine-checked in `CaTTExp.Binder.CohHeadFree` (under the variable check alone the certified checker derives π₁ ⇒ π₂ above; under `cattSide` the term has no derivation at any type; every typable coherence has a operation-free context and type; on operation-free data the two checks agree), and for a constant with an open type in `CaTTExp.Binder.CohHeadFreeOpen` (S70). L's side condition on binder syntax, `Gray/DesSide.graySideD`, already rejects every former other than the destructors (for the `cellArg` instances in use, `cellArgD` and `cellArgI`). Soundness of plain CaTT in every strict ω-category: Agda-checked, `CaTTExp.Strict.OmegaSound.sound-in` (ledger A3a). **Source:** `notes/archive/agda-sketch-findings.md`; `notes/strict-omega-soundness.md`.

### 1.6 Signatures

**Status.** Agda-checked, `CaTTExp.Signature`. **Source:** `notes/archive/agda-sketch-findings.md` "The sketch".

### 1.5 Metatheorems

| Statement | Status | Where |
|---|---|---|
| **Substitution.** Δ ⊢ σ : Γ and Γ ⊢ t : A give Δ ⊢ t[σ] : A[σ]; likewise for types and substitutions. Holds for every side condition. | Agda-checked, operation symbols included: an operation symbol is a binder with empty telescope and closed data, whose binder rule is (op) | `CaTTExp.Subst` (ledger A1); operation symbols `CaTTExp.Binder.Heads` (`head-laws`), `HonestHeads` (`op-intro`, `op-inv`), `HeadSpec` (S27b) |
| **Decidability.** All five judgments are decidable, by a certified and complete checker, given decidable equality of operation symbols and decidable `Valid`. | Agda-checked, operation symbols included | `CaTTExp.CheckWith`, `CaTTExp.Completeness` (A2); operation symbols through `CaTTExp.Binder.CheckWith`, `Completeness` and `head-laws` (S27b) |
| **Uniqueness of types.** Γ ⊢ t : A and Γ ⊢ t : B give A = B. | Rocq-checked, for every table of formers whose result type is computed from the former and its arguments | `TypingWith.type_unique`, `Kernel/Typing.ok_unique` |
| **Weakening.** Γ ⊢ J gives Γ, x : B ⊢ J. | Agda-checked | `CaTTExp.Weakening` |
| **Suspension.** For constant-free syntax, Σ preserves all judgments, both side conditions and the pasting judgment. With operation symbols: for syntax whose operation symbols all have a provided suspension Σh (below), under plain CaTT's side condition and a mark judgment that Σ preserves (proved for (MARK) alone). | Agda-checked | `CaTTExp.Suspension`; operation symbols `CaTTExp.Binder.Suspension`, `SpecSusp`, `DesSusp` (S27c) |
| **Constant substitutions.** For constant-free Γ, (c : ⋆) ⊢ !_Γ : Γ. | Agda-checked | `CaTTExp.ConstSub` |
| **Soundness in strict ω-categories** (plain CaTT). | Agda-checked | `CaTTExp.Strict.OmegaSound` (A3a) |
| **With the earlier binder ∀Δ.Φ: substitution and decidability.** The present rule of §9.3 binds only the entries of its signature; its decidability is argued in `notes/decidability-new-kernel.md` (ledger S110). For the earlier binder both hold for every side condition and every binder interface satisfying the binder laws. INIT's interface satisfies them; the interfaces of the earlier form of the rule of §9.3, with one former ∀Δ.Φ, do not yet have them proved (ledger S52(b1)). | Agda-checked | `CaTTExp.Binder.Subst`; `CaTTExp.Binder.CheckWith`, `CaTTExp.Binder.Completeness` (S26a) |
| **Opaque definitions are conservative.** Unfolding an opaque definition into its body maps every derivation to a derivation without it: Γ ⊢ t : A with o gives \|Γ\| ⊢ \|t\| : \|A\| without o, so an o-free judgment holds with o only if it holds without, and o is interpreted as its body. Proved for CaTT with operation symbols and marked contexts, any pasting predicate and side condition, given a mark judgment stable under unfolding; that stability is proved for (MARK) with (opq-mark), also with a clause that recurses into coherence arguments (`ExampleRec`), and argued rule by rule for the mark judgment of the former kernel, which the present one does not have (`notes/opaque-definitions.md` §4.3; Agda open, ledger S76(a)). | Agda-checked (with the stated hypothesis) | `CaTTExp.Opaque.Conservative` (`tm'`, `conservative`), `CaTTExp.Opaque.Example`, `ExampleRec` (S76) |
| **Binders are conservative.** The embedding of binder-free syntax preserves and reflects all five judgments, so adding binders derives nothing new about the binder-free fragment (for plain CaTT given closed constant types, ledger S70, trivial for the empty signature; in general when the side conditions agree on embedded syntax). | Agda-checked | `CaTTExp.Binder.Embed`, `CaTTExp.Binder.InitEmbed` (S26a) |

**Why suspension and constant substitutions are constant-free.** Suspension Σ raises every dimension by one, adding two new objects below. A coherence suspends to a coherence over the suspended context. A constant cannot: its type ty(c) is fixed by the signature, so Σ c would need a second constant of type Σ ty(c), which the signature need not have. Likewise `!_Γ`, which sends every object variable of Γ to one object c, is only well typed when no type in Γ mentions a constant of another object. So both statements are proved for syntax without constants. An operation symbol suspends when the signature also gives its suspension, an operation symbol Σh with arity ΣΓ_h and type ΣA_h. The formers of the type ≡ have one, because their rules are the same at every B: Σ(t ≡_B u) is Σt ≡_{ΣB} Σu (by inspection; for the destructors of the former kernel, `CaTTExp.Binder.DesSusp`). The limit operation symbols lim_Γ, λ and the Gray tensor ⊗ do not in general: Σ lim_Γ would be a limit inside the hom 𝒦(N, S), and homs need not have limits (in Set the homs are discrete). Suspension therefore acts on terms built from coherences, variables and operation symbols with a provided suspension (ledger S27; `notes/archive/operation-heads.md` §4).



### 1.4, operation-free types

**Operation-free types (ledger S69).** Every side condition of the kernel also asks that Δ and t →_A u be **operation-free**: they are built from variables and coherences only. So no operation symbol h[σ], constants included, and no binding former (those of §9.3, or any other former of a later chapter) occurs in them, at any depth (inside nested coherences too). Operation symbols may occur freely in σ. Forbidding constants loses nothing: a constant has a closed type (§1.1), and over a pasting context a typable coherence type never contains one, since it uses the variables of Δ on each side (connectedness of pasting contexts and non-emptiness of Var(Δ), ∂⁻Δ, ∂⁺Δ). **Agda-checked** for the kernel with binders, every signature and every mark judgment (`Binder/CohConstFree`: `coh-const-free`, and `Same`, which shows that the side conditions with and without constants derive the same judgments). It also keeps the condition stable when an opaque constant is unfolded (`notes/reviews/opaque-unfolding-check-2026-12-23.md`, P4). There is no exception. Of chapter 3, types t ≡ u and coherences over contexts with cells of type ≡ may occur, and such cells are contracted first (§3.2). (eqv), (coh-β) and coherences of the second form are excluded like every other former. The Agda check still reads the destructors t⁻ˡ, t⁻ʳ, λ_t, ρ_t of the former kernel through their cell argument (`Gray/DesSide`, ledger E4). In the present kernel the inverse of an invertible cell is itself a coherence, so it may occur. No coherence of this spec had a destructor in its type (`notes/kernel-without-marks-rules.md` §5.2).

## Chapter 2. The lax core L

### 2.2 The side condition

**Status.** The rule is **stated here**. The coherence clause in Finster–Mimram's shape is chosen on the evidence of `notes/lax-sc-completeness.md` §4. It accepts every coherence the full-support form accepts (full support uses every variable), it is sound, and it is complete on pasting contexts. The full-support form, by contrast, rejects a single coherence between two layerings of the same cell (§2.5 example) and reaches that type only through composites. Lemma 2.2.1 is **stated here** with the proof above, whose two inputs are Agda-checked. On a single hom (n = 1), the 𝔉 instance equals Finster–Mimram's Var condition: **Agda-checked** (`Gray/SingleHom.agda` for the rule level, `Gray/SuppVars.agda` and `Strict/SuppFV.agda` for the term level; ledger E1).

**Source.** `notes/pseudo-vs-gray.md` §3.2–3.3, §3.6 (Theorem 2); `notes/lax-sc-completeness.md` §3–4; `notes/semantics-gaps.md` §2; ledger E1, S29, S30.

### 2.4 Which coherences are invertible

**Status.** Non-degeneracy (no term of the reverse interchanger's type) is **Agda-checked** with no hypothesis (`Strict/ReverseInterchanger.agda`, `no-reverse-interchanger`, from strict-model soundness `Strict/Soundness.agda`; ledger E3).

### 2.5 The implemented checker

**Status.** Rule, checker and decidability: **Agda-checked** (`Gray/Support.agda`, `Gray/Typing.agda`, `Gray/Fast.agda`) for `graySide`; for §2.2's variable form, rule and decidability by explicit supports are Agda-checked (`Gray/SupportG.agda`, `Gray/CcV.agda`), and the fast symbolic decision procedure is **open** (ledger S77(t)). Soundness of every derivable term in the strict model: **Agda-checked** with no hypothesis (`Strict/Soundness.agda`; (B) and the total-cell fact are theorems, `Strict/Recon.agda`, `Strict/Bridge.agda`). Conservativity over CaTT on a single hom: **Agda-checked** (ledger E1). (∞,ω) soundness: **proved** from the literature. **Source:** `notes/pseudo-vs-gray.md` §3; `notes/archive/agda-gray-findings.md`; ledger E1–E3, E9.

### 2.6 The generality ordering

**Status.**
- Every model of P is a model of L (change of base along X ⊗ Y → X × Y): **proved** (`notes/pseudo-vs-gray.md` §2.4).
- The converse direction (P = L + "every mixed cell invertible") is the subject of chapter 3, §3.5. The relative coherence lemma for 𝔉 → ν holds, and the syntactic half (Theorem 3.5.2: CaTT ≃ L⁺ through a translation) holds, given SSC (which is RC on strong Steiner contexts, proved: §5.1 below), verified and independently reviewed line by line (ledger E5; `notes/conjectures/answered/gray-catt-invertible-mixed-cells-r5-2026-12-15.md`). So P = L + invertibility of the mixed cells holds in both halves, given SSC.
- The studied refinement with directed interchange inside objects (uniform L) sits below L in the same ordering: every uniform derivation translates into an L derivation (`notes/lax-sc-completeness.md` Theorem 6.4), and L is uniform L with every object `ord` (`notes/archive/kernel-uniform-vs-two-tier.md` Proposition 1). It is not the kernel (`notes/archive/uniform-l-alternative.md`).

### 2.7 Dualities

**Status.**
- The sign arithmetic and classification: **Agda-checked** (`symmetry-classification`, `to-oplax-classification`, `J₃-not-symmetry`; `notes/closed-structure.md` §D.2). The reduction from D_J to (K, order reversal) is the argument there.

**Source.** `notes/closed-structure.md` §D.2; for uniform L, `notes/archive/closed-structure.md` §D.4; ledger D8.

### 2.2, soundness and agreement with the support form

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



### 2.5, the two forms of the condition

**The implemented checker.** `graySide` (`Gray/Pure.agda`) decides the operation clause as stated. Its coherence clause is stronger than §2.2's: it asks that t and u each have full Gray support, not merely use every variable. So it accepts fewer coherences, and it is the rule with a full machine-checked soundness proof (`Strict/Soundness`). The rule of §2.2 is `graySideV` (`Gray/CohCaseVar.agda`). The two derive **the same types**: every cell of 𝔉(Δ) between term images is named under either rule (relative-coherence r9 Response 1 for `graySide`, verified, non-constructive; `notes/lax-sc-completeness.md` §3.3). The difference is how: under §2.2's rule one explicit coherence names it (Theorem 1), under `graySide` sometimes only a composite does (example below).

**Decision procedure.** Symbolic supports and an exact cover check (`Gray/Cover.agda`, `Gray/Fast.agda`), proved equal to the explicit support computation for the implemented strong rule only (`fastSide ≡ graySide`). The rule of §2.2, which the integrated kernel uses (`SupportG.sideG` at `CcV.ccV`, with the closure-form operation case), has no fast form yet: it is decided by the explicit supports, and the symbolic version and its equivalence proof are open (ledger S77(t)). Measured growth on n-fold wedges is about n⁶ up to n = 28. Explicit supports are exponential (a term of size O(n) has support of size 3ⁿ), so the symbolic form is required.

## Chapter 3. Invertible cells

### 3.5 Pseudo = L + invertibility of mixed cells

**Status.** Theorem 3.5.1 **proved**. Theorem 3.5.2: **proved** given SSC, for L⁺ with marks (verified researcher answer; two independent reviews checked every appendix line by line; ledger E5; `notes/conjectures/answered/gray-catt-invertible-mixed-cells-r5-2026-12-15.md`). The statement with Inv(□_x) follows by the conservativity theorem of §3.7, whose translation keeps arrow terms. **Source:** `notes/invertibility-markings.md` §3.

### 3.10 Soundness and canonicity

**Status.** Rocq: the lemmas of §3.3, over one level of cells and from the rules of ledger S101 (`rocq/Design/InvertibleCells.v`, no axioms). The present rules (coh), (coh′), (coh-β) and (eqv) are rows in `rocq/Core/Contract.v`. Proposition 3.3.1 is proved from them for every type of cells over any context, in every dimension (`rocq/Core/InductionEvery.v`, `J_ok` and `J_comp_ok`, no axioms). Lemma E, |c| ≡ |c′| gives c ≡ c′, is proved for every type of cells that arrows live over (`rocq/Core/SameArrow.v`). `rocq/Core/ContractEvery.v` states these results for the kernel's own table. Lemma E⁺ is proved in the same generality (`rocq/Core/ArrowProperty.v`): any two elements of Inv(t) are joined (`inverse_property`), and every q : |c| ≡ |c′| lifts to c ≡ c′ (`arrow_cell_onto`). The map |·| from the type c ≡ c′ to the type |c| ≡ |c′| has an inverse on both sides, naturally in c′ (`rocq/Core/ArrowInverse.v`, `arrow_cell_inverse`). The rest is on paper: the joins of two elements of Inv(t) are a fibre of this map, and a map with an inverse on both sides has contractible fibres at every level, by the usual argument. So the joins are again joined at every level, and Inv(t) is a property. Multimap types are not covered (ledger S105). The rules of ledger S101, that is, (coh) at arrows, refl, (ind) with comp, (path) with the witnesses `coh` and `data`, are encoded in `rocq/Equiv/` with a checker that is proved sound (on the branch of "Settle the kernel mark judgment", not merged yet). The Agda and Rocq developments of the mark judgment (`Gray/Marks*`, `Schemes/*`, `Binder/LamInvMark`, `rocq/Kernel/Evidence.v` and others) are about the former kernel. The propagation lemmas they check, such as the exactness of the clauses for `inv` at 𝔉, are statements about which elements of Inv the elaborator can find. **Source:** `notes/invertible-cells-by-coherence.md` and `notes/canonicity-one-coherence-rule.md` for the rule; `notes/kernel-without-marks.md`, `notes/kernel-without-marks-rules.md` and `notes/ind-without-marks.md` for the type ≡ and the earlier rules.

### 3.2, contraction and object data

- *Θ₀ and κ are determined by Θ.* Different contractions are possible, since a cell can also be removed as the end of a cell one dimension higher, but they give the same result. The reason is that a pasting context has no symmetry: its order can be read off the sources and targets (Rocq, `contraction_unique` in `rocq/Core/ContractOrder.v`, for globular Θ₀; `notes/reviews/planar-rigidity-2026-12-23.md` for planar trees). That the fixed order accepts exactly what some order accepts is also in Rocq (`accepts_iff` in `rocq/Core/ContractComplete.v`). For a chosen set C, as in (coh′), both statements are proved on paper (`notes/reviews/contraction-order-independence-2026-12-23.md`).
- *It is decided without search.* Contract a cell of the highest dimension among those that are left, whichever, until none is left. If any contraction succeeds, this one does. Without "of the highest dimension" that is false (`notes/contraction-without-display.md` §3).
- **Property.** The `grpd_k` datum exists exactly when C ∈ Cat_{k−1}, and any two data for C are joined (`notes/grpd-datum.md` §5, sketch; `notes/object-mark-certificates.md`).
- **Data for constructed objects** are given by library definitions, one per former: (T-lim), (T-hom), (T-hom⁻), (T-exp), (T-unit), (O-init), the shape case and (GRPD-intro) (`notes/grpd-datum.md` §4, `notes/grpd-k-cotensor.md` §§3–7, 9). So are the passages between them: grpd_k to grpd_{k′} for k ≤ k′, trunc n to trunc n′ for n ≤ n′, and trunc n to grpd_k. The elaborator writes these terms, and the kernel checks them. (T-coprod), (T-init), (T-hom-pt) over the core, and (O-init-g) and (O-colim) at k = 1 are theorems of descent (chapter 9, §9.1).
- **As one cell.** Where a single invertible cell has to express it, "C is `grpd_k`" is Inv(κ_C) (Lemma U (c) of `notes/grpd-k-cotensor.md` §2). For `trunc n` see chapter 6, §6.8.



### 3.3, use_k and lifts

**use_k(C; s_C, ε_C; θ)**, a library lemma: a cell θ of hom-dimension ≥ k whose 0-target is C is `inv`, given the `grpd_k` datum of C.
- At level k it is θ ≅ u_C ∘ (θ̂ ⊗ 1) by lim's β, with u_C invertible by Lemma U (a ⇒ b), whiskering and (S-conj). At levels above k it was T0 (`notes/k-core-theorem.md` §1), which used the k-cores and is **not derived** now (ledger S108). In a gap of a multimap with left inputs or a free shape on the right it is `notes/grpd-k-cotensor.md` §4. In a gap with a general object on the right it was GT′ and its corollary (`notes/reviews/globe-test-gt-check-2026-12-22.md` §2), whose proof used (EQ-pt), so it is **not derived** now (ledger S108). At k = 1 it is the statement D¹ ⊗ U ≃ D¹ × U for a groupoid U.
- *A segment into a groupoid.* If a generator g = x₁ ⊗ … ⊗ xₙ has a segment x_{p+1}, …, x_m of total dimension ≥ k into a `grpd_k` object, then g[γ] is invertible: regroup it as x₁ ⊗ … ⊗ y ⊗ … with y := x_{p+1} ⊗ … ⊗ x_m by a coherence, take y by use_k, the coarse Gray cell by (INV-fac), and finish by (S-conj). For example α ⊗ β ⊗ δ with middle object `grpd_2` is invertible.
- *Soundness.* C ∈ Cat_{k−1} implies C/Z′ ∈ Cat_{k−1}, since τ_{k−1}(X ⊗ Z′) ≃ τX ⊗ τZ′ (Campion Thm 3.14; ledger S51(b)(2)).

**Tests at points (not derived).** (INV-pt), a pseudo cell between maps that is `inv` at a generic point is `inv`, and (EQ-pt), a fully faithful map through which a generic point lifts is invertible, were derived from transport, (tr-cc) and descent (`notes/eq-pt-derivation.md`, `notes/collage-rule.md` §5). They are **not derived** since the removal of the fibration types, and they cannot come back from the remaining rules: in the model of `notes/without-fibration-types.md` §3 (functors X₀ → X₁, points taken in X₀) both fail (checked, `notes/reviews/without-fibration-types-check-2026-12-23.md`). Whether the kernel should have a test at points is an open question (ledger S108). When W is presented by points and cells (μΔ, INIT), the conclusion of (INV-pt) still follows by (LIFT≡) (`notes/rule-replacements.md` Part A; ledger E26).

- **Lifts.** (LIFT≡) of chapter 7, §7.1, is what was called (LIFT-inv), and (LAM-inv) at a limit. It gives the lift of an invertible cell θ as an invertible cell. The rows of (LIFT) are those of chapter 7, §7.1: Λ on cells. (FULL and (G-abs), whose lifts were rows too, were removed, ledger E32.) If θ is a cell of a category of cones or of diagrams, it is a tuple, with a cell of type ≡ for every component, naturality components included.

  *Soundness.* `notes/marks-soundness.md` §§11, 12. If the comparison R is an equivalence on homs, as for limits, an inverse of θ and its witnesses lift. A cell of a category of cones is invertible iff its components at the entries are, naturality components included (`notes/conjectures/answered/lax-functor-invertibility-2026-12-14.md`, Q1).

  *Examples* (ledger S67(a)). With Δ empty, swap ; swap ⇒ id on A × B is η⁻ ; Λ(β-composites) ; η, which is invertible because each part is. For a cell variable c : h ⇒ k of maps out of ℕ there is no element of Inv(Λc).



### 3.4, adequacy and the recursive notion

**Pseudo is a hypothesis, never the conclusion of data about t alone.** Freely attaching a generic cell y before t makes y ⊗ t invertible iff t is invertible (Ara–Maltsiniotis B.6.5–6; `notes/conjectures/answered/invertibility-certificates-2026-11-23.md`). So in a context without such hypotheses, a term that is pseudo in every model is invertible in every model (`notes/marking-alternatives.md` Prop. 8.2). In the core without cotensors □_t cannot be written, and pseudo is a label on variables there.

**Adequacy (Theorem 2.2′ of `notes/invertibility-markings.md`).** In the canonical model, where homs are Fun^lax, t is pseudo exactly when it is pseudo at the top: its adjunct C ⊗ Dʳ → D inverts c ⊗ τ_r for every positive cell c.

**Recursively pseudo.** "Pseudo" in the sense of P asks this of every boundary: t ps* holds when hd(t) = 0, or t ps and, if hd(t) ≥ 2, both boundaries of t are ps*. An r-cell of Fun^lax(B, C) is strong iff its adjunct Dʳ ⊗ B → C inverts **all** mixed cells, those on boundary faces included (C1″, `notes/conjectures/gray-vs-cartesian.md`). ps* is a definition. No rule reads it, and top-only `ps` is enough for the lemmas above (ledger S47). There is a modification between two strong transformations that is not strong (B = D¹, C = D³), so ps* on the boundary does not give ps on the cell.



### 3.7 Why this form

**Alternatives.** Compared in `notes/kernel-without-marks.md` §5: a mark judgment (the former kernel), displayed evidence for a mark, a walking equivalence, and the type ≡. In short:
- *A mark judgment* needs about ten closure rules, a grammar of evidence, and projections that compute. It cannot be decidable, sound and closed under inverse data at once (`notes/marking-alternatives.md` Theorem 3.3, by reduction from the unit problem of finitely presented monoids).
- *Displayed evidence* works, and is this design with evidence that is not a cell. It needs a rule to compare two pieces of evidence, and a condition against infinite towers.
- *A walking equivalence* built from other formers is circular, because their universal properties are stated with invertible cells. As a primitive it is the type ≡.
- *The type ≡ with its own rules* (the kernel of 2026-12-23, ledger S101): reflexivity, induction with a comparison cell, and cells from a list of five witnesses. That is seven pieces where the coherence rule and (eqv) are two, and the list grew with every former. A composite with several invertible cells needed one induction for each, and is now one coherence. The first form of the rule, with (ind) and comp added, proves the same as the rule with (coh-β) (`notes/canonicity-one-coherence-rule.md` Prop. 3).

**Nothing is gained or lost for statements without invertibility.** The kernel with ≡ and the kernel in which marks display their evidence prove the same plain statements, and the same statements over marked hypotheses (`notes/kernel-without-marks-rules.md` Theorem 5.1, checked). Against the former kernel, where t⁻ˡ depended on t only: nothing new is provable, and nothing is lost by derivations without a nested binder in which two reasons for one invertible cell disagree (`notes/marks-to-equiv.md`, with `notes/reviews/marks-to-equiv-check-2026-12-23.md`). That last case is open. It is a question about t⁻ˡ, and it arises for marks with displayed evidence too.

**Provable invertibility is incomplete.** Invertibility in free L-models is not recursively enumerable, and a finite computad has an invertible 3-cell that no finite certificate reaches (`notes/conjectures/answered/invertibility-certificates-r2-2026-11-23.md`, `-r3-2026-11-23.md`). So some cells that are invertible in every model have no element of Inv. A development that needs one takes it as a hypothesis.



### 3.9 Fibration structures (removed)

The five fibration types (Cocart, Cart, Dist, DistPres, CC), their projections πᵢ and instances inst, and the certificate rule (fib) were removed on 2026-12-23, with the clause of (ind) that moved fibration structures along ≡ and the fibration types in FULL's list (ledger S108). They had been added because a cocartesian fibration has a clause at every level of homs and no finite list of entries states it. That is not accepted as a reason for a primitive: the open question is a finite definition. The candidate states p : E → X cocartesian by an algebra α : p ↓ X → E over X, with α ∘ η ≡ 1 and the canonical cell α · ρ invertible (`descent-from-algebras.md` §1). The former text is `git show ace1cb4a:spec/03-invertibility-markings.md`.

#### Data tested at a generic cell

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



### 3.10 Soundness and canonicity

- **Soundness in the two models: argued, independently checked** (`notes/kernel-without-marks-soundness.md` §§1–3; `notes/reviews/kernel-without-marks-soundness-check-2026-12-23.md`). t ≡ u is read as the space of paths from t to u in the space of cells, both in the coinductively complete model and in C, the inductive (∞,ω)-categories. Then contracting an invertible cell is restriction along an equivalence, since a based path space is contractible. SC is sound over what is left, as in chapter 2. (eqv) is sound because the models are complete (`notes/reviews/invertible-cells-by-coherence-s6-check-2026-12-23.md`). The first two references are about the rules of ledger S101, which the present ones derive. The models are complete at every level, so a path is the same thing as an invertible cell. There is one statement for both models, because no rule concludes ≡ from an infinite tower.
- **Canonicity: argued and read, for all rules on the sheet; no open condition** (ledger S107; `notes/canonicity-new-kernel-assembled.md` §0, where §0.3 lists each input with its reading; the rows for the present rules are in `notes/kernel-coverage.md`). Every closed cell of ⟦Θ⟧ between CaTT terms is joined by a cell of type ≡ to a CaTT term. (Syn-Pair) clause 1, on which earlier versions of the proof were conditional, is proved by algebraic gluing (`notes/syn-pair-algebraic-gluing.md` §10; ledger S102 to S104, closed). It is not machine-checked. An algorithm is written and read (`notes/canonicity-algorithm.md`) and not implemented.

## Chapter 4. Context checking

### 4.1 Coherence contexts

**Status.** **Agda-checked** (`CaTTExp.PastingCheck`). **Source:** chapter 1.

### 4.2 Bases are read weakly

**Status.** The undecidability results that rule out a complete check are **proved** (verified researcher answers). The weak reading itself is a design decision, and what would overturn it is a weight over a non-homotopical base with no finite presentation, which Proposition W (§4.3) excludes. **Source:** `notes/design-decisions.md` §2.1–2.4, §2.7; ledger B24, B25.

### 4.3 Finite presentations over every base

**Status.** Proposition W and Lemma Loc-total: **proved** (verified researcher answer, `notes/conjectures/answered/fibration-presentations-characterization-r4-2026-11-20.md`, Response 1). **Source:** `notes/design-decisions.md` §2.5; ledger B14, B25.

### 4.4 Above the kernel: the test ⊢hpol

**Status.**
- The decision procedure for the first base rule (positive path 2-polygraphs) is **Agda-checked** (`archive/agda/src/CaTTExp/Lim/Hpol.agda`).
- That the test selects exactly that class is **proved** in the module (`hpol-sound`, `hpol-complete`).
- For that rule the implication is not formalized. It is cited from Chanavat (Cor. 3.39). A plan for a formal proof: `notes/hpol-obligations.md` (combinatorial core by Stong dismantling; bridge by relative coherence RC_id(∞) in Agda).
- The remaining base rules and the closure rules are not formalized, neither the tests nor the implications. This is not pursued, because nothing in the kernel or its checker uses the test (ledger B25, B26).

**Source.** `notes/design-decisions.md` §2.2, §2.7.

### 4.5 What the limit rules actually need from a base

**Status.** **Agda-checked** for the two instances (`Lim/WeakBase.agda`, independently reviewed). **Source:** `notes/design-decisions.md` §2.6.

### 4.2, undecidability

**Why nothing is checked.** Homotopicality of finite polygraphs is co-r.e.-complete already on positive 3-polygraphs (HPOL r4). So no decidable test is exact, and no sound and complete r.e. certificate system exists. Bubble-freeness, the obvious candidate, is undecidable in dimension 2 and unsound in dimension 3 (the circle-fibre example above is bubble-free). Any check would reject some homotopical bases, and no extension could close that gap.



### 4.4 Above the kernel: the test ⊢hpol

**Layer.** This section is **not part of the kernel, nor of its checker**. No kernel rule mentions ⊢hpol, and the checker does not use it: a weight over a base is presented over a resolution, which the checker computes or which a producer supplies and the checker checks (§4.3). ⊢hpol is a test on contexts for tools above the kernel. A report can say which bases it accepts, and a producer can use it to choose the resolution it supplies.

**Test.** An inductive test Γ ⊢hpol in the style of ⊢ps.

Base rules, one per decidable homotopical class:
- pasting contexts and their Gray tensors;
- graphs (all 1-polygraphs, loops allowed);
- positive 2-polygraphs (Chanavat Cor. 3.39);
- positive-to-one polygraphs and their duals;
- positive 3-polygraphs without matching idle overlaps (relative-coherence r6 Responses 4–5);
- orientals of finite semisimplicial sets (Chanavat Thm 3.35);
- top weight ≤ 2 in any dimension, finite strict cells with abelian tests, one-resource semaphores (homotopy-polygraphs r5);
- the partition test.

Closure rules, each a proved closure theorem:
- suspension;
- adjoining 1-generators in dimension 2;
- adjoining fresh globes along two vertices (vertex-attachment lemma).

**What acceptance means.** Γ ⊢hpol implies F(Γ) ≃ Free(Γ), so Γ itself would serve as a resolution. The checker does not rely on this implication, so it is not an obligation of the trusted base. It is a theorem about each base rule, cited or proved as below.

**Decision procedure.** Each base rule is a decidable test on the context, and derivations are syntax-directed. The test is necessarily incomplete (§4.2). It grows as closure theorems arrive, with no change to the kernel.

**Example.** The parallel pair and μ : a · a ⇒ a have ⊢hpol derivations (graph; positive path 2-polygraph). The bubble has none, and is still accepted as a base.

**Semantics.** Γ ⊢hpol implies F(Γ) ≃ Free(Γ). No rule or check depends on it.

**Status.**
- The decision procedure for the first base rule (positive path 2-polygraphs) is **Agda-checked** (`archive/agda/src/CaTTExp/Lim/Hpol.agda`).
- That the test selects exactly that class is **proved** in the module (`hpol-sound`, `hpol-complete`).
- For that rule the implication is not formalized. It is cited from Chanavat (Cor. 3.39). A plan for a formal proof: `notes/hpol-obligations.md` (combinatorial core by Stong dismantling; bridge by relative coherence RC_id(∞) in Agda).
- The remaining base rules and the closure rules are not formalized, neither the tests nor the implications. This is not pursued, because nothing in the kernel or its checker uses the test (ledger B25, B26).

**Source.** `notes/design-decisions.md` §2.2, §2.7.

## Chapter 5. Derived constructions

### 5.0 Which core the constructions are valid in

**Status.** The "none" entries are **proved** (H1 and H2 coherences, or contexts only). The others are proved given SSC (Theorem 3.5.2). The corresponding table for the studied uniform core, where (H2) and (H3) also need `ord` and fibre connectivity, is in `notes/archive/uniform-l-alternative.md`. **Source:** `notes/uniform-marks.md` §6.

### 5.1 Relative coherence (RC)

**Status.**
- RC in every dimension for every finite strong-Steiner context: **proved** (verified researcher answer, `notes/conjectures/answered/relative-coherence-all-dimensions-r9-2026-11-20.md` Response 15; independent second check `notes/relative-coherence.md` §7.14). The one citation gap (cocartesianness of U_{k−2}) is closed at argument level in Campion's setting (§7.15, independently checked). It rests on Campion's §4 at the same level as his own Theorem 4.21.
- The gluing bookkeeping and the poset zigzags: **Agda-checked** (`CaTTExp.CarrierGluing`); the poset counts: computed (`tools/rc_lin_ideals.py`).
- RC(2) in every context: **proved** (`notes/relative-coherence.md` §2), generated terms **Agda-checked** on instances (§9 there).
- RC in every dimension for every finite **homotopical** context (by search, which terminates since a witness exists): RC_id(∞) ⟺ homotopical (verified, relative-coherence r8 Response 18). Homotopical classes beyond strong Steiner: loop-free Steiner complexes (Campion, arXiv 2311.00200, Rem. 1.5) and directed complexes with frame-acyclic molecules (Chanavat, arXiv 2603.22242, Thm 3.17). Source: `notes/limits-free-soundness.md` §1.
- RC fails for contexts with loops in dimension 3 (Eckmann–Hilton; the acyclic context (x, a : 1_x → 1_x)): counterexamples.
- Not pursued: an elementary size bound and a polynomial recognizer for shared canonical forms (E9′). These are cost questions only, and producer output is re-checked (ledger C1, E9).

**Source.** `notes/relative-coherence.md` §0, §2, §7.14–7.15; ledger C1, D2.

### 5.2 Naturality of coherences (N)

**Status.** N ⇐ RC: **proved**. With §5.1 this gives N at every depth for every cylinder Q↑Y that is strong Steiner, which includes every pasting Q. N for every term of dimension ≤ 2 and every up-closed Y: **proved** independently (§4.2 there). Ladder instance: **Agda-checked** (ledger C1b, closed). Mechanizing N in Agda beyond dimension 1 is ledger C1d.

### 5.3 Cylinders and the Gray tensor of contexts / 5.3.1 Explicit cylinders over globular contexts

**Status.** Well-formedness for every globular Γ of dimension ≤ 5, both sides: **Agda-checked** (`NaturalWF.cylN-wf-all`). Cross-checked against the independent `CaTTExp.Free.Cylinder`. G3 (Γ ⊗ (D¹ ∨ D¹) is two glued cylinders) holds on the nose, checked for small Γ. **Source:** `notes/archive/gray-cylinders.md` §1, §1a, §2.

### 5.3 Cylinders and the Gray tensor of contexts / 5.3.2 The Gray tensor M ⊗ Dⁿ for every Steiner context

**Status.** The rule: **proved** (verified researcher answer, `notes/conjectures/answered/gray-tensor-of-contexts-rule-2026-11-18.md`); existence of templates in every dimension follows from §5.1. Agda (ledger D3): templates (B) and (C) and the translation for M ⊗ D¹ and D¹ ⊗ M, (B) certified for p ≤ 4 in both orders, T₁M certified for the walking arrow, triangle and lax square. **Open in Agda:** q ≥ 2, more C-templates, (B) for all p, typing of T₁M for every M (D3). Associativity of iterated tensors up to coherence (G4) reduces to RC, hence holds; the Gray cube's two bracketings agree on 26 of 27 generators on the nose (`GrayCtx/Cube.agda`, D4).

### 5.4 Cones, cocones and transfor shapes / 5.4.1 The specified cone over a globular context

**Status.** Well-typedness: **proved** (Lemma 2.2), **Agda-checked** on 12 shapes up to dimension 4 (`CaTTExp.Cones`, `ConesExamples`); a general Agda typing proof is not pursued (ledger B22), because every cone is re-checked by the certified checker. It is one of the cones Mikhail's (KE) admits: **proved** and machine-checked. **Source:** `notes/specified-cones.md` §2.

### 5.4 Cones, cocones and transfor shapes / 5.4.2 Cones over arbitrary contexts

**Status.** Existence for every finite context follows from RC on join contexts, which holds and is constructed in every dimension (ledger B19, settled S9; `notes/specified-cones.md` §9). Agda: `ConeT.cone` and `coconeT` build cones and cocones whenever boundary terms are variables, object identities, or composites of 1-cells (checked on the bubble, μ : a ∗₀ a ⇒ a, τ, and a mixed case), or are built by ∗₀, ∗₁ and identities from cells of dimension ≤ 2. `ConeRC` covers some 3-dimensional shapes with a re-checked RC oracle. What the two checkers accept as limit diagrams is narrower (ledger S77(r)).

### 5.4 Cones, cocones and transfor shapes / 5.4.3 Cocones and transfor shapes

**Source.** `notes/specified-cones.md` §3–5; ledger B5, B18, B19, B22, B23.

### 5.5 Canonical Gray terms (introducing a lax cell from components)

**Status.** CT for all finite families: **proved** (r8 Response 13, verified); functoriality up to comparison and a padded recognizer (r9); coherent functoriality, an exact strict-class criterion, a superpolynomial lower bound on raw size with polynomial tableau forms, and computable comparisons (r10). Instances machine-checked: I ⊗ Dⁿ for n ≤ 4 (536 cells), D² ⊗ D² by transfer. **Source:** `notes/invertibility-markings.md` §4, §8; ledger E8.

### 5.1, the algorithm in detail

**Algorithm (descent over strict subdivisions; RC r9 Response 15).** Lexicographic recursion on (n, n − l, h, |S|), where n is the input rank, l the current level of the literal face condition G_l, S the dependency-closed support of the common value, and h its generating height. Start at l = 0.
1. **h ≤ l:** globular contraction (Response 2).
2. **h = n:** compare intrinsic events (Response 3); the old caps have height ≤ n − 1 and inherit G_l.
3. **l < h < n:** write the common value as 1^{n−h} c with c intrinsic of rank h. Decompose c along Campion's decomposition poset Sd(c): every non-base generator x of the marked pullback has a least carrier p_x ∈ Sd(c), and the pieces V_p = base ∪ {x | p_x ≤ p} are closed under faces.
   - In each piece, lift with prescribed boundary, interpreting back and forth between the piece and the free weak algebra of its globular arity. Bridges JR ⇒ id come from recursive calls of smaller support or lower height; inverses are computed inside the piece.
   - Glue the local lifts along Sd(c) with three rules: a zigzag of comparable monotone maps from the identity to a constant; grouping along a monotone map; the cocartesian variant over a bottom element. Campion's proof of his Theorem 4.21 supplies the zigzags and the cocartesian projections (U_{k−2}, then the bottom fibre), with Sd_{{k−1}}(µ) ≅ Lin(At_k(µ)) and Arone's coreflection I ↦ I ∩ Min.
4. Variables below the current level stay literal; above it, the two staircases of Response 6 act on expressions, raising l when a lower mark is met.

Every recursive call decreases the measure (checked call by call, `notes/relative-coherence.md` §7.14 point 1). The algorithm never searches: generator assignments are computed on demand in increasing face rank.

**Example (RC(1), any context).** Two 1-terms with the same endpoints and the same flattened path w are both full parallel terms over the chain context C(w), pulled back along ι_w : C(w) → Γ. One coherence κ_w : a → b over C(w) connects them. In dimension 2, Theorem A gives K for every context, with a term generator `tools/rc2.py` whose output the certified checker accepts.



### 5.4.3, details

- **Cocone(Γ; c) := O(Cone(OΓ; c))**, where O reverses odd dimensions. The closed formula equals the dual syntactically (Agda, by `refl`).
- **Transfor shapes Tr_k(Γ; c):** iterated cylinder of the cone in the projection direction, transfor index first (Dᵏ ⊗ Dᵐ). Cocone transfors put the diagram index first.
  - dim Γ ≤ 1, all k: **proved** with plain coherences only, checked k ≤ 3.
  - dim Γ = 2, all k: **proved** using only coherences over pasting contexts (`notes/specified-cones.md` Theorem 4.4), checked for k ≤ 2 (ledger B18).
  - dim Γ ≥ 3, and non-globular Γ: **proved at argument level**. The lifts are N fillers, which §5.2 supplies at every depth (`notes/specified-cones.md` §9; ledger B5, closed).
  - **Choices.** Tr_n makes its choices one cell of Dⁿ at a time. The term over (l, t), for a cell l of Dⁿ and a variable t of the cone, depends only on the closure of l and on t, so Tr_k(Γ; c) is a literal subcontext of Tr_n(Γ; c) over each k-cell. Its boundary terms are the images of the cone's boundaries under the cone of the cone.
- **Cocone transfors in two-tier L, every Γ.** Across objects the fillers above are CaTT fillers, which L accepts only over pasting arities. So in L, coTr_n(Γ; c) is defined as a decoration: Γ, c, and N(v, l) for each variable v and each cell l of Dⁿ, typed by the disk types T_{m,l}. Coherence terms are decorated by coherences H_{Q,B,l} that are chosen once, by prescribed-boundary FULL in coTr_n(Q; c) for pasting Q (homwise strong Steiner, hence coherent). Decoration commutes with substitution, which gives well-formedness, and the strict image is the cotensor model for every Γ. For pasting Γ this is the context itself. Different choices of these coherences, and the transposed cocone context, give contexts that are equivalent relative to Γ for every finite Γ (`notes/unified-engine.md` §5.3, 'Definition of coTr_n(Γ; c) in two-tier L'; `notes/conjectures/answered/gray-catt-base-fixing-decorations-analysis-2026-12-22.md`; ledger S37(e′)).
- **Horns are cones, reoriented:** Tr₁(Γ) ≃ Cone((D¹)^op ⊗ Γ)[π], worked out for the arrow up to unitors (B23, open in general).

**Source.** `notes/specified-cones.md` §3–5; ledger B5, B18, B19, B22, B23.



### 5.3.2, details

- Boundary templates exist once strict d-cells lift with prescribed boundary, which RC in dimension ≤ d − 1 gives (Lemma 2 of the answer). With §5.1, templates exist in every dimension.
- For loop-free M, M ⊗ Dⁿ and Dⁿ ⊗ M are loop-free Steiner (strongly loop-free ⊗ loop-free is loop-free, with odd duality for the other order: `notes/conjectures/answered/loop-free-steiner-tensor-2026-12-14.md` §6.1, §8, verified), hence homotopical (Campion, arXiv 2311.00200, Rem. 1.5), so RC holds there by §5.1's homotopical clause. When M is strong Steiner the explicit descent of §5.1 computes the lifts. Otherwise they are found by search, which terminates because a lift exists.

**Semantics.** Sound and canonical for every Steiner M and every n, and literally functorial in substitutions. For loop-free M, F(T_n M) ≅ ν(K(M) ⊗ K(Dⁿ)) also presents Campion's Gray tensor M ⊗_∞ Dⁿ (same answer, eq. (30)). This does not extend to binary tensors M ⊗ N of two loop-free contexts: there is an 8 + 8 counterexample, in which the product basis is not loop-free and ν(K ⊗ L) has a 2-cell that the strict and ∞ Gray tensors lack (same answer, §3–5). The rule only tensors with globes.



### 5.4.2, choices of fillers

The surface's conditions on the choice, and the former kernel rule (FIL) that computed the cone, are in `notes/displayed-fillers.md` (ledger S99).

## Chapter 6. Limits and representables

### 6.1 The limit object and its universal cone

**Status.** Strict soundness for every finite computad: **proved** (Theorem A). (∞,ω) for the arrow: **proved**; for general Γ: open (ledger B17). Shapes: chapter 5 (B5). **Source:** `notes/limits-representables.md` §4.1–4.2; `notes/limits-metatheory.md` §1, §5.

### 6.2 The universal filler (horn form)

**Status.** Design: **done** (ledger B7, B11). Agda: the horn form for n ≤ 1 over the arrow in both cores (`Lim/Horn.agda`, B15); the P/L switch on the cone-morphism shapes, with the collapse instance accepted unrestricted under L and rejected under P or when f is marked (`Lim/OverL.agda`, O1–O3); general horns `Lim/HornGen.agda` (ledger S27 (e′)): Horn_n(Γ) with F(w)_g for every globular Γ of dimension ≤ 1 and every n, and of dimension 2 at n = 0, checked on a suite of diagrams in both cores (`Lim/HornGenExamples`, which also reproduces `Lim/Horn`'s arrow horn at n = 0; compiled run at n = 2 on four diagrams, n = 3 on the point only) and used as the shape of uni's arity (`Binder/UniHornGenExamples`); n ≥ 1 over 2-dimensional diagrams open, needing depth-2 cylinder lifts (the naturality fillers of ledger C1d, not built). As operation symbols (`Binder/UniHeads`), with J2's "every uni^y[σ] is inv" as the mark clause (UNI-inv) (`Binder/UniMark`, S27 (e″)). **Source:** `notes/limits-metatheory.md` §2–§5; `notes/archive/catt-lim-formalization.md`.

### 6.3 Colimits

**Status.** Consistent as a design: **proved** (`notes/limits-metatheory.md` §8). Sound in Cat_ω at every level, by INIT's soundness theorem (chapter 9, §9.3). Shapes: chapter 5, §5.4.3. **Source:** `notes/design-decisions.md` §7 (the reading as an initial model); `notes/limits-representables.md` §4.3; `notes/unified-engine.md` §5.3.

### 6.4 Weighted limits

**Status.** **Proved** in Loubaton's model. Finite fibration test: set-valued weights over graphs **proved**; FT with one generator per pair **false** from base dimension 4 (pentagon counterexample, Agda-checked, `Fibration/PentagonCounterexample.agda`); finite presentations with auxiliary generators exist over every base (chapter 4, Proposition W). **Source:** `notes/limits-representables.md` §4.2; `notes/limits-metatheory.md` §8–9; ledger B14.

### 6.6 Elements and representables

**Status.** Elements elaborate to well-typed kernel terms: **Agda-checked** (`CaTTExp.Suspension`, `elements-at`; ledger C8(1)). **Source:** `notes/limits-representables.md` §5.1.

### 6.8 Full sub-objects: the full image

**Status.** Argued, and read (the reviews above). The former FULL's Agda encoding (`Binder/Full` and its companions) is of a rule that is no longer in the kernel. Img is an instance of the Agda INIT, and (img) and (cells) are not encoded.

### 6.9 The groupoid core, defined

**Status.** The rules are derivations at argument level, checked. Agda: `Descent/WideSemantic` for the universal property in locally posetal 2-categories. The binder former `Binder/Sub` encodes a former that the kernel no longer has. Its results are about that former. Rocq: no comprehension former.

### 6.1, semantics

**Semantics.** In strict ω-Cat with the Gray tensor, every diagram over a finite computad has a lax limit whose universal property is an isomorphism between 𝒦(c, lim) and the ω-category of lax cones with unrestricted Gray-shaped transfors (Theorem A of `notes/limits-metatheory.md` §1). In ∞Cat as an oriented category, the arrow case holds with non-invertible comparison cells in every dimension (verified researcher answer, `notes/conjectures/oriented-lax-limits.md`). Partially lax limits must respect their marked legs coherently: m_b invertible in every dimension.

**As a last structure.** (lim) and (ucone) are (form) at the cone Cone(Γ; W)[γ], so lim_Γ[γ] := ∀Cone(Γ; W)[γ] and λ := π. (lift), the derived uniqueness, and (lift) at arrows into the limit, iterated (§9.3), are the horn-form filler of §6.2: Horn_n is the cone data on W ⊗ Dⁿ with a fixed boundary. The Agda kernel's limit operations translate into the terms of its binder with their stated types (`Binder/BrepLim`, checked on examples).

### 6.2, the horn form

*The form in which a user writes the universal property, and what is implemented of it.*

**Rule.** For a diagram Δ ⊢ γ : Γ with L := lim_Γ[γ], define
- Horn₀(Γ, γ; c) := Cone(Γ; c)[γ];
- for n ≥ 1, Horn_n(Γ, γ; c): the apex c, a boundary sphere ∂w of (n−1)-cells of 𝒦(c, L), and the variables of Tr_n(Γ; c)[γ] not over its boundary. The boundary variables are substituted by F(∂w), the image of ∂w under the universal cone.

Then, for Θ ⊢ σ : Horn_n(Γ, γ; c):
```
(J1)  Θ ⊢ uni^w_{Γ,n}[σ] : the n-cell of 𝒦(c, L) with boundary ∂w[σ]
(J2)  Θ ⊢ uni^y_{Γ,n}[σ] inv     for every component y of the comparison transfor E : T ⇛ F(uni^w)
```
where T is the transfor σ supplies.

**The image of a cell under the universal cone.** For w a cell of 𝒦(c, L):
- F(w)_x := w ▷ λ_x for an object generator x (an operation-case coherence over ΣD^{n−1} ∨ ΣD⁰);
- F(w)_g for a k-generator g, k ≥ 1: the cell of Tr_n's shape over g. Its type is fixed by Tr_n's bracketing, so it is **not** the bare wedge cell. For n = 0 and an arrow f : a → b it must have type u ∗₀ λ_b ⇒ (u ∗₀ λ_a) ∗₀ f, while the operation-case coherence over ΣD⁰ ∨ ΣD¹ substituted by (u, λ_f) has target u ∗₀ (λ_a ∗₀ f). F(w)_g is that wedge cell pasted with rebracketing coherences:
  - n = 0, arrow: one associator, F(u)_f = (u ▷ λ_f) ∗₁ assoc(u, λ_a, f);
  - n = 0, 2-cell α : f ⇒ g over a → b: u ▷ λ_α, then distributivity of whiskering over vertical composition and the naturality of the associator in α, with two vertical associators;
  - n = 1, arrow: the forward interchanger of (U, λ_f), with associators and their naturality in U (five steps).

  Every step is a coherence over a pasting context, and the interchanger is the only one that is directed under L.

So the cells the limit rules need from the core are coherences over pasting contexts: the wedge cells and the rebracketing coherences (associators, their naturality, distributivity of whiskering). In general F(w)_g is the lift of u's cone cell along the n-fold cylinder (`notes/specified-cones.md` §4.3, rules R0, RW, RP, RC); at n = 0 this is the list above. `CaTTExp.Lim.HornGen` builds it for every globular Γ of dimension ≤ 1 and every n, and for dimension 2 at n = 0; both the CaTT and the L checkers accept the resulting horns on a suite of diagrams (`Lim/HornGenExamples` by refl at n ≤ 1, `tools/agda-run/HornGenRun.agda` compiled at n = 2 on four diagrams and n = 3 on the point only), which is checked case by case, not proved for all Γ. For n ≥ 1 over 2-dimensional diagrams the lift reaches 2-cells and needs depth-2 lifts (naturality of a 3-cell in a 1-cell), which are not implemented; those horns are not built (ledger S77(e), C1d).

**Side condition and decision procedure.** The transfor comparison variables of Tr_n over **marked** diagram generators have type ≡, so σ must supply cells of type ≡ for them. Over unmarked generators they are unrestricted. Everything else is a substitution check.

**Example (cone morphisms are lax).** Γ the arrow f : x → y, unmarked. A cone morphism (n = 1) from a cone T to F(w) may have a non-invertible comparison m_f. With f marked, m_f needs an element of Inv, and the collapse instance (an arbitrary 3-cell over 1_Y) is rejected without one.

**Semantics.** As §6.1. J2's certification: an invertible transfor in a Gray hom has invertible components and invertible comparison cells (proved for 2-categories; the (∞,ω) form is the claim behind Lemma 2.2 of chapter 3).

**Why the repair.** Mikhail's unchanged rules force every cone-morphism comparison cell, and with `uni` at every level every ambient cell of dimension ≥ 3, to be invertible (proved; `notes/limits-metatheory.md` §3). Their models are exactly the (∞,ω)-categories whose cells of dimension ≥ 3 are invertible and which have finite lax limits (§4 there). Under L, exactly one step of that argument fails: the image F(w)_g is a directed operation-case cell, not an invertible coherence.

### 6.3, the horn form and duality

- couni at level 0 is INIT-J1 with J2, and couni at level n is INIT's level n through the cotensor [⟦Dⁿ⟧, c]: a cocone model in that cotensor is a coTr_n datum over the cocone-transfor shapes of chapter 5, §5.4.3 (`notes/unified-engine.md` Lemma U4.5, argument level; the orientation agrees, diagram index first).

**The coTr_n syntax.** couni's coTr_n premise is derived syntax over INIT in L, for every finite Γ and every n. coTr_n(Γ; c) is defined as a decoration (chapter 5, §5.4.3), and it is base-fixing equivalent to the transposed cocone context, whether or not Γ is coherent (`notes/conjectures/answered/gray-catt-base-fixing-decorations-analysis-2026-12-22.md`, verified, argument level; ledger S37(e′)). So colimits are terms of the rule of §9.3, and chapter 1's table has no entry for colimits. The equivalence has to fix the base: comparing the whole contexts by relative coherence fails across objects for some non-pasting Γ (`notes/conjectures/answered/gray-catt-relative-coherence-steiner-r3-2026-12-22.md`).

**Why not by duality.** Full duality is not a symmetry of L: it reverses the interchanger. So colimit rules are not obtained by dualising derivations. (The duality that reverses cells and keeps maps is a symmetry, chapter 8, §8.7, but it sends colimits to colimits.) Colimit transfors have the opposite Gray factor order (diagram index first) and need no second interchange direction.

### 6.4, semantics

**Semantics.** Weighted limits are marked lax limits in every dimension, with the marking variance alternating by dimension (verified, `notes/limits-representables.md` §10.4). The alternation is a condition on the index (π, μ), not on the cone schema.

### 6.8, independence, wanted results and proofs

*Drafts and readings:* `notes/full-image-and-core-draft.md`, `notes/full-by-image.md`, `notes/reviews/full-by-image-check-2026-12-23.md`, `notes/reviews/full-mark-2026-12-23.md`. (img) and (cells) replaced the former rule FULL and (G-abs) on 2026-12-23 (ledger E32, S108).

- *(gen).* Let v : M → B be Img(ι_B) → B. It is fully faithful, and Core(B) → B lifts to M, so Core(M) ≃ Core(B). An (n+1)-cell of M is an (n+1)-cell of B with its two end points in M, and Core preserves limits. So Cell(v) is an equivalence over 0 and over each successor, and hence over ℕ. Then (cells) applies. The argument needs only that v is fully faithful and that ι_B lifts.
- *(full).* (⇐) k is ⟨j⟩ followed by Core(h), and (img) applies. (⇒) For k invertible, h is, up to k, the map Img(ι_X) → X, since p is fully faithful, and (gen) at X applies.

By initiality Img is left adjoint to Core, between the monic families G → Core(L) and the fully faithful maps X → L. (full) says that they are inverse equivalences: a full sub-object and its family of objects determine each other.

*Independence.* No derivation of (cells) from (gen) is known, except for objects of a given finite dimension, and no model that separates them (`notes/one-comparison-principle.md` §4.1). (img) does not follow from the rest. The ω-categories in which idempotents split satisfy every other rule, and a full image there also has the retracts of the given objects (`notes/img-is-independent.md`, argument level, read). The results about the objects of glued and free objects, such as Core(⟦D¹⟧) ≃ ⊤ ⊔ ⊤, use (img) together with descent (§3 there).

**Wanted results.**
- *For (img): an object of a full sub-object has the property.* Let h : W → Inv(Y), the full image of the invertible arrows of Y. Then h ∘ ι_W factors through Core(Inv Y) by (CORE-uni), and so through the invertible arrows by (img). That gives inverse data for the arrows ι ∘ h over Core(W). Similarly, a property that holds at the vertices of a free category holds at all its objects (the homs of free categories, T-graph; `notes/full-by-image.md` §4).
- *For (cells): comparison on cells.* A map of ω-categories that is bijective on cells of every dimension is an equivalence. Its consequence (gen) gives that a fully faithful map that is essentially surjective is an equivalence, maps into a full sub-object ((FULL-uni) below), and (CORE-uni) for a general W (§6.9).

**Properties as loci.** The objects with a property are given by their locus, a monic family.
- *A cell of a fixed object.* For a cell c of a fixed Z, given over Core(L), take G := Core(L) ×_{C_k Z} C_{k−1} Z, the locus where c is degenerate up to an invertible cell. It is a limit, and it is monic by `notes/collage-rule.md` §5, Proposition 3, step 2. This covers Inv(Y), Ps(Y) and lim^pt.
- *A map between objects that depend on the point.* For m : A → C over K := Core(L), the locus of "m_x is an equivalence" is the universal X over K with inverse data s, s′ : X ×_K C → X ×_K A on both sides. It uses the cone entry with source X ×_K C (chapter 9, §9.3). It is monic, because inverse data with separate left and right inverses is a property.

- (E′) is the argument for (gen) above. It also follows from (gen) and initiality. P is a model of the signature of Img(ι_B), which gives a section of f, and a monic map with a section is an equivalence (`notes/core-and-points-operations.md` §2A).
- (FULL-uni): (E′) for the pullback Img(g) ×_L W → W, which is fully faithful.
- (FULL-lift): d.
- (FULL-pr): (CORE-uni) and (img).
- (INV-pt)°: (E′) with steps 1–3 of `notes/collage-rule.md` §5, Proposition 3.

**What is not given.** The versions at a generic point ⊤ → W of (FULL-uni), (FULL-pr), (EQ-pt) and (INV-pt) are not derived. The model of `notes/without-fibration-types.md` §3 refutes them, and no wanted result needs them. (T-hom-pt) keeps the present definition of `trunc n`, and its version over the core is open (ledger S108).

**Semantics.** In Cat_ω, Img(g) for a monic g is the full sub-ω-category on the objects of G. (img) holds because a monic G → Core(L) is a union of components. (cells) holds because the globes detect equivalences: ω-categories are Segal, complete presheaves on Θ. It holds in every context, and in the coinductive model as well (`notes/reviews/cells-rule-soundness-2026-12-23.md`). Both are computed pointwise in diagram models (`notes/theorem-r-proof.md` P8′), and both hold in the gluing (`notes/canonicity-new-kernel-assembled.md` §13).

### 6.9, proofs and semantics

```
(CORE-cons)  f, g : V → Core(Y),   e : ι ∘ f ≡ ι ∘ g                    ⟹  ē : f ≡ g,   ι ▹ ē ≡ e
(CORE-η)     f : V → Core(Y)                                            ⟹  η_f : ⟨ι ∘ f⟩ ≡ f    ((CORE-cons) at ε_{ι∘f})
```
*(CORE-cons)* is that ι is monic.

- *ι is monic.* Let f, g : V → Core(Y) and t : ι ∘ f ≡ ι ∘ g. Core(Y) is a groupoid, so f and g extend to f̂, ĝ : |V| → Core(Y). The equaliser E of ι ∘ f̂ and ι ∘ ĝ, with a cell of type ≡, is a groupoid, because |V| is one and Y → [⟦D¹⟧, Y] is monic (the corollary of Lemma E⁺ in `notes/invertible-cells-by-coherence.md` §4, by (eqv)). So (η, t) : V → E extends to a section of E → |V|. So ι ∘ f̂ ≡ ι ∘ ĝ by a cell that is t on V, and f̂ ≡ ĝ by uniqueness.

- *(CORE-uni)* for W a groupoid is the definition. For a general W it uses (gen) (§6.8). Let P := W ×_Y Core(Y), with projection v : P → W. v is monic. It is fully faithful, since h ∘ ã is of type ≡ for the universal arrow ã of W, and lifts along ι. ι_W lifts to P. So v is an equivalence by (E′) (`notes/core-and-points-operations.md` §2B).

*Why the core is not one of the lax-functorial formers.* It does not act on non-invertible transformations (`notes/groupoid-core.md` Proposition N1; test case **Agda-checked**, `Descent/WideSemantic`). Here this comes from the datum on the carrier: a non-invertible transformation between maps into Y does not lift to maps into a groupoid.

**Semantics.** In Cat_ω, Core(Y) is the maximal sub-∞-groupoid (`groupoid-core.md` §1.4, Theorem P, independently checked). The derived rules hold wherever the rules they use hold: in the coinductive model, in the marked gluing, and in C (`notes/kernel-soundness.md` §53.2; no cell of type ≡ comes from an infinite tower, chapter 3, §3.2). The duality D_S sends Core(Y) to Core(Y^D).

**Uses.** (O-colim) at k = 1, that a colimit Q of groupoids is a groupoid: each piece factors through Core(Q), compatibly because ι is monic, so Q is a retract of Core(Q) (`notes/core-and-points-operations.md` §2C). (O-init-g) at k = 1 is derived too (chapter 9, §9.1). Above k = 1 both are written and read (`notes/lost-results-still-wanted.md` §1). The (∞,1) coend in A ↦ A^lax (§9.8, not part of the system) uses Core.

*Earlier form.* Until 2026-12-23 the core was the limit ∀(e : |W| → Y), and |W| was allowed as a source of a last signature. The two are the same object, since W → |W| is first among the maps from W to groupoids.

### 6.10 Abstraction over the points of a groupoid (removed)

(G-abs) was removed on 2026-12-23 (ledger E32). Its uses with a proof are served by (gen) through (E′) (§6.8), and Lemma A1 (chapter 8) is derived without it (`notes/groupoid-on-the-right.md`). No derivation used its data at a generic point (`notes/reviews/full-mark-2026-12-23.md` §7.3). Its former text is in the history of this file.

### 6.8, independence of (img) and (cells)

**Independence.** Neither rule follows from the others. (img) fails in the ω-categories in which idempotents split (`notes/img-is-independent.md`, read). (cells) fails in the ω-categories with marked cells, where every map preserves the marks (`notes/cells-and-ghost-disks.md` §2.7, read). In each of these models the other rules hold, at argument level.

## Chapter 7. Free objects

### 7.1 How a universal property is stated

**Source.** `notes/free-objects.md` §1.3.

### 7.2 The free object on a context (A1 = R-A)

**Status.** Under the reading as an initial model, every LIFT_n is sound in Cat_ω by INIT's soundness theorem (chapter 9, §9.3). The items below concern the direct argument through decomposition of diagrams, and are kept as independent evidence and for the comparison maps they construct.
- **Decomposition of diagrams** (C3), Diag((Γ, x : A), C) ≃ Diag(Γ, C) ×_{Diag(∂D, C)} Diag(D, C): **proved** as an isomorphism onto the strict pullback at every level for every finite Γ (the cylinder contexts exist by chapter 5). For globular Γ it is an **isomorphism of CaTT models**, compatible on the nose with composition and every higher operation (Proposition D, `notes/free-objects-proofs.md` §2.4). For strong-Steiner Γ the compatibility holds up to coherent invertible cells. For other Γ each operation is compatible separately, and the higher coherences are open (ledger C3, item C3a-ng).
- **Lifting** (C3 (L)): unconditional at every level.
- **Invertibility of the lift** (C3 (I)): proved semantically (independently checked). Its kernel form, and with it boundary restriction as an ω-equifibration (C3b), is conditional only on the soundness of (LIFT≡) (ledger C3, not pursued because nothing uses it; `notes/limits-free-soundness.md` §11.6, §11.9).
- **Conservativity** (C5), cells of ⟦Γ⟧ between CaTT terms are exactly CaTT terms: non-collapse half **proved** under P (strict cartesian model) and under L (strict Gray model 𝔖, Prop. 5L, argument level, independently checked); weak half by Proposition C5w (argued, independently checked), conditional on the existence table of `notes/limits-free-soundness.md` §3.3 (ledger E11).
- Agda: cylinder contexts for globular Γ and the depth-2 left-unitor naturality cell (ledger C7).

**Source.** `notes/free-objects.md` §2; `notes/free-objects-proofs.md`; `notes/limits-representables.md` §5.2 (R-A); ledger C3, C5, C7.

### 7.3 Attaching a cell (A2), derived

**Status.** The interderivability: **proved** (`notes/free-objects.md` §4.1, §3.3, with the decomposition property C3). The choice of form: **stated here** (S10).

### 7.4 Free object as a lax colimit of the point

**Status.** Semantically **proved** (`notes/limits-representables.md` §10.3). Syntactically, with the specified cocone: φ (family ⇒ cocone) exists in every dimension; the full equivalence is **proved** for graphs (machine-checked on 6 graphs) and in dimension 2 (ψ and one homotopy machine-checked on 9 shapes, the other on paper); level 0 holds for every globular Γ in every dimension (ledger B20, Lemma G); dimension ≥ 3 and the higher cocone morphisms are reduced by Proposition T (`notes/limits-free-soundness.md` §6) to argued steps, independently checked for globular Γ (`notes/limits-free-soundness.md` §11.8, §11.13; ledger B6, B20, B21). Since both sides are INIT instances (§7.2 Reading; chapter 6, §6.3 Reading), the statement reduces by the Morita lemma to an equivalence of the two contexts whose comparison cells are unitor coherences, which RC supplies (`notes/unified-engine.md` §5.3, "Consequence for §7.4"). The higher cocone morphisms disappear: they are INIT's levels on both sides. That context equivalence is not written out, and nothing uses it: (FREE) is an INIT instance and does not need this derivation. **Source:** `notes/specified-cones.md` §6.

### 7.5 Free objects and chapter 8's shapes

**Status.** Sound in Cat_ω (both are Θ). Exactness of chapter 8 with one sort: **proved** at argument level and independently checked, with amendment A1, the unit is terminal (`notes/one-sort-closed-structure.md` §7.2–7.3). Conservativity, including the exact criterion for hypothetical contexts: chapter 8, §8.5. The notation ⟦Θ⟧♭ in `notes/design-decisions.md` §4 means ⟦Θ⟧.

### 7.2, the reading as an initial model

**Reading (`notes/design-decisions.md` §7; ledger S23).** ⟦Γ⟧ is the initial model μ(Δ_Γ) of chapter 9, §9.3, where Δ_Γ is X with Γ placed in the multimaps ( ▸ X): an object variable of Γ becomes an operation x : ( ▸ X), a cell variable a cell between composites with target X. By A1 (chapter 8) these are the elements ⊤ → X. Since Δ_Γ is unbased and its sources are empty, its structures may be taken in the multimaps (L, –, R ▸ C), so ⟦Γ⟧ has its universal property also with other inputs beside it (chapter 9, §9.3, "Structures in multimaps"). Δ_Γ is a first signature. (FREE) is INIT-form, (GEN) is the generic model, LIFT₀ is INIT-J1 with J2, and LIFT_n is INIT's level n through the cotensor [⟦Dⁿ⟧, C]: a Δ_Γ-model in that cotensor is an n-cell of Diag(Γ, C), shaped by the cylinder Γ ⊗ Dⁿ (`notes/unified-engine.md` Corollary U4.2 and Lemma U4.5, argument level). The rules of this section are the derived forms a user writes. This chapter comes before chapter 9 for exposition only. Agda: `Binder/FreeAsInit` (free objects as INIT terms), and INIT's formers as terms of the earlier binder, `Binder/BrepInit`.

### 7.3, why the object of a context is the form

**Why A1 is the form.** `notes/free-objects.md` §4.4 compares A1 (one object per context) and A2 (initial object plus one-cell attachment). The comparison turns on one structural fact: **A2 = A1 + pushouts along boundary inclusions**, and with general pseudo pushouts the two are interderivable, A1 being the smaller addition. The kernel has pseudo pushouts: the colimit of a span at the labels `inv` (chapter 6, §6.3). R-A in ordinary mathematics (chapter 9) also uses A1's form; there R-A and R-A⁺ are instances of the initial-model rule INIT (§9.3), and every free object ⟦Γ⟧ of A1 is one (§7.2, Reading). So the spec takes A1, itself an INIT instance, as the form and derives ATTACH. Chapter 8's shapes ⟦Δ⟧ are these free objects (§7.5). This is **stated here**, by that argument, and recorded in `notes/free-objects.md` §4.4 (ledger S10).

## Chapter 8. Closed structure: the Gray biclosed rules

### 8.0 What this chapter adds to the rule of §9.3

**Status.** Argument level. Items 2–3 and the planar pasting contexts of §8.1 are stated under the one coherence rule of chapter 3, §3.2 (sources `notes/invertible-cells-by-coherence.md`, `notes/one-pasting-rule.md`; checked in `notes/reviews/invertible-cells-by-coherence-planar-check-2026-12-23.md` and `notes/reviews/one-pasting-context-check-2026-12-23.md`). The statement above and Lemma R: independently checked, amendments (M1)–(M4) applied (`notes/archive/reviews/chapter8-brep-2026-12-16.md` §2). Theorem N: re-checked at argument level in the model of ∞-groupoids (review, Addendum A.1). The derivation of p and the shape-pair row (item 3 (iv), note §7.9): independently checked; since 2026-12-23 it takes κ_j's inverse from item 3 (iii) instead of the former clause (a′). Derivability of the cut goals at levels ≥ 1 rests on "Cells of maps into a limit" of §9.3 (ledger S52(b)); their soundness does not (§8.3). Agda: the templates of §8.3 (`Gray/Biclosed`); the translation of the universal multimaps and goals into the terms of the earlier binder (`Binder/Brep`) is open (ledger S40(e)).

### 8.1 Judgments

**Status.** **Agda-checked** (`archive/agda/src/CaTTExp/Gray/Biclosed/Syntax`, `Typing`: formulas, multimap types, cell types with a gap and a mode, a checker; the boundary-comparison term `glue` has a stated typing rule standing for an L composite not derived in Agda; its boundary comparisons must sit at the gap of the level they are glued to; Theorem S holds in Agda with inv read as strictly invertible, `Gray/Biclosed/Inv/Soundness`). One sort in Agda: `Gray/Biclosed/OneSort` (kernel instances with no sort condition, closed under substitutions whose object part is shp-free; the step-4′ instance accepted; A1's carrier fact in the poset model: the unit is the one-point poset), and the here-node check of the operation symbols mm and mmc does not ask for data-sortedness (`Binder/Multimap`); shapes in their types are Agda-checked on instances (ledger S26m (3); that every admitted ⟦Θ⟧ is typed ⋆, and the presupposition law of that signature, are open: S26m (3b), S77), for the shapes generated from the disks by Θ ⊠ D⁰, D⁰ ⊠ Θ, Θ ⊠ D¹ and D¹ ⊠ Θ (iterated) whenever the Gray cylinder construction returns a context: in `Binder/OneSignature` the type of mmc may mention such a ⟦Θ⟧, read as INIT's free object μ(Δ_⟨Θ⟩) on the shape's pure context (`Binder/MultimapCells`' `CellsConstruction` is parametric in which shapes are admitted and their objects); the data of ⟦D⁰⟧ ≃ ⊤ is checked there (both maps and both 2-cells well typed: e ; ! ⇒ id by `uni`, id ⇒ ! ; e by INIT's uni_0; that the 2-cells are invertible is not checked); a tensor Θ ⊠ Θ′ in which neither factor is D⁰ or D¹ (e.g. D² ⊠ D²) waits on a pure context for it (ledger D3). `SortDisc` and `ShapeRow` encode a two-sort variant and are not used by the kernel. **Source:** `notes/closed-structure.md` F.7.4 §1.

### 8.3 Rows, cuts and directed cuts

**Status.**
- Soundness and exactness: **proved** (verified researcher answer, `notes/conjectures/answered/gray-biclosed-coherence-r3-2026-11-20.md`, Response 2). Lemma GB-ext (element generators, shapes as bound arguments, the L shape base through its interpretation): **proved** at argument level and independently checked (D7c, closed). Soundness of the combination depends on L's soundness in Cat_ω (E11).
- Lemma GB-dec, the templates, `admit?` sound and complete, `no-reverse` and `dir-needs-dir` for the template relation: **Agda-checked** (`Gray/Biclosed/Templates`). Every row, gap, mode and n gives well-formed contexts and goals: **Agda-checked** (`TemplatesTyped`, D7f). Closure under substitution: **Agda-checked** (`Subst`, `Instances`, D7e; for one-sort kernel instances under shp-free substitution `OneSort.oinst-subst`; a two-sort variant in `SortDisc`). Soundness in every model of the abstract interface, with a nontrivial poset model: **Agda-checked** (`Soundness`, `PosetModel`). No reverse cell for the generic directed contexts: **Agda-checked** (`D7g`).
- Not pursued: no reverse cell for directed **instances** in Agda beyond the generic `d7g` (D7g, D7g-link, C5b′; nothing uses it); the ∞-categorical initiality stays on paper. The main checker (`checker/`) implements a slice of the multimap judgment: types, universal multimaps, planar substitution, and the n = 0 goals of the left, right, pair and unit rows (`notes/kernel-checker.md` K14). The rest of the judgment is ledger S73(c).

**Source.** `notes/closed-structure.md` F.7.4 §2–4, §7; `notes/design-decisions.md` §3; ledger D7, D7c–D7g.

**Status.** Soundness: **proved** relative to C1′ (verified answer) and the locality-classes answer (verified); independent check passed (`notes/no-go-reexamined.md` §4.1). Agda: `Gray/Biclosed/ProdMarked.agda` (binary, L and R empty, no shape input, 1-truncated, independently reviewed): (×-out) as `MixRow`, the graded clauses, the derivation of FunSetsLoc's graded row (`clauses⇒graded`), and F8 at every pair from the marked residual (`ExpMix`). Block gaps, cuts at every gap and the cell-level reading are not in Agda (ledger S64(c⁗)(v)).

### 8.5 Conservativity over L

**Status.** **Proved** at argument level, from C5⁺, which is part 1 of the canonicity theorem (`notes/canonicity-new-kernel-assembled.md` §0.2, argued and read). The rest of this paragraph is older. Soundness of the whole kernel (E11) gives only that a derivable cell between two terms over Θ comes from a term. That every derivable cell of ⟦Θ⟧ is connected to a term by a derivable invertible cell needs a gluing argument for the whole kernel, of the kind used for chapter 8 alone in the semantic form above (`notes/reviews/kernel-soundness-2026-12-22.md` §7). The semantic form is independently checked (`notes/one-sort-closed-structure.md` §7.3). **Source:** `notes/one-sort-closed-structure.md` §2, §7.

### 8.7 Dualities

**Status.** The mirror's action on the rows: **Agda-checked** (`archive/agda/src/CaTTExp/Gray/Biclosed/Mirror.agda`: `mirRow-invol`, `H-mir`, `B-mir`, `rmap-mir`, `rowsOf-mir`, no postulates). The action on directed cuts, boundary comparisons and shape restrictions: **stated** (argued in the note). The core classification it relies on: chapter 2, §2.7. **Source.** `notes/closed-structure.md` §D.5; ledger D8.

### 8.8 Free objects and shapes: one sort

**Status.** Soundness: **proved** (Cat_ω). Exactness for one sort: **proved** at argument level, independently checked (`notes/one-sort-closed-structure.md` §7.2–7.3). Conservativity: §8.5. Agda: `Gray/Biclosed/OneSort` (one sort); a single ⊤ that is lim_ε, recognised by INIT: `Binder/OneTop`.

### 8.0, the adopted statement, with the derivations of items 2 and 3

**Statement (ledger S40; `notes/chapter8-brep.md` §3, §7).** The rule of chapter 9, §9.3 is read in the multimap judgment (lists as carriers of a structure of a cone, and multimap entries). Then:
- ⊗ and the unit I are initial models, U ⊗ V := μ(X, m : (U, V ▸ X)) and I := μ(X, x : ( ▸ X)); \, / and \ᵐ are last structures, with lists as apices (they represent multimaps with one fixed input; they are not limits, and their content is Gray closedness), A\C := ∀(e : (A, Φ ▸ C)), C/A := ∀(e : (Φ, A ▸ C)), A\ᵐC := ∀(e : (A × ⟪Φ⟫ ▸ C));
- the universal multimaps m, tt, e^ℓ, e^r, e^m (§8.2) are their generic models and legs;
- every row of §8.3 at every slot except the shape-pair row, with its (GB-cut) and (GB-dcut) goals, is derived from the universal property at empty L and R, curried through \ and / (Lemma R of the note, argument level); the unit row at ⊤ uses A1 and (×-out) uses C1′. A shape input to the left of the row's input is curried into the target, and its directed goal is a factorization with prescribed faces, corrected by the boundary comparisons of §8.3.

What the chapter adds beyond that rule:
1. the multimap judgment, with planar trees as a second kind of pasting context of the one coherence rule, so that composition of multimaps is a coherence (§8.1), and shape inputs (§8.1). Some primitive with a two-argument universal property is necessary: no object built without chapter 8 can be A\C, and no unary cone-shaped representability statement can define it (Theorem N of the note, argument level, relative to weak soundness of L; an (exp)-style unary rule for A\ᵐC is not excluded);
2. one operation for products. For objects A₁, …, Aₙ, n ≥ 0, let P(A₁, …, Aₙ) := μ(X, m : (A₁, …, Aₙ ▸ X)), where m has `mix(P|Q)` at every cut of the list into two parts that are not empty.
   ```
   (prod)    A₁, …, Aₙ : ⋆      ⟹    Inv( P(A₁, …, Aₙ) → A₁ × … × Aₙ )
   ```
   So a product is the tensor with its mixed cells inverted. The map is the lift of the projections (A₁, …, Aₙ ▸ Aᵢ), which discard the other inputs by the case n = 0, so the cases are read in order of n. **A1** is the case n = 0, the map I → lim_ε = ⊤ (the unit is terminal). **C1′** is the case n = 2, the map μ(X, m : (A, W ▸ X) mix(A|W)) → A × W (the product row (×-out)). The case n = 1 is derivable. The results are the two entries of Inv of the map. In C1′, mix(A|W) on m stands for the two entries of Inv(□_m). The witness `const` of chapter 3 is gone. C1′ is kept because two wanted results use it: the arrows of A\ᵐB are the natural transformations given by components with invertible naturality squares, and functors into a groupoid form a groupoid, through U ⊗ ⟦D¹⟧ ≃ U × ⟦D¹⟧ (`notes/full-by-image.md` §5);
3. **Invertible cells are central. This is derived, not a rule.** The type a ≡ b between parallel multimaps has no gap. For c : a ≡ b and any gap g, |c|_g is the instance of (coh) over (x, y, c : x ≡ y) at x →_g y: (E) contracts y := x, c := refl_x, and the type becomes x →_g x, whose value is an identity (§8.1). So an invertible cell θ in gap g, with (c, d) : Inv(θ), has the cell |c|_{g′} in every other gap g′. *Until 2026-12-23 this was a clause of (SLOT-coh), called (CEN). It then followed from the identity of a multimap at every gap. Under the one coherence rule it is the definition of |c| at a gap.* In the kernel with marks it was needed, because a mark says nothing about other gaps (`notes/residual-beta-gap.md`).
   - *What it needs:* that ≡-terms and |refl|_g at every gap have the value of an identity in the side condition (§8.1).
   - *Directed cells are not central.* Moving them would move a directed boundary (§8.3, B = C = D¹).
   - *Soundness:* for an ∞-groupoid K, X ⊗ K ≃ X × K ≃ K ⊗ X naturally and relative to sub-spaces ((Q), `notes/residual-beta-gap.md` §3.1). So a fully invertible cell at any gap is the same path in the core of the multimap object.

   *What it derives, in this order:*
   - (i) β at gap 2 as |c|₂, for the ≡-cell c of β₁, so the right residual has one native β;
   - (ii) the transport (GT) at every A;
   - (iii) the inverse λ_n of κ_n : C/⟦Dⁿ⟧ → lim_{(Dⁿ)°}(const C), with cancellations l, r of type ≡, and hence an element of Inv(κ_n), by the operation **(eqv)** at κ_n with λ_n as both inverses, eqv(κ_n; λ_n, λ_n; l, r) (chapter 3, §3.2). κ_n is the level-0 shape-input reading of e^r : (C/⟦Dⁿ⟧, ⟦Dⁿ⟧ ▸ C), followed by lim's Λ. The right residual by a disk is chapter 6's lax cotensor;
   - (iv) the mixed cells where two shape inputs meet: the multimap p_{Δ,Θ} : (⟦Δ⟧, ⟦Θ⟧ ▸ ⟦Δ ⊗ Θ⟧) with the shape-pair row (GB-probe). They follow from (tensor) (chapter 8, §8.0; until PR 3488 from its earlier form, (lift) at an arrow), which gives every pair (D¹, Dʲ), and from these every pair of disks (`notes/cells-of-structures.md` §5; `notes/reviews/cells-of-structures-ch8-uses-2026-12-23.md` §4). `notes/chapter8-brep.md` §7.9 is the older proof, with Λ on cells of cones given in transfor form. General pasting shapes reduce to disk pairs by Prop. P.
     - §7.9 uses κ_j only through its inverse data (Lemma EP), which (iii) supplies (and not through the element of Inv) (`notes/residual-beta-gap.md` §3.3).
     - In §7.9 the context comparison sits in the one hom 𝒦(⊤, C), where both contexts are strong Steiner one-cut extensions (R1 Thm 6.6). Each goal gap is reached by currying both data inputs away with the row that keeps it. (iv) and (lhom) are equivalent (§8.3).
     - Argument level, independently checked (`notes/archive/reviews/chapter8-brep-2026-12-16.md` Addendum 3), relative to chapter 6's horn form at every level (S77(e)), INIT's and the rows' higher clauses (S52(b)) and R1 Part VII.

   **No circularity.** The proof of (iii) uses only the item-1 rows: the right row's β₁, the left row, the right row's cut (GB-cut_{r,1}), INIT's higher clause, lim's β and L's `uni`, together with (ind) (derived from (coh)) and |–|_g at every gap. It never uses (iv). The order is: the item-1 rows, then κ_n's inverse data, then the shape-pair row and (GB-probe). **The derivation of κ_n's inverse must never depend on the shape-pair row or on (GB-probe).** If a row used by (iii) is ever re-derived through them, that derivation becomes circular.

   **What this replaces.** (a′) was an axiom that one family of canonical maps is invertible, and (CEN), which replaced it, was a clause of a side condition. Both are gone, and so are the label `inv` and the witnesses `data` and `const`. Now κ_n's inverse, the second gap's β (formerly a separate chosen cell, Agda's `betaTy`, with a tie law), the transport (GT) at every A and the shape-pair row are derived from the type ≡ and the other rows. Every use of κ_n's invertibility (§8.3's (lhom), closure under operations, FULL) takes the derived element of Inv(κ_n) (`notes/kernel-shortcuts.md` row 6).
4. pseudo gaps, `mix`, which are a definition (§8.1). The former primitive input, the two connections (CONN), is dropped (§8.1).

§8.2–8.3 state the universal multimaps, rows and templates in the form a checker uses, as chapter 6 does for limits.

### 8.1, details of the judgments

- **Invertible cells.** The type t ≡ u of chapter 3 is formed at parallel multimaps too. It has no gap. An *arrow* t →_g u between parallel multimaps (X₁, …, Xₙ ▸ Z) has one: it is a cell at a shape input ⟦D¹⟧ in a gap g. As in chapter 3, §3.2, refl, |–| and Inv are definitions, not rules: refl_a is the instance of (coh) over the generic multimap a at a ≡ a; for c : t ≡ u and a gap g, **|c|_g** is the instance over (x, y, c : x ≡ y) at x →_g y; and Inv(θ) for θ in gap g is (c : t ≡ u, d : |c|_g ≡ θ). **The identity 1_a of a multimap a in gap g is |refl_a|_g**, a term in every gap. It is the coherence case over the tree with the one vertex a, since an identity mentions no gap. Its value is that of an identity, which exists in every model. The operation **(eqv)** of chapter 3, §3.2, turns inverse data, s with l : s ; θ ≡ 1 and s′ with r : θ ; s′ ≡ 1, into an element of Inv(θ). It is stated in **every gap**: s ; θ in gap g is the operation-case coherence of a tree with two cells in gap g (below). (Until the planar trees, composites of two directed arrows existed only in the last gap, and an inner-gap θ was reached through its currying, `notes/gaps-and-invertible-cells.md` §2. That lemma still holds, and is no longer needed.) The other operations whose results are entries of Inv apply in the gap in which their rule makes the cell. An invertible cell between multimaps can be moved between gaps: if (c, d) is an element of Inv(θ) for θ in gap g, then |c|_{g′} is the cell in gap g′.
  - *Two types over the same two cells.* Let α, β : t →_g u be arrows with the same ends. They are also multimaps (L, ⟦D¹⟧, R ▸ Z). α ≡ β over the arrow type t →_g u keeps the ends fixed. α ≡ β over the multimap type lets them move. These are different types: in the circle the loop and the identity are joined in the second sense, since the space of arrows [⟦D¹⟧, S¹] is connected, and not in the first. The index of ≡ says which is meant. Inv(θ), and every ≡ between arrows for which no index is written, is over the arrow type of θ, with fixed ends.
  - *Which cells change their gap.* An arrow between multimaps changes its gap as above. A higher cell keeps the gap of its boundary, until the boundary is moved.
  - *Use at a gap.* In the rightmost gap an invertible cell is the same as an extra slot all of whose cells are invertible. use_k and (T-fill) read the slot in any gap: a cell at a shape input whose output is C, with C's `grpd_k` datum (resp. its `trunc n` datum) and hom-dimension ≥ k (resp. level ≥ n + 1), is `inv` (resp. has fillers). The reading is admissible from the `grpd_k` cotensor datum at the last gap, for inputs on the left of the slot, for free shapes on its right, and at k ≤ 2; with a general object on the right it is derived through GT′ (chapter 3, §3.3), and it is sound because Cat_{k−1} is an exponential ideal for both Gray homs (`notes/grpd-k-cotensor.md` §4; `notes/collage-rule.md` §8.3 for the core). Ledger S49(f), S51(b)(2); `notes/vestigial-review.md` §10.
- **Pseudo gaps, `mix`** (ledger S53; `notes/no-go-reexamined.md` §1). Let t : (L, P, Q, R ▸ Z), where P and Q are consecutive nonempty **blocks** of inputs. Curry L and R into Z and merge the blocks by the pair row, so that t : (A, W ▸ Z). With the evaluations ev_A : (A/⟦D¹⟧, ⟦D¹⟧ ▸ A) and ev_W : (⟦D¹⟧, ⟦D¹⟧\W ▸ W), put

      □_t := sq(t; ev_A, ev_W),      the generating square of t ∘ (ev_A, ev_W) : (A/⟦D¹⟧, ⟦D¹⟧, ⟦D¹⟧, ⟦D¹⟧\W ▸ Z).

  *The square of two adjacent shape inputs.* Let m : (X, ⟦D¹⟧, ⟦D¹⟧, Y ▸ Z), with X one object. Put Z′ := Z/Y and curry Y and the second ⟦D¹⟧ by the right row, which gives m̂ : (X, ⟦D¹⟧ ▸ Z′/⟦D¹⟧). With the generating arrow η : 0 ⇒ 1 of ⟦D¹⟧ in the last slot, m̂ and the evaluation e^r : (Z′/⟦D¹⟧, ⟦D¹⟧ ▸ Z′) give two arrows between maps,

      α := m̂ ∘ ⟪X, η⟫ : m̂₀ ⇒ m̂₁ : X → Z′/⟦D¹⟧,        λ := e^r ∘ ⟪Z′/⟦D¹⟧, η⟫ : e₀ ⇒ e₁ : Z′/⟦D¹⟧ → Z′.

  The square of m is the Gray cell **α ⊗ λ** of chapter 2, an interchanger between maps X → Z′. For m := t ∘ (a, b) it is written sq(t; a, b). This uses the right row and (coh) only. It does not use the shape-pair row, which is derived later, so the statements of (C1′) and the label `mix` rest on primitive formers only (`notes/gaps-and-invertible-cells.md` §1). **t mix(P|Q)** means that an element of Inv(□_t) is given. It is a definition, not a judgment. It says that t inverts every mixed cell: the image of u_p ⊗ u_q along every pair of maps Dᵖ → ⊗P, D^q → ⊗Q with p, q ≥ 1. At a gap where the later block is a shape, it is `ps` of chapter 3, §3.4. A gap entry of a context stands for t and the two entries of Inv(□_t).

  *Lemma M* (`notes/object-mark-certificates.md` §5, checked). An element of Inv(□_t) gives one of Inv(sq(t; a, b)) for every a : (X, ⟦D¹⟧ ▸ A) and b : (⟦D¹⟧, Y ▸ W), because a and b are the evaluations cut along maps X → A/⟦D¹⟧ and Y → ⟦D¹⟧\W. So the rules for gaps are lemmas:
  - *(MIX-intro):* if sq(t; a, b) is `inv` for generic X, Y, a, b that t, A, W and Z do not mention, then t mix(A|W). It is the substitution of the evaluations for a and b;
  - *closure:* `mix` survives every cut into L, R, P or Q (a multi-input cut into a slot of P enlarges the block P; a nullary cut that would empty a block concludes nothing), and every cut along κ (below) has it;
  - *conj:* t mix(P|Q) and t ≡ t′ give t′ mix(P|Q), by (ind). The cell t ≡ t′ may sit at a shape input in any gap;
  - *cells:* for a k-cell α at a shape input, `mix` is Inv(□_α), read on the cell itself, with its slot inside the curried target, never on its endpoints alone. Pseudo endpoints do not give a pseudo cell: the hom is not locally full (C1″, `notes/conjectures/gray-vs-cartesian.md` researcher §7);
  - *source:* if every input of P has a `grpd_1` datum, then t mix(P|Q), and the same with Q in place of P. For P: every factor of □_t along that block is `inv` (use_1 on each input), so □_t is `inv` by (INV-fac). For Q: a map C → [I, C] that is an equivalence speaks about an arrow in the last slot only, so this is a theorem (`notes/groupoid-on-the-right.md`, checked in `notes/reviews/groupoid-on-the-right-check-2026-12-23.md`). It says that for a groupoid C the constant map C → ⟦D¹⟧\C is an equivalence too, and it follows from (COLL′) and (coll), which rest on (full) and descent, and from (eqv). One step, that the ends of ⟦D¹⟧ are monic, is a sketch (`notes/truncation-of-initial-models.md` §5.2). One `grpd_1` input in a longer block is not enough: with ⊤ in the block (⊤, A), closure at the point of ⊤ would make the universal (A, W ▸ A ⊗ W) pseudo, and every interchanger would be `inv` (`notes/reviews/proof-versus-spec-conditions-2026-12-23.md` §2, F1);

  **(CONN) is dropped.** It made the squares □_min and □_max of the two connections min, max : (⟦D¹⟧, ⟦D¹⟧ ▸ ⟦D¹⟧) invertible. No wanted result uses min and max (`notes/wanted-results.md`). The target clause, which rested on (EQ-pt), is dropped with L-× of chapter 9, §9.6: no wanted result uses it (`notes/ad-hoc-primitives.md` §2.1). `mix` is an abbreviation for the two entries of Inv(□_t), not a rule, and closure, conj, (MIX-intro) and source are lemmas, each a substitution or one coherence.

  *Soundness.* Inv(□_t) is read as chapter 3 reads Inv. That it says "t inverts every mixed cell" is the two-sided Lemma L with the collapses q_{k,1}, q_{1,k} and C1′. Completeness of the two Campion models (invertible iff the cell factors through σ_k), shared with (GRPD-intro), is cited: ORW arXiv:2603.11005 Lemma 5.23 for the coinductive one, and Remark 2.19 there with Gepner–Haugseng arXiv:1312.3178 Cor. 5.2.10 for the inductive one (`notes/marks-soundness.md` §2, F1 and F1⁻). `notes/no-go-reexamined.md` §1.6, independent check §4.5; `notes/reviews/mix-evidence-2026-12-22.md` for `conj` and *cells*. Agda: `Gray/Biclosed/MixIntro.agda` (the former rule with generic a, b, over an abstract interface, independently reviewed) and `Binder/GapMark` (the former gap mark).
- **Planar pasting contexts, and composition as a coherence** (`notes/one-pasting-rule.md` §§1–3; ledger S40(e1)). The coherence rule is chapter 3's, unchanged: Δ contracts along its listed cells of type ≡ to Γ₀, A[κ] = A₀[ρ] for a pattern (Θ, A₀), and (coh-β). This chapter adds a second kind of pasting context Θ₀ for the pattern, and the side condition over it. Chapter 1's pasting contexts are the case with one input.
  - *Planar pasting context.* A planar tree T, each vertex and each edge used once. Its edges are object variables x : ⋆. A vertex with inputs X₁, …, Xₙ and output Y is a globular pasting context Θ_v whose lowest cells are multimaps (X₁, …, Xₙ ▸ Y) and whose other cells all stand in one gap g_v, 0 ≤ g_v ≤ n. If Θ_v is a point, the vertex is one multimap and has no gap. The tree with no vertex is one object. The tree is read off the list of entries, as chapter 1 reads a pasting context off a list. Every well-formed order of the list is allowed (each entry after the variables its type mentions), as `slot_side` in `rocq/Core/Multimap.v` reads it. Two orders give the same tree, so the choice changes nothing; with one input the rule therefore agrees with chapter 1 up to the order of the list. A context that uses one variable on two vertices, as f does in f ; f, is not a tree: its coherences are instances, through ρ, of those over the tree with the copies named apart.
  - *The input word* w(T) lists T's inputs from left to right, where each vertex with cells puts its shape ⟦Θ_v⟧ in its gap. *Example:* f : (x, y ▸ z) with a cell β in its last gap, and g : (w ▸ y) with a cell α in its last gap, give x, w, ⟦Θ_g⟧, ⟦Θ_f⟧.
  - *What T pastes to.* τ_T composes the vertices, each read as a multimap with its shape as an input. When the shapes stand next to each other in w(T), after g objects, their tensor is one shape and τ_T is a **cell in gap g**, whose boundary is that of the total cell of Θ₁ ⊗ … ⊗ Θ_m, in the order of the word (chapter 2's Gray tensor). When there is no shape, τ_T is a multimap (X⃗ ▸ Z).
  - *The side condition over T.* **(operation)** A is the type of τ_T: (X⃗ ▸ Z), or s →_g t with ⟦s⟧ = ∂⁻τ_T and ⟦t⟧ = ∂⁺τ_T. **(coherence)** A is s ≡ t, or s →_g t with ⟦s⟧ = ⟦t⟧, and s and t each use every variable of T. Values are computed as in chapter 2: a map has a planar tree as its value, obtained by grafting, and a cell has a cell of the Gray tensor of the shapes. A term of type ≡ and an arrow |c| have the value of an identity, since cells of type ≡ are contracted before the tree is read (chapter 3, §3.2). *Decidable:* compute the values vertex by vertex, then compare them by chapter 2's test for ΣΘ₁ ∨ … ∨ ΣΘ_m. A coherence nested in s or t has its own tree T′, filled by a substitution ρ. Every vertex of T′ is kept: a vertex without cells counts as one whose shape is the point, standing in the gap where the shapes of its image under ρ stand (they stand together there, since they do in T). Composing such a vertex away before the value is taken would lose a factor. *Example:* over T = (f, f′ : (x, w ▸ z), α : f →₂ f′, k, k′ : (z ▸ u), β : k →₁ k′), the whiskering k ∘ f →₂ k′ ∘ f is a coherence over T′ = (h : (a, b ▸ c), m, m′ : (c ▸ d), β′ : m →₁ m′) at h := f, β′ := β. Its value is the cell (f, β) of ⟦Θ_f⟧ ⊗ ⟦Θ_k⟧, and composing h away first would leave only β (`notes/reviews/decidability-new-kernel-check-2026-12-23.md`, C3).
  - *One input.* The tree is a chain of vertices Θ₁, …, Θₙ, all in the last gap. The word is x₀, ⟦Θ₁⟧, …, ⟦Θₙ⟧, so the shapes always stand together, and Θ₁ ⊗ … ⊗ Θₙ is 𝔉(ΣΘ₁ ∨ … ∨ ΣΘₙ) in its own order. So the side condition is chapter 2's, and the rule is the ordinary one, literally when the list is in chapter 1's order and up to that order otherwise.
  - *Composition is a coherence.* For f : (L₁, X, L₂ ▸ Z) and g : (Φ ▸ X), **f ∘ ⟪L₁, g, L₂⟫** is the operation-case coherence of the tree with the two vertices f and g, at the type (L₁, Φ, L₂ ▸ Z). ⟪L, g, R⟫ is notation and not a former. The identity of x is the operation case of the tree x. The terms of a pattern are variables and coherences, as in chapter 3, so no list of allowed heads is needed. A map into ⟪Y₁, …, Y_k⟫ with k ≥ 2 is a map into the tensor, so its tree has the universal multimap of ⊗ (§8.2) as its root.
  - *Object types.* X → Z between objects is the multimap type (X ▸ Z). An arrow t → u between cells is a separate case, the cell type of chapter 1. (X₁, …, Xₙ ▸ Z) is a type former of its own.
  - *Cells of type ≡ between objects* are allowed in a planar context and are contracted as in chapter 1, as in x, y, c : x ≡ y ⊢ y ≡ x: the pair (Y, c) ranges over a contractible space also when Y is an input of a multimap. They stay excluded from signatures and cones.
  - *The former conditions are cases.* "A directed cell only at a vertex with no input to its right" is the type in the last gap. "Linear" is that a tree uses each vertex and edge once. "The operation case needs a single tree" is that a tree has one root. The exception for the cells of one multimap in an inner gap is a tree with one vertex. The identity 1_a and |c|_g in every gap are the coherence case, which mentions no gap. A script compared the rule with the former conditions on 35 839 contexts: everything the former conditions accepted is accepted, in the same gap (`tools/planar-pasting/reading_word.py`).
  - *What is new:* total cells in inner gaps, such as the composite of α : a →_g b and β : b →_g c in any gap g. What stays refused: exchange of inputs, an unused variable, the reverse interchanger, two parallel directed cells, a loop left after contraction, and shapes that do not stand together, for example an oplax cell followed by a lax one.
  - *It adds no strength* (`notes/one-pasting-rule.md` §3, Proposition 1; argued, read in `notes/reviews/one-pasting-context-check-2026-12-23.md`). The instances with directed cells follow by currying from the rule with one input, the instances over trees without cells, the left and right rows with the rule for maps, (shape), induction with (coh-β), and (A1). Curry away the objects before the shapes with A\– and those after them with –/A. The vertices then form a chain of one-input maps, in the order of the word, with each Θ_v in the last gap. Subtrees without cells are composed into their vertex first. The ends are moved all at once along the β cells, since the entries are variables. A cell of maps into a residual is a map out of (W, ⟦Dᵏ⟧) by (shape), with its ends corrected by uniqueness, which uses no directed planar instance (`notes/higher-from-lemma-u.md`). It uses (shape) with boundaries that are terms, since the prescribed ends of each curried cell are the curried variables made before it.
  - *The unit.* (A1) stays a closed operation (§8.0 item 2), as the length-0 case of "a product is the tensor with its mixed cells inverted". So the side condition mentions no limit. The alternative, a unit case in which an input ⊤ counts as no input and the empty context pastes to ( ▸ ⊤), is `notes/one-pasting-rule.md` §4. It is not adopted, since no law of weakening is known that has to stand inside a pattern.
  - **Optional extension, not in the kernel: cells of type ≡ between composites (the rewriting form).** An entry with both ends composites, such as the square c_f : eₓ ; f₁ ≡ f₀ ; e_y of a cylinder, is not contracted. The extension reads such entries as rules between planar trees, oriented by the lexicographic path order with no critical pairs, and asks for equal normal forms. Its soundness rests on Claim D, a homotopical Squier theorem for planar operads, proved at argument level (`notes/conjectures/answered/planar-operad-squier-{comparison,branchings}-2026-12-22.md`) and checked (`notes/reviews/planar-operad-squier-{comparison,branchings}-check-2026-12-22.md`). Its uses, the cylinder and (HR), are built from the kernel forms (S96). The three-head paste of (HR) still applies, with N an instance at p : a ≡ b (`notes/reviews/invertible-cells-by-coherence-planar-check-2026-12-23.md` §4).

`nest`, `unit`, `swap`, their reverses, their inverse laws and every higher coherence between them are coherences over trees without cells. ⟪L, |c|, R⟫ for c : α ≡ α′, with its functoriality and the naturality of the laws in α, is a coherence after contracting c. A directed α in any slot is a cell in the gap in which its shape stands in the word.

**What is derivable.** Every instance over a context with cells of type ≡ is, after contraction, an instance over a tree, with identity values for those cells. This covers the heads at coherences that the label `inv` was formerly kept for: the pentagon with W(α) in a slot, α an associator, has the value of W at an identity (`notes/reviews/invertible-cells-by-coherence-planar-check-2026-12-23.md` §3).

*Soundness.* Over a tree without cells: the operad presented by the tree has discrete operation spaces, by L's argument with the free planar multicategory as the device, checked in `notes/archive/reviews/slot-coherence-check-2026-12-22.md` and `slot-coherence-cells-check-2026-12-22.md`. With cells: by the currying above, from chapter 2's soundness. Contraction is an equivalence of contexts. The extension's rewriting test implies it by Claim D, a homotopical Squier theorem for planar operads, proved at argument level (`notes/slot-coherence.md` §2.6; `notes/conjectures/answered/planar-operad-squier-prompt-2026-12-22.md`). **Cylinders and spans are not a rule.** *(Removed 2026-12-23, ledger S96.)* The tensored form (SLOT-coh⊗) over Π ⊗ J, formerly here, was used only by the canonicity proof, for the comparison cells (HR) of the span translation. Every such cell, at every shape the translation uses, is built by the translation itself. It uses only coherences over trees, (CYL-ind) with comp, and `coh`, by a sweep over the nodes. The argument is checked independently (`notes/hr-without-a-rule.md` §§2–2.7; `notes/reviews/hr-without-a-rule-check-2026-12-23.md`). The class 𝒮 of shapes and the closed formula P ⊗ J ≃ P × |J|^⊔ stay as facts about the proof (`notes/slot-coherence.md` §2.7, `notes/kernel-soundness.md` §41.3). Sources: `notes/one-pasting-rule.md`, `notes/slot-coherence.md`. Agda (of the rule before planar trees): the bare form and the `inv`-cell form, with `nest`, `unit`, `swap` and `sc` (R nonempty) checked as instances (`Binder/SlotCohSide`, `Binder/BrepMMSlotCohExamples`), and the former in `CaTTExp.Kernel`. The rewriting form is in Agda too, with the cylinder checked in the binder and in the kernel (`BrepMMSlotCohExamples` §6, `KernelSlotCohExamples.cyl-kernel`). Rocq: trees without cells, with contraction, in `rocq/Core/Multimap.v`, `PlanarCoh.v` and their examples, with planar substitution still a former; the input word and cells in gaps are not yet ported. The directed form, and cylinders of contexts with cells (which need 3-cell fillers of critical pairs), are not (ledger S40(e1)). Both checkers already work this way (`Gray/Biclosed`'s `comp`, `Binder/BrepMMSlot`). A judgmental planar substitution, as opposed to a coherence, would force a strictly associative model of the Gray multicategory (`notes/reviews/multimap-interpretation-2026-12-22.md` §1) and is not used. An L substitution σ : Θ′ → Θ restricts a shape input along ⟦σ⟧, so composition inside a one-hole hom is L's coherence with its side condition (computed in 𝔉, chapter 2, §2.2).

### 8.2, notes on the universal multimaps

A\ᵐC is the **marked residual**, the left residual restricted to the multimaps with a pseudo gap. Its cone entry is e : (A × ⟪Φ⟫ ▸ C), out of the product, so it carries no label. By C1′ a map out of A × W is a multimap (A, W ▸ C) with an element of Inv of its square, so this is the same object as the former one with the label `mix(A|Φ)` at the gap, and the marked evaluation inverts the mixed cells. In Cat_ω it is the cartesian Fun(A, C), a sub-object of A\C that is not locally full (C1″).
Δ ⊗ Θ in (GB-probe) is the Gray tensor of contexts (chapter 5, §5.3), and p is its pair of inclusions. p and the shape-pair row are not rules of the kernel, and they are derived in §8.0 item 3 (iv). The derivation of κ_n's inverse never uses them. They are listed here because the other rows and (MIX-intro) use them.
tt is the unit's point: ⊤ is the unit (§8.1), and a row removes an input by precomposing with a nullary multimap, so some nullary multimap into the unit is needed. The point of ⟦D⁰⟧ is derived as pt := η_x ∘ tt : ( ▸ ⟦D⁰⟧), and the unit row at ⟦D⁰⟧ is derived from the unit row at ⊤ by transport along ⟦D⁰⟧ ≃ ⊤ (`notes/chapter8-brep.md` Prop. U, Lemma EP with §7.3; independently checked, ledger S49(f)). The Agda `Gray/Biclosed` encodes the unit's multimap as pt at ⟦D⁰⟧, equivalent by that derivation.

### 8.3, rows and cut goals in the form a checker uses

**Rows.** Each row of this table states one universal property: the restriction r : H → B between multimap types, which composes with a fixed multimap of §8.2, is an equivalence. "The pair row" is the universal property of ⊗, and so on.

| Row | H | B | r(x) |
|---|---|---|---|
| pair at slot i | (L, U⊗V, R ▸ Z) | (L, U, V, R ▸ Z) | x ∘ᵢ m_{U,V} |
| shape pair at slot i | (L, ⟦Δ⊗Θ⟧, R ▸ Z) | (L, ⟦Δ⟧, ⟦Θ⟧, R ▸ Z) | x ∘ᵢ p_{Δ,Θ} |
| unit at slot i | (L, ⊤, R ▸ Z) | (L, R ▸ Z) | x ∘ᵢ tt |
| left evaluation | (Φ ▸ A\C) | (A, Φ ▸ C) | e^ℓ ∘ (1_A, x) |
| right evaluation | (Φ ▸ C/A) | (Φ, A ▸ C) | e^r ∘ (x, 1_A) |
| product at slot i (×-out) | (L, A × W, R ▸ Z) | (L, A, W, R ▸ Z) with mix(A\|W) | x ∘ᵢ κ_{A,W} |
| marked evaluation | (Φ ▸ A\ᵐC) | (A, Φ ▸ C) with mix(A\|Φ) | e^m ∘ (1_A, x) |

For the last two rows, B is the space of multimaps with a pseudo gap: the ball b of (GB-cut) and the cell b of (GB-dcut) come with an element of Inv(□_b), read on b itself (§8.1, *cells*). κ_{A,W} : (A, W ▸ A × W) is the comparison of §9.6, given by ×'s `uni` from the projections. (×-out) has no premise on A, W or Z.

A shape input in Φ stays in its gap: a cut never moves a directed shape input past the bound object.

**(GB-cut_{ρ,n}), for a row ρ and n ≥ 0.** The generic context Ctx(ρ, n) has a fresh object variable per formula of the row; b, an invertible n-ball of operations of type B; u, an (n−1)-sphere of type H (empty for n = 0); and a, the boundary comparison r(u) ⊨ b|_∂ (empty for n = 0). Admissible goals:
- **c_{ρ,n}**: the n-ball of type H with boundary u;
- **ε_{ρ,n}**: the invertible (n+1)-cell of type B from r(c_{ρ,n}) to b, pasted with the boundary comparison a.

At n = 0, c is currying (or factorization) and ε : r(c) ⊨ b. At n = 1 with b constant, the rule connects two lifts of the same b, which is uniqueness.

**(GB-dcut_{ρ,k}), for k ≥ 1 and a shape input ⟦Dᵏ⟧ at a fixed gap.** The generic context has the row's object variables; parallel u⁻, u⁺ of type H at ⟦Dᵏ⁻¹⟧ in that gap; b of type B at ⟦Dᵏ⟧ in the same gap; boundary comparisons a^± : r(u^±) ⊨ b|_{∂^±} agreeing on the common boundary. Goals: d of type H at ⟦Dᵏ⟧ from u⁻ to u⁺, and an invertible comparison r(d) ⊨ b relative to a^±.

**Orientation.** The only directed goal is d, and its direction is inherited from the hypothesis b. No template has a directed goal oriented otherwise, so the rules admit no reverse cells.

**Side condition and decision procedure.** A goal is admissible iff, up to renaming of context variables, its context and type are one of the templates. Lemma GB-dec: the templates form finitely many families indexed by (row, slot, gap, n or k), bounded by the goal's size; matching is a finite comparison up to a bijection of variables; ε and comparison goals are tested by building r(c), with no search; restrictions along ⟦σ⟧ call L's side condition, decidable in every setting. Deciding whether an arbitrary sequent has *some* derivation is undecidable (r3 item 38), and the kernel never asks it.

**Example.**
- Fun^lax(C, D) for C the walking span is C\D, with evaluation (C, C\D ▸ D). A lax transformation α between F, G : B → C\D is (B, ⟦D¹⟧ ▸ C\D), which corresponds by the left row to (C, B, ⟦D¹⟧ ▸ D).
- The naive bijection (B ⊗ C, ⟦D¹⟧ ▸ D) ≅ (B, ⟦D¹⟧ ▸ C\D) is **not** derivable: the left row keeps the shape input after C. This matches the counterexample at B = C = D¹ that makes the naive all-levels rule unsound.
- In the context (h : (Q, X ▸ Z)), no template has the reverse of a square at a shape input as its goal.

**Semantics.** In Cat_ω, ⊗ is Campion's Gray tensor and \, / are its two closures (arXiv 2311.00205); the shape base is the Gray maps between pasting shapes. Every template is sound by Response 2's extension lemma (a row is an equivalence iff every relative disk lifts). **Exactness:** the free model is initial among models under the lax-grid shape base, with one sort and the terminal unit (Response 2, theorem (3), re-run for one sort in `notes/one-sort-closed-structure.md` Theorem S40(a)′ with amendment A1, independently checked); naming c and ε is that reflection.

**The product rows (chapter 9, §9.6; ledger S53).** (×-out) and the marked evaluation are rows like the others. They hold because × is ⊗ with its mixed cells inverted (C1′), so maps out of A × W are the multimaps (A, W ▸ Z) with a pseudo gap. Weakening, (L, ⊤, R ▸ Z) ≃ (L, R ▸ Z), is the unit row itself, since the unit is ⊤ (one sort, §8.1). With these rows, function sets are A\ᵐB and F8 is derived at every pair (§9.6). Without them the kernel has no projection out of ⊗ (graded countermodel, `notes/ordinary-math.md` Theorem 6.4).

**Semantics of the product rows.** (×-out) at every gap: by the left and right rows, (L, A × W, R ▸ Z) ≃ (A × W ▸ L\(Z/R)), and C1′ with target L\(Z/R) says maps A × W → X are exactly the maps A ⊗ W → X that invert the mixed cells (`notes/conjectures/gray-vs-cartesian.md`, researcher proof verified). The marked evaluation: representing the marked multimaps gives Map(X, A\ᵐC) ≃ Map(A × X, C), so A\ᵐC is the cartesian Fun(A, C) by Yoneda, and its r-cells are the strong ones of C1″ (the mark tests boundary faces too). **Model scope:** C1′ is proved for the inductive Cat_ω and every finite n (Campion's cube density), and holds in the coinductively complete model by transfer through its reflector (Campion Thm 3.14, Cor. 3.15).

### 8.4, derivations

All of these are derived, none primitive:
- **(lhom):** [Θ, C] := C/⟦Θ⟧, the lax cotensor for shape diagrams. `notes/internal-hom.md` §5.1 states (lhom) for maps out of free objects (Δ ⊳ C), and chapter 6, §6.5 defines a lax cotensor as a limit. Both agree with C/⟦Θ⟧: at level 0 (maps W → –) by derivation, since under one sort (§8.1) all three represent the same functor on maps; at higher levels because the comparison κ_n : C/⟦Dⁿ⟧ → lim_{(Dⁿ)°}(const C) is `inv`, by the inverse data of §8.0 item 3 (iii), which is equivalent to the shape-pair row, the kernel's mechanism for mixed cells (two shape inputs meeting), and derives it (`notes/chapter8-brep.md` §7.8–7.9; ledger S49(f)). Abstraction restricts φ : (⟦Δ⊗Θ⟧ ▸ C) by the shape-pair row to (⟦Δ⟧, ⟦Θ⟧ ▸ C) and applies c of the right row at n = 0; β is ε at n = 0; η is c at n = 1; naturality in Δ and C are n = 1 instances.
- **B ⊗ ⟦Θ⟧** (`notes/closed-structure.md` E.2; Θ is a free object): u_B := c_{right,0}(m_{B,⟦Θ⟧}), h♯ := c_{pair,0}(e^r ∘ (h, 1)), and its uniqueness is the n = 1 pair row. ⟦Δ⟧ ⊗ Θ ≃ ⟦Δ ⊗ Θ⟧ because both represent the same operation space.
- **Shape absorption** and **E.1's warning:** (B⊗C, ⟦Dᵏ⟧ ▸ D) ≃ (B, C, ⟦Dᵏ⟧ ▸ D) by the pair row, and the right row curries C together with the shape input, giving (B ▸ D/(C ⊗ ⟦Dᵏ⟧)).
- **(A\C)/B ≃ A\(C/B):** canonical but not literal; both represent (A, Φ, B ▸ C).
- 2-functoriality of A ⊗ – on lax cells and of – ⊗ B on oplax cells.



### 8.5, the exact statement

**Statement (one sort, Proposition S40.1 of `notes/one-sort-closed-structure.md`).** Assume C5⁺: for every pasting context Θ, the comparison F(Θ) → N⟦Θ⟧ is an ω-weak equivalence, where F(Θ) is the free CaTT model on Θ and N⟦Θ⟧ the CaTT model of closed derivable cells of the hom 𝒦(⊤, ⟦Θ⟧) (ledger C5, for chapters 1–9). In dimension 0 this says that the maps ⊤ → ⟦Θ⟧ are the images of CaTT terms over Θ up to invertible cells. In higher dimensions it cannot be put that way, because the ends of a cell need not be of the form t[η] (`notes/reviews/kernel-soundness-desc-gluing-2026-12-22.md` §3). With L-terms in place of CaTT terms it is false at Θ = D² ∨₀ D² (`notes/reviews/kernel-soundness-2026-12-22.md` §7). (C5⁺ is not a corollary of soundness and needs a gluing argument, `notes/kernel-soundness.md` §15). Then every pure judgment is connected by an invertible cell to the image of a CaTT substitution in the single hom: Σ_oΘ ⊢ σ : Σ_o(Δ₁ ⊗ … ⊗ Δₖ), fixing o and the carrier (Σ_o as in `notes/chapter8-brep.md` §7.9 step 1; the tensor's declared boundaries are chapter 5's templates read in that hom). The same holds for cells between pure judgments. So the pure judgments are exactly CaTT's in one hom, up to equivalence. They are **not** L substitutions Θ ⊢ σ : Δ₁ ⊗ … ⊗ Δₖ in general: for k = 1 and Δ₁ = D², the reverse interchanger is a map ⟦D²⟧ → ⟦D² ∨₀ D²⟧ and is not one (`notes/one-sort-closed-structure.md` §2).
- Semantic form, without C5⁺: for a signature whose generators all have outputs in 𝒜 (atoms, and X\T, T/X with T ∈ 𝒜), the free model's pure operation spaces are the shape base's (Theorem S40(a)′ part 3, by gluing along the nerve). This covers every pure context.
- **Hypothetical contexts (exact criterion, `notes/one-sort-closed-structure.md` §7.5, verified researcher answer).** For a context with hypotheses Σ, the pure operation spaces are the shape base's iff no hypothesis x : (F₁, …, F_k ▸ F) whose inputs are all derivable from Σ with shapes erased to I (Lambek calculus with unit and weakening) has a non-unit shape ⟦Θ⟧ in a positive position of F reached only through residual domains X that are themselves derivable. This is decidable for finite Σ. When it fails, the context derives a new point ⊤ → ⟦D¹⟧, as a hypothesis into a shape should (§7.4's x : ( ▸ ⟦D¹⟧ ⊗ A)). In particular every hypothesis with no positive non-unit shape in its output keeps the pure judgments L's (Theorem B there).

### 8.7, the mirror in detail

- **The mirror.** For K ∈ {odd, even}, (X ⊗ Y)^K ≅ Y^K ⊗ X^K. The mirror acts as follows:
  - a multimap (X₁, …, Xₙ ▸ Z) goes to (Xₙ^K, …, X₁^K ▸ Z^K);
  - A\C goes to C^K/A^K, and C/A goes to A^K\C^K;
  - m, e^ℓ, e^r and p_{Δ,Θ} go to m with swapped arguments, e^r, e^ℓ and p_{Θ^K,Δ^K};
  - a shape input at gap g goes to gap n − g, so a lax slot becomes an oplax one;
  - ⟦Dᵏ⟧ keeps its shape, with source and target swapped iff k ∈ K.

  The mirror maps the row table of §8.3 to itself, the vertex types H and B to their mirrors, and the restriction r to its mirror. Directed cuts go to directed cuts. Boundary comparisons go to boundary comparisons after inverting the reversed ones.
- **What breaks the symmetry is L.** A shape restriction along ⟦σ⟧ mirrors to the restriction along ⟦D_K σ⟧. That is a kernel restriction for every σ iff D_K is a symmetry of the core.
  - op is a core symmetry of L (chapter 2, §2.7), so the op mirror is a symmetry of L + biclosed rules.
  - (Under the studied uniform core only K = ∅ would be a symmetry; `notes/archive/uniform-l-alternative.md`.)
- **The total dual.** For K = all, written X°, (X ⊗ Y)° ≅ X° ⊗ Y° with the order kept (Ara–Maltsiniotis, Prop. A.20). It is the ambient duality with J = {2, 3, …}, which reverses cells of every dimension and keeps maps. A multimap (X₁, …, Xₙ ▸ Z) goes to (X₁°, …, Xₙ° ▸ Z°), A\C to A°\C°, and C/A to C°/A°. A shape input stays in its gap, so lax stays lax, and J is a symmetry of the core (chapter 2, §2.7). So the total dual is a symmetry of L + biclosed rules (`notes/kernel-soundness.md` S.3). It exchanges the two variances of fibrations (`kernel-summary.md` §7).
- **Other K** turn ⊗ into the twisted tensor ⊗_ε, which is not a formula. They have no action on the biclosed rules.

**Example.** Over L, the right curry of a lax transformation α : (B, ⟦D¹⟧ ▸ C) mirrors to the left curry of an oplax transformation of opposites, with the same derivation.

### 8.8, why one sort

**What this gives.** The following hold by definition: elements ⊤ → C are points ( ▸ C); maps out of ⟦Θ⟧ are shape diagrams (⟦Θ⟧ ▸ C); weakening is the unit row at ⊤; the projections out of ⊗ and the comparison κ_{A,W} come from it (chapter 9, §9.6); chapter 6's lax cotensor lim_{Θ°}(const C) and C/⟦Θ⟧ represent the same functor on maps (at higher levels through the shape-pair row, §8.4); and ⟦Δ⟧ ⊗ ⟦Θ⟧ ≃ ⟦Δ ⊗ Θ⟧ by the pair and shape-pair rows.

**Why.** A separate shape sort would duplicate every pasting shape and need a bridge rule per shape, a sort discipline on context entries, and a second ⊤ (ledger S26m). One sort keeps decidability (Lemma GB-dec: ⟦Θ⟧ is a syntactically recognisable form) and soundness in Cat_ω (shapes and free objects are both Θ there). Conservativity holds in the form of §8.5 relative to C5⁺, which a two-sort design would need anyway for its data copies of the shapes. Exactness is proved for one sort and independently checked, with amendment A1: the unit is terminal.

## Chapter 9. Ordinary mathematics

### 9.1 h-levels

**Status.**
- T-fill at level n + 1, T-inv and T-ctr are definitions; T-fill at levels ≥ n + 2 is a **sketch** (`notes/trunc-definable.md` §3), with only its algebraic step Agda-checked (`Locality/TruncDefined.agda`). `archive/agda/src/CaTTExp/Trunc/` **Agda-checks** all three for the presentation with primitive operation symbols, as coherences over fixed non-pasting contexts (F9). Closure under limits and homs: **proved** against the specified horn shapes, for every Γ whose horns exist (note level, F3, F3c).
- T-coprod, T-init, (T-hom-pt) over the core, (O-pd), and (O-init-g) and (O-colim) at k = 1: **derived** from (DESC) and INIT, read (the list above).
- T-graph for a graph of sets: **derived**, read (`notes/descent-and-what-it-gives.md` §§4.5, 4.8). (O-colim) and (O-init-g) at every k: **derived**, read (`notes/lost-results-still-wanted.md` §1).
- T-hom⁻ at n ≥ 1: its uses are served by (T-hom-pt) over the core. T-loc, the same as T-graph with some edges inverted, has no derivation in general, and no wanted result uses it.
- T-hom⁻: **paper only**. It is semantically sound (sketch). Without (GRPD-intro) and (TRUNC-intro) it is not derivable: if `trunc n` is read as "n-truncated groupoid" (and relative `trunc n` as "relatively n-truncated and conservative"), every other rule stays sound and T-hom⁻ fails at ⟦D¹⟧. So without T-hom⁻ not even ⟦D¹⟧ trunc 1 is derivable, and T-graph and T-loc, including their relativised forms, rest on it (proved, sketch; the 1-truncated version is in `CaTTExp.Descent.TruncGrpdModel`, which does not encode the relative premise; F10f, F10g). Non-admissibility is not claimed.
- Over L, the rest of this section holds as stated (§9.0 table).
- Open: F3b (Hedberg route), F3c.

**Source.** `notes/ordinary-math.md` §2; `notes/universe-free-principles.md` §3.3, §6a; ledger F3, F9, F10d, F10g.

### 9.3 Objects with a universal property: the first and the last structure of a signature / Signatures

**Sources with a colimit, a ⊗ or a nested initial model** can be written with `lim` sources only (`notes/signatures-reduced.md` §3).
- *A colimit in a source.* A map out of L ⊗ colim_Γ[γ] ⊗ R, or out of P × colim_Γ[γ] with P `lim`, is one entry for each object of Γ and one cell for each cell of Γ.
- *A ⊗ in a source.* A map out of U ⊗ V is a multimap.
- *A nested initial model.* For μΔ′(X) in a source, add the sorts and entries of Δ′ to Δ. *Example:* rose trees over A are μ(X, L, n : ⊤ → L, c : X × L → L, node : A × L → X), in place of node : A × List(X) → X. This is a rewriting whenever the boundaries of cells use μΔ′(X) only through its operations and its recursor.

### 9.3 Objects with a universal property: the first and the last structure of a signature / Coinductive objects

**Status.**
- **The rule is argued and read, and not machine-checked.** Soundness, last structures included: `notes/theorem-r-proof.md`, `notes/reviews/section-6-and-last-structures-check-2026-12-23.md` §4 (existence, for every allowed target), `notes/reviews/first-or-last-structure-check-2026-12-23.md`. It gives everything that the binder ∀Δ.Φ gave: `notes/reviews/binder-and-one-rule-check-2026-12-23.md` §§3, 6. (nat-β) determines (nat), Lemma U, "Composites": the same review, `notes/reviews/theorem-r-new-packages-check-2026-12-23.md` §6 and `notes/reviews/first-or-last-structure-check-2026-12-23.md` §8. Canonicity: `notes/canonicity-new-kernel-assembled.md` §10, `notes/reviews/canonicity-first-last-structures-check-2026-12-23.md`.
- Last structures with a target that is not `lim`, such as ⊤ ⊔ X, in the gluing that the canonicity proof uses: argued and read (`notes/canonicity-new-kernel-assembled.md` §12).
- Naturality of cells from (nat) for maps: argued and read (`notes/reviews/sheet-section-6-draft-check-2026-12-23.md` §2).
- *Machine-checked, for the earlier form with a binder:* INIT from it, 1-truncated over an abstract interface, `CaTTExp.HIT.LimFormInit`; binder kernel, `Binder/Brep`, `Binder/BrepCoh`, and INIT's formers on examples (`Binder/BrepInit`, `BrepInitExamples`, `BrepInitCohExamples`, `BrepInitCohComposite`).
- The widest sound decidable condition on signatures: not pursued (ledger S52(a): no design element needs a wider one).
- Soundness and maximality: **proved** (verified researcher answer). The answer states the theorem for any presentable category of carriers, "such as C, a slice, or the intersection of the specified marks", which covers several sorts over bases.
- **Not derivable** from finite limits, finite colimits and DESC: **proved** (verified researcher answer, `notes/conjectures/answered/universe-free-initial-models-r2-2026-11-22.md`). A model with full finite descent and DESC-tr (eventually-connected sequences of arrows of spaces) has no initial model for (X, a : A → X, l : X ×_{X×X} X → X). ℕ on its own *is* a theorem of DESC (ΩS¹ with Sattler–Wärn's sign construction), but which contexts follow from descent is undecidable (contractibility of finite complexes), so INIT stays one rule.
- The span translation: **proved**. The reification lemma for single coherences (HR) it needs is from a researcher answer, verified, with an independent review passed. It also uses the review-checked E5 r5 Appendices B1–B3, and it assumes SSC: prescribed-boundary fullness of ordinary CaTT on finite strong-Steiner contexts, which is RC_id(∞), settled in `notes/relative-coherence.md` (`notes/conjectures/answered/diagram-parametricity-r2-2026-12-14.md` Part III, `-r6-2026-12-15.md`; `notes/parametricity.md`; ledger S46).
- Over L: the rule and its examples are stated natively (lax cotensors, W ⊗ Dᵏ, strong morphisms). The span translation holds over L too (§9.0 row 9.3): (HR) is proved for the coherences of L, without relative coherence across objects. No rule depends on it.

**Source.** `notes/binder-representability.md`; `notes/universe-free-principles.md` §4; `notes/parametricity.md` (span translation); ledger F10, F10f, F10h, S46, S52.

### 9.4 Families, induction and the natural numbers

**Status.** Dependent elimination for shapes ⟦Γ⟧ and for ℕ: **proved** (note level). Over L it holds as stated (its cylinders are invertible).

**Source.** `notes/ordinary-math.md` §4; `notes/universe-free-principles.md` §3.3, §5, §6a; ledger F1, F10b, F10d, F10f, F10g.

### 9.5 Quotients and the integers

**Status.** Trunc_n's derived levels and the quotient's universal property: **proved** (note level).

### 9.6 Function sets

**Status.**
- (×-out), the lemmas for `mix` and the marked residual: **proved** relative to the verified answers (C1′; locality classes) and Proposition 9.3; independently checked (`notes/no-go-reexamined.md` §4.1).
- Non-derivability (two countermodels) and maximality: **proved** (note level). Soundness of each countermodel for every chapter-1–9 rule is at sketch level.
- Agda (1-truncated, over the abstract model interface): `Gray/Biclosed/ProdMarked.agda` (binary, L and R empty; independently reviewed), on top of `FunSets.agda` and `FunSetsLoc.agda`. Block gaps and the cell-level reading are not in Agda; the witnessed intro is `Gray/Biclosed/MixIntro.agda` (abstract interface, independently reviewed).
- Witnessed introduction (MIX-intro): §8.1 (sound and semantically exact at sketch level, independently checked; ledger S53).

**Source:** `notes/no-go-reexamined.md` §1, §4.1; `notes/ordinary-math.md` §6.5.1–6.5.2; `notes/vestigial-review.md` §9; ledger F8, F8a–F8d, S49(i), S53.

### 9.7 Colimits indexed by objects

**Status.** The constructions are finite: **proved**. The fibres of R-U and sequential colimits are derived again and read (`notes/recursive-families-and-sequential-colimits.md`, `notes/reviews/recursive-families-check-2026-12-23.md`). **Source:** `notes/ordinary-math.md` §6; `notes/universe-free-principles.md` §4.3, §6b; ledger F5, F5a–d, F10c.

### 9.8 Lax functors

**Status.** Support criterion: **proved** (verified researcher answer, `notes/conjectures/answered/lax-functor-refinement-2026-11-18.md`). One mechanism (A^lax as a computed context, dcoh_S derived): **proved** (sketch, `notes/ordinary-math.md` §7.4; ledger S43). An object former A ↦ A^lax for arbitrary objects A is not part of the system and is not pursued (S43(b): nothing uses it). Over L: as stated, since within one hom L is plain CaTT. (The studied uniform core loses the criterion at non-`ord` targets: `notes/reviews/ch9-uniform-L-2026-12-16.md` §3.) **Source:** `notes/ordinary-math.md` §7; ledger F6, F6a, S43.

### 9.9 Filler tactics (admissible, no rule)

**Status.** All three: **Agda-checked** as certified tactics; the graph filler is total in every dimension (`GraphFillerTotal`, `.Higher`), the globular filler succeeds on every parallel pair with the same normal form (`FillTotal.fill-ok`). The marked (pseudo) version is not pursued, because nothing uses it (ledger F4c). Over L: the graph and localised fillers emit only interchange-free coherences (chapter 5, row H1) and hold in every core; the globular filler holds as stated (§9.0 table). **Source:** `notes/ordinary-math.md` §3; ledger F2, F2a–c, F4a, F4c.

The arguments, conditions and counterexamples behind the chapter are in `spec-chapter-9-details.md`.

