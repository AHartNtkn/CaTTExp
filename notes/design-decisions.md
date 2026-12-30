# Design decisions: the lax side-condition theory and context checking

*Owner: thread "Choose lax core and context-check designs" (DSGN). Written 2026-11-20. Ledger rows E12, B25 and (§3) D7.*

> **Current state (2026-12-22):** the kernel is two-tier L (§17; what that changed: `two-tier-redecisions.md`). The decisions that only concern uniform L (§§1, 5, 6 except Proposition 6.1, 11, 12) are in [archive/design-decisions.md](archive/design-decisions.md).

## 19. The surface is judged modulo unfolding; opaque arguments are not compared literally (2026-12-22, ledger S66)

*Full record: `conservativity-reduction.md` §9 ("Opaque arguments", "Neutral proof-relevant eliminations", "Erased boundaries", "Design after the fourth answer"). Check: `reviews/faithfulness-modulo-unfolding-check-2026-12-22.md`.*

**Context.** The surface's conversion along A, U and D₀ (Q0.3) is judged against the kernel. Earlier, opaque arguments and neutral scheme instances were *rigid*: compared letter for letter, because they have no action. Four researcher rounds refuted conservativity for that design. In each, an opaque head (or a neutral instance) read data that the surface identifies, through the scheme instance, erased boundaries, unnamed schemes, or the specialization of a generic premise, including BREP/INIT's own.

**Decision.**
- The surface is faithful **modulo unfolding**: a surface derivation of Γ ⊢ t : A gives a kernel derivation of |Γ| ⊢ t′ : |A|, where |−| unfolds opaque definitions and lemma names.
- Opaque arguments are congruent for ≈, and elaboration transports along the body's action.
- Neutral ∀-instances get an action from the new rule (S-∀-nat) (spec §3.9).
- Nothing is compared literally. Displayed boundaries (D) stay in the raw syntax, at no cost.

**Why.** Every counterexample used a rigid head, and unfolding plus (S-∀-nat) removes all of them (check, §3 table). The user sees strictness everywhere, opaque arguments included, which is the point of the surface. A client is accepted for every body, and only its elaborated term depends on the body.

**Metatheory and checker are separate.** Faithfulness *modulo unfolding* is a statement about the metatheory. Opaque definitions add no power (kernel_conservative in `rocq/Kernel/Names.v`; `opaque-definitions.md` §4.3 for the rules not ported), so proofs and requests are stated for the kernel without them and cite unfolding once. The **checker** never unfolds:
- **Derived action exports.** When o is admitted with body b over Δ, its action along a change of arguments is the Gray-tensor transform b ⊗ P of the body over Δ ⊗ P, for a pasting shape P (Dᵏ for a k-cylinder, unions of disks for composites). It is computed from b, checked once, and exported as a further opaque definition o ⊗ P, whose interface (Δ ⊗ P, B_o ⊗ P) is computed from o's interface alone.
- **On demand and cached.** A client that converts inside an opaque argument uses o ⊗ P by name, at the shapes that its conversions need, which are finitely many for one client. No finite set suffices for all clients, because there is one export per shape, and the higher coherence of the action is again an export at a larger shape. But each export is made on demand and cached per definition and shape.
- **Each export has a checked body,** so the unfolding theorem covers it, and it adds no power.
- **Superseded for conversion by (CYL-ind)** (`s-forall-nat-draft.md` §5.6). ind at o's name gives o's action along every `inv` cylinder without reading its body. ≈ produces only such cylinders, so conversion needs no exports. The recheck found 0 exports for the Paths client. Admission keeps one flag: b has no C2 form at positions that depend on its arguments. Exports remain a library feature for lax cells only, and the design below is for that use.
- **Checked on an example** (`reviews/action-exports-check-2026-12-22.md`, PR 2178). An unchanged client over two bodies of Paths is checked by name only. It needed 5 exports, and the addition client needed 0. In general the count is bounded by the definitions reached (including opaque names in bodies) times the shapes used. Three repairs from that check:
  - **Comparison exports for degenerate and composite shapes.** These are transport at the identity against the identity, and two transports against one along the composite. They do not follow from disk shapes and faces, and the `inv` evidence of a transport needs them. They are exported like the others, with bodies computed from b.
  - **Unconditional evidence is part of the interface too.** Admission also records whether o's `inv` evidence is unconditional, so that exports can be cells of the cylinders of (CYL-ind) (`s-forall-nat-draft.md` §5.4).
  - **Acting is part of the interface.** "A client is accepted for every body" holds only for bodies that act. So o's interface records that o acts, which is checked at admission (b ⊗ P exists for every shape). A new body without an action is refused as a replacement.
  - **Canonical names.** An export is named by (o, P up to renaming), and the transform is deterministic, so two libraries build the same export. The functoriality export (restriction along face maps) was argued, not built.
- **Clients are checked against interfaces only,** so the kernel checks a client once, by name, and a change of body re-checks only the exports.
- **Restriction maps between shapes.** For a face map f : P → P′, (o ⊗ P′)[Δ ⊗ f] and o ⊗ P have bodies that agree when the transform is functorial on face maps. Their join is then an export with an identity body. Otherwise it is a comparison export, built like (B′).
- **What forces unfolding:** a body whose transform b ⊗ P does not exist. Those are bodies with gap marks or the bare object atom, which do not move (condition C2, so excluded from M_o and from bodies that clients convert through), and bodies containing a former whose action along evidence changes is not yet established ((E-act)). Nothing else does.

**What it costs.**
- One new kernel rule, (S-∀-nat), and the export mechanism in the checker, which adds no rule, only opaque definitions with checked bodies.
- The new proof obligation (E-act): the formers' actions along changes of evidence.

**What would overturn this:** a counterexample with no opaque definition and no neutral instance, or a failure of (S-∀-nat)'s soundness.

## 0. How these choices are made

These two questions stopped being research questions when the latest answers came back:
- lax interchange: there is no initial theory over P, not even a weakly initial one, and there are infinitely many independent laws (r7, (K54)–(K57));
- context checking: homotopicality of finite polygraphs is undecidable, co-r.e.-complete already on positive 3-polygraphs (HPOL r4).

Neither result picks a design, so the choice is made here, under the project standards:
- every coherent option is described, with worked examples of what it derives and what it rules out;
- the options are compared on decidability of type checking, the CaTT rule aesthetic, no universes and no definitional equalities;
- proved facts decide. Where they leave a tie, the most general option wins (standard 4).
- A claim that is still open is not held against the option that needs it. It gets a proof attempt here, and an outbox question if the attempt stalls.

Each decision ends with what would overturn it.

---

## 1. Lax interchange: which theory the side condition computes in

*Archived 2026-12-22 in [archive/design-decisions.md](archive/design-decisions.md): it is about uniform L, which the kernel does not use (it is two-tier).*

---

## 2. Context checking: homotopicality of bases

### 2.1 Where homotopicality entered

The weighted-limit line concluded that "the right hypothesis of the weighted-limit rule is homotopical (Free(Γ) ≃ F_n(Γ))" (`limits-metatheory.md` §9.3). The finite-presentation theorems for totals (B14: `conjectures/answered/fibration-presentations-characterization-r4-2026-11-20.md` items 3–5, 10, 12, 13, 16) assume a homotopical base. The evidence for the hypothesis was item 8: over the bubble σ : 1_x ⇒ 1_x the strict base is F(σ) = B²ℕ, which groupoidifies to K(ℤ,2), so even the terminal weight has no finite presentation.

### 2.2 Facts

- Bubble-free is necessary in every dimension (Theorem N). In dimension 2 it is also sufficient, but **bubble-freeness is itself undecidable for 2-polygraphs** (`answered/homotopy-polygraphs-2026-11-19.md` item 3). So "bubble-free 2-skeleton" is an exact criterion but not a decidable one.
- In dimension 3 bubble-freeness is not sufficient: the positive 3-polygraph A : α₀g ⇛ α₁g, B : gβ₀ ⇛ gβ₁ has a circle fibre.
- Homotopicality is co-r.e.-complete on positive 3-polygraphs (HPOL r4). So **no sound and complete r.e. certificate system for homotopicality exists**. Any witness system certifies a strictly smaller r.e. class, and no extension of it can close the gap.
- Decidable sufficient classes are known: pasting contexts and their Gray tensors; graphs (all 1-polygraphs, loops allowed); positive 2-polygraphs (Chanavat Cor. 3.39, with the repair in `strict-equals-weak-steiner.md`, Theorem 8, which also covers Thm 3.35 below); the partition test; positive-to-one polygraphs and their duals; positive 3-polygraphs without matching idle overlaps (RC r6 Response 5); orientals of finite semisimplicial sets (Chanavat Thm 3.35); typing into a fixed finite catalogue of certified templates. All of these except the catalogue are closed under suspension.

### 2.3 The options

**C1. Pasting contexts only.** Decidable and homotopical.
- Rules out: equalizers (the parallel pair x ⇉ y is not a pasting context), pullbacks (the cospan x → z ← y), loops, and every 2-dimensional base that is not a pasting diagram. Too narrow for ordinary mathematics.

**C2. A fixed decidable class.** Take the union of the §2.2 classes.
- Derives: limits over graphs (equalizers, pullbacks, loops), over positive 2-computads such as μ : a·a ⇒ a, and over orientals.
- Rules out: correctly, the bubble and the RC r6 3-polygraph. Wrongly, every homotopical base outside the class. By the co-r.e.-completeness result, no decidable class can avoid this.
- Pitfall: an "exact" test such as bubble-freeness is undecidable in dimension 2 and unsound in dimension 3. The RC r6 polygraph is positive and bubble-free but not homotopical, so a bubble-freeness test would accept it.

**C3. Explicit witnesses.** An inductive judgement Γ ⊢hpol in the style of ⊢ps. Its base rules are the §2.2 classes and its closure rules are proved closure theorems: suspension; adjoining 1-generators in dimension 2; adjoining fresh globes along two vertices (fibration r2, vertex-attachment lemma).
- Checking is decidable when the derivation is given or syntax-directed. The rules fit the CaTT aesthetic.
- Necessarily incomplete (§2.2), but extensible as closure theorems arrive.

**C4. Read bases weakly, and check nothing.** A CaTT diagram over Γ is a context morphism out of Γ, which is a functor out of the free *weak* ω-category Free(Γ), never out of F(Γ). Interpret every base as Free(Γ). Homotopicality is then not a premise of any kernel rule.
- Derives: limits over every finite context, including the bubble and the RC r6 polygraph, with their weak meaning. Over a homotopical base this meaning agrees with the strict one.
- Rules out: nothing a CaTT diagram can express. A functor out of the strict F(σ) = B²ℕ is not expressible in CaTT anyway.
- Decidable: there is no check to decide. Weight presentations still carry their certificates (B14), and those are checked as before.
- Item 8 does not apply: over Free(σ) the total of the terminal weight is Free(σ) itself, presented by σ.

### 2.4 Worked examples

| Base | C1 | C2 | C3 | C4 |
|---|---|---|---|---|
| parallel pair x ⇉ y (equalizers) | rejected | accepted (graph) | accepted (graph axiom) | accepted; fast path |
| μ : a·a ⇒ a on a loop a | rejected | accepted (positive 2-polygraph) | accepted | accepted; fast path |
| bubble σ : 1_x ⇒ 1_x | rejected | rejected | rejected | accepted; weak meaning, over a resolution |
| RC r6: A : α₀g ⇛ α₁g, B : gβ₀ ⇛ gβ₁ | rejected | rejected by the no-matching test (the overlap on g matches); a bubble-freeness test would wrongly accept | rejected unless some closure rule covers it | accepted, over a resolution |
| HPOL r4 semi-Thue family G(T,w,v) | rejected | rejected | homotopical members are accepted only by a lucky closure derivation, and no r.e. system accepts all of them | accepted, over a resolution |

### 2.5 Proposition W (finite presentations over arbitrary bases)

C4 needs the B14 theorems for bases Free(Γ) with Γ arbitrary.

**Proposition W.** Let Γ be any finite n-polygraph, and T : Free(Γ) → ω a coherent weight with values Free(Π_b)[W_b⁻¹], dim Π_b ≤ m. Then ∫T has a finite marked presentation of dimension ≤ n + m.

*Proof attempt.*
1. **Resolution of the base.** Free(Γ) is an iterated homotopy pushout of globes along their boundaries. That holds by definition of Free, not by homotopicality. Run the bounded-model calculus of `answered/fibration-presentations-characterization-r2-2026-11-19.md` §2 on it: homotopy pushouts give dimension max{b, c, a+1}, and globe attachments keep dimension. This gives a finite complicial model K of dimension ≤ n. The conversion L_n (same answer, §2.3) gives a finite polygraph Γ′ that is **homotopical** (oriental of a semisimplicial set, Chanavat Thm 3.35), of dimension ≤ n, and a finite set W′ of its generators with Free(Γ′)[W′⁻¹] ≃ Free(Γ).
2. **Pull back and present.** Let ℓ : F(Γ′) → Free(Γ) be the localisation. Then T∘ℓ is a coherent weight over the homotopical base Γ′. Item 13 (the uniform presentation Ω) gives (Ω′, S′) with Free(Ω′)[S′⁻¹] ≃ ∫(T∘ℓ) and dim Ω′ ≤ n + m.
3. **Localise the total.** Let Ŵ be the cartesian-marked generators z_{w,x} of Ω′ for w ∈ W′ and x a source-fibre vertex. These are the lifts of W′. By Lemma Loc-total below, ∫T ≃ ∫(T∘ℓ)[Ŵ⁻¹] = Free(Ω′)[(S′ ∪ Ŵ)⁻¹]. Localising does not add generators, so the dimension stays ≤ n + m. ∎ (modulo Lemma Loc-total)

**Lemma Loc-total** (remaining step). For B an (∞,ω)-category, S a set of cells, ℓ : B → B[S⁻¹] and T : B[S⁻¹] → ω, the map ∫(T∘ℓ) → ∫T exhibits ∫T as the localisation of ∫(T∘ℓ) at the cartesian lifts of S.

*Attempt.*
- B[S⁻¹] is the pushout of B along marked trivialisations ∐ D_{k+1}^t → ∐ D_k^♭ (Loubaton Def. 3.2.1.6, Prop. 3.2.1.7; (Loc), `limits-metatheory.md` §9.2).
- Pullback along the left cartesian fibration ∫T → B[S⁻¹]^♯ preserves colimits (Loubaton Thm 3.2.3.15, as in item 3). This must be used in its marked form, for the marked trivialisation; that check in Loubaton is still to be done.
- So ∫T is the pushout of ∫(T∘ℓ) along the totals over the trivialisations, and it remains to show that the total over D_{k+1}^t → D_k^♭ is the localisation at the lifts of the top cell.
- Over a globe, the weight is determined by a k-cell of ω whose top part is invertible. Its total over D_{k+1} is a Gray cylinder on the fibre, and inverting the lifted top cell gives the total over D_k^♭ by item 2 (tensor-localisation). Item 2 is stated for X[S⁻¹] ⊗ I. The globe case needs it for D_k ⊗ fibre, which is the same lemma with the factors exchanged.

This last step was posed as Question 3 of the fibration-presentations r4 prompt. **Proved 2026-11-20** (`conjectures/answered/fibration-presentations-characterization-r4-2026-11-20.md`, Response 1, verified). The globe case D_k → D_{k−1} follows from the suspension classification and the tensor-localisation lemma, and the general case from a homotopy pushout of globe trivialisations with Loubaton's pullback–colimit theorem. Steps 1–3 are confirmed, so Proposition W holds unconditionally.

**Effectiveness.** The resolution (Γ′, W′) is found by a terminating search, because a resolution always exists. A finite equivalence certificate (item 15) is checkable. So the kernel can accept any finite base. The certificate becomes trivial (Γ′ = Γ, W′ = ∅) exactly when Γ carries a ⊢hpol derivation. That is C3's role under C4: an optimisation that keeps presentations small, never a gate.

### 2.6 Machine check: what the encoded rules actually require

`archive/agda/src/CaTTExp/Lim/WeakBase.agda` (type-checked locally, Agda 2.6.3, no postulates):
- Mikhail's cone recognition rules, with both the printed and the strict linearity test, **accept the lax cone over the bubble** σ : 1_x ⇒ 1_x. Its projection over σ is p_σ : ρ⁻¹_q ⇛ ρ⁻¹_q ; (q ▷ σ), where ρ⁻¹_q is the cone cell over the coherence 1_x. So the encoded rules accept a cone over a non-homotopical base, and nothing in them requires homotopicality. That is one instance, not a general theorem, and these rules are known to be permissive (Defects D5). An independent reviewer checked that the recognisers reject the reversed orientation and the σ-free cell.
- The **specified** cone construction `coneC` (the repaired rule, `Repaired.agda`) is undefined on the bubble. It is also undefined on the well-formed positive base μ : a·a ⇒ a, which is homotopical by Chanavat Cor. 3.39 (a prose citation, not machine-checked). The reason is that `projTy` (Repaired.agda) only handles generators of dimension ≤ 2 whose boundaries are variables. So the restriction in the encoded repaired rule is "variable boundaries and dimension ≤ 2", not homotopicality. The Agda checks the two instances; the general statement is read off `projTy`.
- Extending `coneC` to term boundaries is the cone-over-coherences problem N^cone (B5, CONE). That problem, not homotopicality, is what the limit rules depend on. It is dimension 1 proved, dimension 2 from RC(2). This finding goes to CONE and LIM-F.

### 2.7 Decision

**Bases are read weakly (C4). No kernel rule checks homotopicality. Homotopicality enters only as the optional certified judgement ⊢hpol (C3, with the decidable §2.2 classes as base rules). Its only effect is to let a weight presentation use the base itself instead of a resolution.**

Reasons:
1. **It removes an unfixable incompleteness.** Every option that checks homotopicality (C1–C3) rejects homotopical bases, and the co-r.e.-completeness result shows that no extension can close that gap. C4 accepts every base.
2. **It matches what CaTT diagrams mean.** Diagrams are maps out of Free(Γ). The strict-base reading behind §9.3 came from the bubble example read through F(σ), which CaTT cannot express.
3. **It is the most general option** (standard 4), it is decidable (nothing to decide), and it adds no rule forms. ⊢hpol is an inductive judgement in the style of ⊢ps, and it sits off the critical path.
4. **What it needs is already owned or posed.** Lemma Loc-total (§2.5) is posed. N^cone (§2.6) is owned by CONE and the RC line.

**What would overturn this.** A counterexample to Proposition W, meaning a weight over a non-homotopical base with no finite presentation. Then the fallback is C3 as a gate for presentation-based weights only, with C4 kept for everything else.

**Open items.**
- ~~Lemma Loc-total.~~ Proved 2026-11-20 (fibration r4 Response 1, verified); Proposition W is unconditional.
- Extend `coneC` to term boundaries (N^cone). Owner CONE/LIM-F, notified.
- Encode ⊢hpol with the §2.2 base classes. Owner DSGN (Loc-total is now proved). **Started 2026-11-20:** `archive/agda/src/CaTTExp/Lim/Hpol.agda` decides the first base rule, positive path 2-polygraphs: objects, 1-cells between objects, and 2-cells between nonempty composites of 1-cell variables. Their homotopicality is cited from Chanavat Cor. 3.39, not formalised. It accepts the parallel pair and μ : a·a ⇒ a, and rejects the bubble. Still to add: pasting contexts, orientals, positive-to-one, the no-matching positive 3-polygraphs, top weight ≤ 2, and closure under suspension. The homotopy-polygraphs r5 answer adds decidable classes: finite strict cells with abelian tests, top weight ≤ 2 in any dimension, and one-resource semaphores.
- B24 (HPOL) is no longer on the critical path of any kernel rule. It remains a research item, and its decidable classes (r5 Q3) feed ⊢hpol.

---

## 3. Closed structure: which rules the kernel takes

*Added 2026-11-20 by the thread "Add Gray biclosed rules to the core" (GBIC), after the verified r3 answer (`conjectures/answered/gray-biclosed-coherence-r3-2026-11-20.md`). Ledger row D7.*

### 3.1 The options

**G1. Representable factors only.** Keep (lhom) of `internal-hom.md` §5.1 and the B ⊗ Θ rule of `closed-structure.md` E.2 as primitives.
- Derives: B ⊗ ⟦Θ⟧ and [Θ, C] for representable Θ, lax transformations between arbitrary functors (E.4).
- Rules out: B ⊗ C and Fun^lax(C, D) for arbitrary C. Lax-functor-category currying with both factors arbitrary is not expressible.

**G2. The r3 templates.** ⊗, \ and / are type formers. Pairing, the two evaluations, probe pairing and the point are corollas. Currying c and its comparison ε are cut templates at every ball dimension, and there is a directed-cut template (`closed-structure.md` F.7.4).
- Derives: everything G1 derives (as derived rules, F.7.4 item 5), plus B ⊗ C, C\D = Fun^lax(C, D) and D/C = Fun^oplax(C, D) for arbitrary objects, with every currying equivalence and probe absorption.
- Rules out: reverse cells (orientation is inherited from hypotheses), and the unsound all-levels bijection of E.1 (time slots never move past a bound object).
- Decidable: yes (Lemma GB-dec). Exact: initial over the lax-grid model (Response 2). The kernel's extensions (element generators, probe bound arguments, the L core as probe base) are covered by the in-house Lemma GB-ext, whose independent check is D7c.

**G3. A uniform contractibility test on Gray pasting types,** in Mimram's CCCaTT style. Here every sequent passing one structural test would get a coherence.
- Status: no such test is known. Response 1 of r3 shows that a test justified by inhabitation in every model is unsound for the free theory: a goal can hold in every ambient model and still have no map in the free theory. Per standard 1 that only rules out tests of that kind. A uniform test that is generative, not modelwise, is not excluded. Any such test would have to derive exactly G2's cells, since G2 is exact.

### 3.2 Worked examples

(a) **Fun^lax(C, D) for C = the walking span.** G1 has no object for it. G2 gives C\D, with evaluation (C, C\D ▸ D). A lax transformation α between F, G : B → C\D is (B, ⟦D¹⟧ ▸ C\D), which corresponds by the left row to (C, B, ⟦D¹⟧ ▸ D).

(b) **The walking square.** In context (h : (Q, X ▸ Z)), G2 admits no template whose goal is the reverse of a square at a time slot. Specializing X = ⟦D⁰⟧, Z = Q and h = the unit would give a reverse square in Q, which does not exist. G1 and G2 agree here.

(c) **The naive bijection.** (B ⊗ C, ⟦D¹⟧ ▸ D) against (B, ⟦D¹⟧ ▸ C\D)? G2 does not relate them, because the left row keeps the time slot after C, which is (C, B, ⟦D¹⟧ ▸ D). This matches E.1's counterexample at B = C = D¹.

### 3.3 Decision

**The kernel takes G2. (lhom) and the B ⊗ Θ rule become derived rules.**

Reasons:
1. G2 strictly extends G1, and everything G1 derives is a derived rule of G2.
2. G2 is decidable and exact, and its rule classes are those of `coh`: generic contexts, template recognition and invertible witnesses. There are no universes and no definitional equations (standard 5).
3. G3 has no candidate test. Any candidate must reproduce G2, so G2 is the reference it would be measured against. A test on types alone cannot work once limits or initial models are allowed; the uniform reading of G2's cut templates is as lifts at one row each (`one-lifting-rule.md` §§2, 3).

**What would overturn this.**
- A counterexample to Lemma GB-ext. The kernel would then keep G2 for data-sorted signatures and treat element variables through G1's rules.
- A uniform generative test (G3) that is decidable. It would replace the template list, with G2 as its specification.

**Open items.** D7c (an independent check of Lemma GB-ext), and D7d (Agda, `archive/agda/src/CaTTExp/Gray/Biclosed/`), owned by GBIC.

---

## 4. Free objects and probes: rule GB-shape

*Superseded 2026-12-14 by §10 (one sort): the probe sort is identified with chapter 7's free objects, and GB-shape is retired. This section is kept as the record of the two-sort design.*

*Added 2026-11-21 by the thread "Write the consolidated system spec" (SPEC), at the coordinator's request after `ordinary-math.md` §6.5.2 (FSET, PR #361). Ledger rows S13 and F8a.*

### 4.1 The gap

The kernel has two kinds of "shape object", and no rule relates them.
- **Free objects** (chapter 7, `free-objects.md`; written ⟦Θ⟧♭ here and in `ordinary-math.md` §6.5.2, ⟦Θ⟧ in `spec/07`). They are data objects. Maps ⟦Θ⟧♭ → C are Θ-shaped diagrams of elements of C, by LIFT. ⊤ ≃ ⟦D⁰⟧♭, and an element of C is a map ⊤ → C (chapter 6).
- **Probes** (chapter 8, `closed-structure.md` F.7.4; written ⟦Θ⟧). They are the probe sort of the multimap judgment. A point of C is a nullary multimap ( ▸ C), and (⟦Θ⟧ ▸ C) is a probe diagram. The unit row makes (L, ⟦D⁰⟧, R ▸ Z) ≃ (L, R ▸ Z), so a point is also (⟦D⁰⟧ ▸ C).

The graded countermodel 𝒢 of `ordinary-math.md` Theorem 6.4 (a) satisfies every current rule. In 𝒢, elements ⊤ → C are families of points of every component C_n, while points ( ▸ C) are points of C₀ alone. So no comparison between elements and points is derivable, in either direction.

### 4.2 Audit: where the notes and spec identify the two silently

Each place below is true with GB-shape. Without it, the statement is unsupported.

| Place | What it identifies | Effect without GB-shape |
|---|---|---|
| `internal-hom.md` §5.1, "Status 2026-11-20: derived" | (lhom) is stated for Δ ⊳ C = maps out of the free object ⟦Δ⟧♭. The derived rule C/⟦Θ⟧ is about probe multimaps (⟦Δ⟧ ▸ –). "Nothing in this section changes meaning" equates the two. | The derived rule gives (lhom-Λ/♭) for probe Δ only. The data form, including the D⁰ check "points of [Θ, C] are Θ-diagrams", is not derived. The same applies to §5.2–5.6, which use Δ ⊳ –. |
| `closed-structure.md` E.2, "Status 2026-11-20"; `spec/08` §8.4 (B ⊗ ⟦Θ⟧) | E.2's B ⊗ Θ took Θ as a shape of data diagrams. F.7.4 item 5 reads it as B ⊗ ⟦Θ⟧ with a probe. | E.2's rule is derived for the probe reading only. Its consistency clause (B = ⟦Δ⟧) holds inside the probe sort only. |
| `spec/06` §6.5 table, "lax cotensor [⟦Θ⟧, C]: lim over Θ of the constant diagram"; `spec/08` §8.4, "[Θ, C] := C/⟦Θ⟧" | Two definitions of the lax cotensor: a limit whose maps in are data diagrams, and a residual whose maps in are probe multimaps. | Two objects, with no derivable comparison between them. |
| `spec/07` §7.3, "Why A1 is the primitive"; ledger S10; `free-objects.md` §4.4 update | It says chapter 8's probes ⟦Δ⟧ "use A1's form", i.e. that they are free objects. | False as stated. The A1 choice still stands on the pushout argument alone, which does not use probes. |
| `spec/08` §8.1, "(⟦Δ⟧ ▸ C) is a Δ-shaped diagram in C" | Probe diagrams and chapter 7's diagrams Diag(Δ, C). | Probe diagrams only. Globular probes ⟦Dᵏ⟧ in a time slot are ambient k-cells (the time-slot reading of §8.1), but a time slot needs a data input beside it, so this does not reach the nullary case. |
| `spec/09` §9.6 | Presents GB-shape and L-× as "added". | They are proposals (ledger F8a, F8b). |

Places checked and found consistent: chapter 6's elements, hom objects and T-hom (all about ⊤ → C); chapter 9's G, DJ, dcoh_S (elements ⊤ → –); chapter 8's rows, conservativity and dualities (probe sort only); `design-decisions.md` §3.2 (b) (probe sort only); the Agda `Gray/Biclosed` modules (probe sort only, plus the weakening row in `FunSets.agda`, which assumes GB-shape at D⁰).

### 4.3 The options

**K0. Status quo.** Two notions of element and of shape diagram, related by nothing.
- Derives: what the current rules derive, read with the corrections of §4.2.
- Rules out: projections out of ⊗, weakening, and every bridge in §4.2 (Theorem 6.4 (a)).

**K1. GB-shape at D⁰ only (weakening).** The corolla ι_{D⁰} : (⟦D⁰⟧ ▸ ⊤) and the row "⊤ at slot i": H = (L, ⊤, R ▸ Z), B = (L, ⟦D⁰⟧, R ▸ Z), r(x) = x ∘ᵢ ι_{D⁰}.
- Derives: elements = points, since (⊤ ▸ C) ≃ (⟦D⁰⟧ ▸ C) ≃ ( ▸ C). Projections out of ⊗ and the comparison κ (`ordinary-math.md` §6.5.2 (ii)).
- Derives at globes: an ambient k-cell between elements e, e′ : ⊤ → C is (⊤, ⟦Dᵏ⟧ ▸ C) by the time-slot reading. The ⊤ row followed by the unit row turns it into (⟦Dᵏ⟧ ▸ C). So probe globes are cells between elements.
- Not known: whether (⟦Θ⟧ ▸ C) ≃ maps ⟦Θ⟧♭ → C for non-globular Θ. That would need probes to decompose along the pasting of Θ, and no current rule glues probes (§4.5).

**K2. GB-shape at every pasting shape Θ** (`ordinary-math.md` §6.5.2 (ii)). The corolla ι_Θ : (⟦Θ⟧ ▸ ⟦Θ⟧♭) and the row "shape at slot i": H = (L, ⟦Θ⟧♭, R ▸ Z), B = (L, ⟦Θ⟧, R ▸ Z), r(x) = x ∘ᵢ ι_Θ.
- Derives: everything K1 derives, and maps ⟦Θ⟧♭ → C ≃ (⟦Θ⟧ ▸ C) for every Θ. So every bridge of §4.2 holds.

**K3. One sort: identify ⟦Θ⟧♭ with ⟦Θ⟧ as a single object.**
- Rejected. The sort discipline (`spec/08` §8.1) is what makes the biclosed rules conservative over L (§8.5, GB-ext step 4). If probes are data objects, an object variable in an output position can be a probe. A row's output can then feed a pure judgment, and conservativity over L is lost.

### 4.4 Worked examples

1. **An element as a point.** For e : ⊤ → C, its point ( ▸ C).
   - K0: no term.
   - K1, K2: the c of the ⊤ row applied to e, then the unit row.
2. **An arrow between elements as a probe 1-cell.** A 2-cell θ : e ⇒ e′ between elements, as (⟦D¹⟧ ▸ C).
   - K0: no term.
   - K1, K2: θ is (⊤, ⟦D¹⟧ ▸ C) by the time-slot reading. The ⊤ row at slot 0 gives (⟦D⁰⟧, ⟦D¹⟧ ▸ C), and the unit row gives (⟦D¹⟧ ▸ C).
3. **A composable pair.** Θ = (x → y → z), i.e. D¹ ∨ D¹. A pair of composable arrows of elements is a map ⟦Θ⟧♭ → C (chapter 7). The lax cotensor C/⟦Θ⟧ of chapter 8 classifies probe diagrams (⟦Θ⟧ ▸ C).
   - K2: the shape row at Θ identifies the two.
   - K1: each arrow transfers by example 2. Gluing the two at y as a probe diagram needs a pasting rule for probes, which the kernel does not have.
   - K0: no transfer.
4. **The two lax cotensors** (§4.2, third row). lim_Θ(const C) represents maps ⟦Θ⟧♭ → –. C/⟦Θ⟧ represents (⟦Θ⟧ ▸ –) at the probe slot.
   - K2: both represent the same functor through the shape row, so they are equivalent by the uniqueness of representing objects (GB-cut at n = 1).
   - K0, K1: no derivable comparison, except at globes in K1.
5. **Projections out of ⊗.** (A, W ▸ A).
   - K1, K2: w₁(1_A) ∘₁ !_W (`ordinary-math.md` §6.5.2 (ii)).
   - K0: not derivable (𝒢).

### 4.5 Comparison

| | K0 | K1 | K2 | K3 |
|---|---|---|---|---|
| Rules added | none | one corolla, one row | one corolla and one row per Θ | sort merge |
| Sound in Cat_ω | yes | yes (⟦D⁰⟧ and ⊤ are both the point) | yes (ι_Θ is the identity of Θ) | yes |
| Conservative over L (`spec/08` §8.5) | yes | yes: data output | yes: data output | **no** |
| Decidable (Lemma GB-dec) | yes | yes: one more template family | yes: one more family, indexed by Θ, bounded by the goal as for the probe-pair row | — |
| Elements = points | no | yes | yes | yes |
| Shape diagrams = probe diagrams | no | globes only (others unknown) | yes | yes |
| Bridges of §4.2 | none | globular instances | all | all |

### 4.6 Verdict (by the evidence)

**K2**, on the evidence so far. Adoption waits on an independent check of the exactness argument for the shape row (GB-ext step 1 with ι_Θ as an element generator; F8a, FSET). Soundness in Cat_ω is proved, and the countermodels 𝒢 and 𝒬 passed their independent check.
- It is the most general option that keeps conservativity (standard 4). K3 loses conservativity, and K0 and K1 derive strictly less.
- Every claim in §4.2 then becomes true as written, so the notes need pointers, not rewrites.
- Its cost over K1 is one template family indexed by Θ, decided by the same matching as the probe-pair row.
- Its soundness is immediate in Cat_ω. Its exactness is at argument level (GB-ext step 1, `ordinary-math.md` §6.5.2 (ii)).

**What would overturn this.**
- That exactness check failing for Θ ≠ D⁰. K1 would then be the choice.
- A proof that K1 derives the shape row at every Θ, for example from a pasting rule for probes. K1 and K2 would then coincide, and K1 is the smaller statement.

### 4.7 Decision (2026-11-21)

**K2 is adopted.** The independent check of the exactness argument passed at argument level (ledger S13).
- By the left and right rows, O(L, ⟦Θ⟧♭, R; Z) ≃ Map(⟦Θ⟧♭, L\Z/R) and O(L, ⟦Θ⟧, R; Z) ≃ O(⟦Θ⟧; L\Z/R). This uses probes as bound arguments (GB-ext (ii)). So the row family is a single locality condition: ⟦Θ⟧♭ represents O(⟦Θ⟧; –) on data through ι_Θ. GB-ext step 1 applies, and Cat_ω is local because ι_Θ = id.
- Steps 3–5 are unchanged. ι_Θ is an element generator, and no profile has a data input with a pure output.

Precisions recorded:
- (a) The check treats ⟦Θ⟧♭ as a data atom. Its identification with chapter 7's free object is sound in Cat_ω. Exactness of the combination with LIFT is outside GB-ext, as for every non-biclosed chapter.
- (b) GB-dcut for this row puts the time slot at a fixed gap of L or R, as for the pair row. The row adds no slot of its own (`spec/08` §8.8).
- (c) Derived: ⟦Δ⟧♭ ⊗ ⟦Θ⟧♭ ≃ ⟦Δ ⊗ Θ⟧♭, by the pair and probe-pair rows. This is true in Cat_ω.

The corrections in §4.2 stand as statements of what needs GB-shape. With K2 adopted, each place there now holds as originally written.

---

## 5. Interpretation of a coherence head in V + S: designated lift or forced lift

*Archived 2026-12-22 in [archive/design-decisions.md](archive/design-decisions.md): it is about uniform L, which the kernel does not use (it is two-tier).*

## 6. How `inv` is decided over the uniform core (2026-12-14, ledger S37(a))

*Thread "Settle the uniform-L mark judgment". Inputs: the verified answer `conjectures/answered/free-model-invertibility-r2-2026-12-03.md` (verification 2026-12-14); `unified-engine.md` §2 (U1); spec §3.3, §3.6, §3.7.*

### 6.1 The question

*Archived 2026-12-22 in [archive/design-decisions.md](archive/design-decisions.md): it is about uniform L, which the kernel does not use (it is two-tier).*

### 6.2 A consequence: at 𝔉 the clause list is already exact

*Input (F1), from the verified r2 answer (`conjectures/answered/free-model-invertibility-r2-2026-12-03.md`): at 𝔉, a cell is invertible iff every basis tensor of its top row has a marked positive-dimensional factor. This is decidable.*

**Proposition 6.1.** For heads read through 𝔉, the two-tier clauses of §3.3 together with (PART-ord) of §3.6 accept a coherence as `inv` exactly when U1 does. These are the heads accepted by (COH-ord), all of two-tier L, and the 𝔉 row.

*Proof.* Take a coherence with forced value c and Gray image π(c). There are three cases.
- *Coherence case.* π(c) is an identity, its top row is empty, and (COH-inv) fires.
- *Operation case.* π(c) = τ_Γ. Its top row is the sum of the top basis tensors of each hom, each with coefficient 1. These are exactly the top generators g of U(Γ), and each g is the Gray cell of its factors. (OP-inv) asks for g[γ] `inv` for every top g. (INV-fac) gives that exactly when some factor of positive dimension is marked. (INV-obj) covers the tensors whose factors are all of degree 0, which occur only for global 1-cells, where (D3) part 1 applies.
- *Partial case.* (PART-ord) asks for the same per-generator condition on the whiskered Gray generators of π(c). These are the basis tensors of its top row.

In each case the clause condition is the top-row test of (F1), and (F1) says that test is exact. ∎

So readings 1 and 3 of the ambiguity map (§1.2 there) coincide at 𝔉. The only question is V + S without `ord`.

### 6.3 The options for V + S

*Archived 2026-12-22 in [archive/design-decisions.md](archive/design-decisions.md): it is about uniform L, which the kernel does not use (it is two-tier).*

### 6.4 Worked examples

*Archived 2026-12-22 in [archive/design-decisions.md](archive/design-decisions.md): it is about uniform L, which the kernel does not use (it is two-tier).*

### 6.5 Comparison

*Archived 2026-12-22 in [archive/design-decisions.md](archive/design-decisions.md): it is about uniform L, which the kernel does not use (it is two-tier).*

### 6.6 Decision (2026-12-14)

*Archived 2026-12-22 in [archive/design-decisions.md](archive/design-decisions.md): it is about uniform L, which the kernel does not use (it is two-tier).*

### 6.7 Option B, partial, adopted (2026-12-15, ledger S49(b))

*Archived 2026-12-22 in [archive/design-decisions.md](archive/design-decisions.md): it is about uniform L, which the kernel does not use (it is two-tier).*

---

## 7. Colimits and free objects: primitive heads or INIT instances (2026-12-14)

*Still current, with one refinement (§13, ledger S52): INIT is itself derived from BREP (Proposition B.1 of `binder-representability.md`), so colim := μ(Cocone) and ⟦Γ⟧ := μ(Δ_Γ) are BREP instances. Current statement: spec §6.3, §7.2, §9.3.*

*Thread "Decide colimit and free-object primitives" (T3). Ledger rows S37(e), S37(g), S23. Evidence: `unified-engine.md` §5.3 (Proposition U4.1, Corollary U4.2, Lemmas U4.3 and U4.5) and §5.5.*

### 7.1 The options

**C1. Separate primitives (spec before this decision).** colim, ucocone and couni over coTr_n (spec §6.3); FREE, GEN and LIFT_k (spec §7.2); INIT (spec §9.3).
- Derives: everything below.
- Semantics: couni at every level over a general Γ is sound in the strict model (dual of Theorem A). Its (∞,ω) soundness for general Γ is the dual of B17, which is open. LIFT_k's (∞,ω) soundness rests on C3's open items (C3a, C3b, C3 (I)).

**C2. Covariant formers as INIT instances.** colim_Γ[γ] := μ(Cocone(Γ; X)[γ]), ⟦Γ⟧ := μ(Δ_Γ). ucocone and GEN are the generic model η. couni_n and LIFT_n are INIT's level n (INIT-J1, J2 and the cotensor levels). lim stays the contravariant primitive (REP).
- Derives: the same objects. The universal properties agree at every level by Lemma U4.5 (argument level), with level 0–1 at sketch level (§5.3).
- Semantics: INIT is sound in Cat_ω for every positive context (verified 2026-11-21), and both contexts are positive. So colimits and free objects get (∞,ω) soundness at every level from that one theorem, with no B17 dual and no C3.
- Cost: the user-facing couni with a coTr_n premise becomes a derived rule. Deriving its *syntax* needs the context equivalence between coTr_n(Γ; c)[γ] and the transposed cocone context (S37(e′)). Until that equivalence is written out for all Γ, a level-n cocone transfor is given to the kernel as a model in [⟦Dⁿ⟧, c].

**C3. Everything as a limit.** Initial models as lim of the forgetful diagram over the models (`unified-engine.md` §5.5). Interderivable with INIT on positive contexts (Proposition U4.4), but the premise of its universal property is a coherent natural family over all models, which needs a parametricity principle the kernel does not have. Not a candidate for the kernel's statement; it is the semantic reading of C2.

### 7.2 Worked examples

1. **Pushout of a span B ← A → C, both legs marked.** C1: colim over the span context with couni. C2: μ(X, q_B : B → X, q_C : C → X, q_A : A → X, q_f : q_A ⇒ f ; q_B inv, q_g : q_A ⇒ g ; q_C inv). A map out is a model, i.e. two maps out of B and C with an invertible square, which is the pseudo pushout's universal property. Same object, same level-0 data.
2. **A cocone morphism over an unmarked arrow f : x → y (n = 1).** C1: couni_1 over coTr₁, with m_f : m_x ∗₁ q⁺_f ⇛ q⁻_f ∗₁ (f ∗₀ m_y) unrestricted. C2: a model in [⟦D¹⟧, c], whose q_f transposes to exactly that m_f (Lemma U4.5 step 4). Same data, unrestricted in both.
3. **⟦D¹⟧.** C1: FREE on (x, y, f). C2: μ(X, e_x, e_y : ⊤ → X, e_f : e_x ⇒ e_y), already checked in Agda (`Binder/FreeAsInit`, `d1-tel`, `d1-lift0`).
4. **(∞,ω) soundness of a lax colimit over a 3-dimensional Γ.** C1: open (B17 dual). C2: an instance of the verified INIT theorem.

### 7.3 Decision

**C2.** colim and ⟦Γ⟧ are read as INIT instances. The spec states colim's and FREE's rules as derived forms of INIT. lim stays the one contravariant primitive.

Reasons: C2 removes two head families (compare P5 and P6 of `stated-preferences.md`), it is the most general form (one schema), and it gives soundness at every level from a verified theorem where C1 has open items. The only thing it does not yet give is the derivation of couni's coTr_n *syntax*, which is a convenience form of the same universal property (S37(e′)).

**What would overturn this.** A failure of Lemma U4.5 for some Γ (a cocone datum in coTr_n that is not a model in the cotensor, or the reverse), found while writing out S37(e′). The colimit would then keep its own head at the failing levels.

---

## 8. Contraction at (∞,1)-category targets: rule L-× (2026-12-14)

*Superseded as a primitive (ledger S53): L-× is now derived from the row (×-out) and the gap mark mix(A|W). Current statement: spec §8.1, §8.3, §9.6. This section is kept as the record of the L-× decision.*

*Thread T3. Ledger rows F8, F8a, F8b, F8c. Evidence: `ordinary-math.md` §6.5.2, the verified answer `conjectures/answered/gray-cartesian-local-targets-2026-11-21.md`, and the independent check of Proposition 6.6 recorded in F8b.*

### 8.1 The options

- **X0. No contraction.** Function sets stay the primitive F8 (exp, exp-λ, exp-uni). [A, B] and A\B are then unrelated objects even for sets (Theorem 6.4 (b)), and the diagonal of g : ℕ → ℕ\ℕ is not expressible through A\B.
- **X1. L-set only** (contraction at `trunc 0` targets). Sound outright (Proposition 6.6 (i)). Derives F8 for sets only.
- **X2. L-× at `grpd_2` targets.** The row H = (A × W, S ▸ B) → (A, W, S ▸ B), r(x) = x ∘₀ κ, for `B grpd_2`. Sound at every `grpd_2` target relative to cited theorems (Campion Cor. 3.15; Goldthorpe Lemma 3.0.3), maximal (Proposition 6.6 (ii): any target with contraction is `grpd_2`), and it derives F8 for every `grpd_2` B (Proposition 6.5).
- **X3. Contraction at every target.** Unsound: by maximality it would force every target to be `grpd_2`.

### 8.2 Worked examples

1. **Cantor's diagonal** n ↦ g(n)(n) + 1 for g : ℕ → ℕ\ℕ needs ev out of ℕ × (ℕ\ℕ). X0: only through the separate F8 object [ℕ, ℕ], which is not ℕ\ℕ. X1, X2: ev := the L-× cut of e^ℓ.
2. **Functions into a 1-category.** Maps ℕ × W → C for an (∞,1)-category C as multimaps (ℕ, W ▸ C). X1: no. X2: yes.
3. **A directed target.** For B = ⟦D²⟧ (not `grpd_2`), maps D¹ × D¹ → B and D¹ ⊗ D¹ → B differ (the Gray square has a non-invertible 2-cell). X2 does not apply, correctly; X3 would identify them.

### 8.3 Checks

- *Sort discipline and conservativity over L (spec §8.5).* The row's output B is a data object, and its premise is a mark on a data object. No pure judgment is derived through it, so GB-ext step 4 is unaffected.
- *Decidability (Lemma GB-dec).* One more template family, matched on a goal whose first input is a product A × W, and the side condition `B grpd_2` is syntax-directed (chapter 3).
- *Mirror duality (spec §8.7).* × is symmetric and `grpd_2` is preserved by every duality, so the mirror of the row is the row with A and W swapped. The row table stays closed under the mirror.
- *Locality reading.* L-× is locality of `grpd_2` objects at κ (`unified-engine.md` §4.1). In Cat_ω this is not an extra condition: κ-local objects are exactly the (∞,1)-categories (verified answer). The exactness result for G2 (§3) is about the biclosed fragment and is not affected; L-× only adds a sound rule at marked targets.

### 8.4 Decision

**X2: L-× is adopted** as a row of the chapter 8 table. F8 is derived under L for every `grpd_2` target and retires as a primitive there (it keeps its statement under P). F8c (whether K derives F8 by an unrelated route) is moot and closed. X2 is the most general sound option (standard 4) and the only one that derives F8 beyond sets.

**What would overturn this.** A failure of one of the cited theorems (Campion's strong Gray-monoidality of τ_k, or product preservation by τ_k). The row would then be restricted to `trunc 0` targets (X1), whose soundness does not depend on them.

## 9. Cell marks as schemes, entailment derived, object modes forced (2026-12-14, ledger S39)

*Thread "Settle the uniform-L mark judgment". Inputs: `mark-schemes.md` §6–§9 (verified closure answer of 2026-11-25); `unified-engine.md` §2 (U1), §3 (U2), §4 (U3); spec §3.2, §3.9.*

**The question.** S35 answered that invertibility has no principled claim to special treatment, and `mark-schemes.md` §6 concluded by standard 4 that schemes are the general form. Spec §3.9 still says "[proposal]", and the kernel still has a fixed menu of atoms with a hand-written entailment table. There are three parts.

### 9.1 (a) Schemes as the kernel form of cell marks

**Options.**
- (i) Keep the fixed menu `inv`, `ps`, `ps*`.
- (ii) Schemes in the kernel, with Inv, Ps and Grpd_k as built-in instances.

**Comparison** (`mark-schemes.md` §6, updated):
- *Every current judgment.* Both keep them all, since the built-in schemes keep their rules.
- *What (ii) adds.* Towers that (i) cannot declare: one-sided inverses at every level, the property scheme HAdj, full dualizability.
- *Closure.* Under (i) it is per built-in mark. Under (ii) it is per scheme, by a closure certificate (§9.2 there), whose checking is decidable. The built-in closure rules ((COH-inv), (OP-inv), (INV-fac), (DES-inv), (PS-fac), (OBJ-k)) are the built-in schemes' certificates, already proved.
- *Rule classes (standard 5).* The same: ICaTT's inv-intro and destructors, indexed by a scheme, with no equations.

**How (ii) fits U1.** A scheme P is a finite marked context extension over a generic cell. In F(Δ, μ) a P-marked variable adjoins P's ∃-clause cells, which are new generators with their boundaries, just as `inv` adjoins x⁻ and two equations. So (COH) for P reads "the forced value carries a P-tower in F(Δ, μ)". Its clauses are the scheme's closure certificate, together with (S-coh′) for coherence-case heads. U1 needs no new rule form.

**Decision: (ii).** It derives strictly more and loses nothing. Its obligations are listed as owned items (§9.4).

### 9.2 (b) Entailment derived, not tabulated

U3 reads each mark as right orthogonality to a set J_m. Then m ⊑ m′ exactly when J_{m′} lies in the saturation of J_m (`unified-engine.md` Proposition U3.1(3)). **Decision.**
- *The kernel's entailment is defined as this inclusion.* The table of spec §3.2 stays as the list of proved instances:
  - `trunc n ⇒ ord` and `grpd_k ⇒ iord` come from Lemma 2.1 of `object-marks.md` (inner letters have hom-dimension ≥ 2);
  - `ord ⇒ iord, lsplit, rsplit` holds because killing a letter inverts it and makes both sides of a split identities;
  - the remaining entries are the obvious inclusions.
- *User schemes.* P ⊑ Q is accepted only with an **entailment certificate**: recipes building Q's clause cells from a generic P-tower, of the same form as a closure certificate (decidable checking, sound by the greatest postfixed point). Inclusion of saturations is not decidable in general, so the kernel never infers entailment for user schemes.

### 9.3 (c) Object modes as U2's equational marks

*Corrected 2026-12-14 (§11, ledger S48): the premise below, that the visible laws on pasting diagrams are exactly the two splits, holds only for the original catalogue. r9 Response 3 gives infinitely many independent visible admissible laws S_{d,p}. The equational object mode is `ord` alone.*

U2's object marks are exactly those that impose equations on inner letters. On pasting diagrams the laws that change some free object are exactly the two splits (spec §2.3, "visible"). Killing every inner letter (`ord`) is the largest such quotient that stays below 𝔉's requirement 4. **So the equational object modes are a forced finite list:** `lsplit`, `rsplit` and `ord`, generating the lattice none < lsplit, rsplit < both < `ord`. They are not user-extensible: an invisible law changes no free object and so no judgment. `iord` and `grpd_k` are invertibility marks. They act through U1, never through acceptance (U2). `grpd_k` is the scheme Grpd_k. `iord` is a ∀-tower over inner letters of every shape, which no finite scheme names (`mark-schemes.md` §4.1), so it stays a built-in U1 mark.

### 9.4 What remains (owner: this thread)

- ~~Soundness of the generic scheme rules ((S-mark), (S-proj), (S-intro), (S-∀), (S-sub)) is a sketch in `mark-schemes.md` §2. The proof is due.~~ Proved 2026-12-14 (`mark-schemes.md` §9.5, Theorem 9.5): towers are the final coalgebra of a polynomial functor, the rules are its projections, Lambek inverse and reindexing, and certificates are coalgebras. Agda for it joins S35 (d), (f).
- Agda work, S35 (d) and (f):
  - projections on evidence and ∀-clauses;
  - closure certificates as data, with the RInv instance;
  - the entailment certificate.
- ~~(S-coh′) is suspension-stable in uniform L (S35 (e′)).~~ Settled 2026-12-14 (`mark-schemes.md` §9.1, Lemma D): general suspension stability of coherence-case acceptance is false in uniform L (the stationary split (7) suspends to the inner strip), but the generic check only evaluates over disks, where F_V(Dᵐ) is the strict globe, so the check is suspension-stable.

**What would overturn this.** A scheme whose generic rules are unsound for a reason the closure certificate cannot see would send (a) back to (i) plus named extra schemes. The likely place to look is a proof-relevant scheme's projections.

---

## 10. One sort in chapter 8: shapes are free objects (2026-12-14, ledger S40)

*Thread T3 "Decide colimit and free-object primitives". Evidence: `one-sort-closed-structure.md` (§0–§6 comparison, Prop. S40.1; §7.2 repaired exactness; §7.3 independent check).*

### 10.1 The options

- **S0 (two sorts, status quo since 2026-11-21).** Chapter 8's probes ⟦Θ⟧ are a sort of their own; chapter 7's free objects ⟦Θ⟧♭ are data objects; GB-shape (§4, K2) relates them, one rule per shape; context entries obey a sort discipline; Agda has two ⊤ heads.
- **S1 (one sort, keep the multimap judgment).** ⟦Θ⟧ is the free object. Any object may stand in any position. The unit of ⊗ is ⊤ = lim_ε. GB-shape becomes the identity.
- **S2 (no multimap judgment).** Multimaps as maps out of ⊗, rows as INIT/REP instances. Depends on lax functors (S43); not decided here.

### 10.2 What each derives (worked examples)

- *Element versus point.* S0: ⊤ → C and ( ▸ C) are related only through GB-shape at D⁰. S1: the unit row at ⊤ is the identification. Both derive the projection (A, W ▸ A) and κ_{A,W}.
- *Cotensor.* S0: chapter 6's lim_{Θ°}(const C) and C/⟦Θ⟧ agree via GB-shape. S1: they represent the same functor directly.
- *The counterexample to the old step 4.* x : (⟦D⁰⟧ ▸ ⟦D⁰⟧\⟦D¹⟧) is a pure-shaped multimap built from a data input. S0 rules it out by the sort discipline. S1 allows it, so the old conservativity proof (GB-ext step 4) does not apply; S1's conservativity is proved differently (Prop. S40.1, relative to C5⁺).

### 10.3 Comparison

| | S0 | S1 |
|---|---|---|
| sorts, bridge rules | two sorts, one GB-shape per Θ | one sort, none |
| decidability | Lemma GB-dec | Lemma GB-dec (⟦Θ⟧ is a recognisable head) |
| soundness in Cat_ω | proved | proved (probes and free objects are both Θ) |
| exactness | Response 2 | re-proved, §7.2, checked §7.3, with A1 |
| conservativity over L | pure part by sort discipline; ⟦Θ⟧♭ part needs C5⁺ | "exactly CaTT's in the single hom, up to equivalence" (corrected 2026-12-22, `one-sort-closed-structure.md` §2), relative to C5⁺ (Prop. S40.1) |
| Agda | two ⊤, `SortDisc` | one ⊤ (`Binder/OneTop`), `SortDisc` to be removed |

C5⁺ is needed by both, so it does not separate them.

### 10.4 Decision

**S1 is adopted**, with **amendment A1**: chapter 8's model class requires the unit to be terminal (every multimap space into the unit is contractible). A1 is a locality test, holds in Cat_ω and in the glued model, and is what makes ⟦D⁰⟧ ≃ ⊤ hold as chapter 7 reads it. Spec: chapter 8 §8.1 and §8.8, chapter 7 §7.5, chapter 6 §6.6, chapter 9 §9.6.

Open around it: S40(c) (preservation for generators with ⊗-headed outputs), owned by thread "Review the one-sort closed-structure argument"; the Agda change (S40(b) Agda part, S26m (1)), owned by T3.

**What would overturn this.** A counterexample to C5⁺ that hits pure contexts in S1 but not S0's protected probe copy; or a defect in §7.2 found later. Either sends chapter 8 back to S0 with §4's GB-shape.

---

## 11. Split marks leave the kernel (2026-12-14, ledger S48)

*Archived 2026-12-22 in [archive/design-decisions.md](archive/design-decisions.md): it is about uniform L, which the kernel does not use (it is two-tier).*

---

## 12. One split mark (2026-12-14, ledger S48(a))

*Archived 2026-12-22 in [archive/design-decisions.md](archive/design-decisions.md): it is about uniform L, which the kernel does not use (it is two-tier).*


## 13. One universal-construction schema: BREP (2026-12-15, ledger S52)

The kernel states one representability schema with a binder, BREP (`binder-representability.md` §1). It has a former ∀Δ.Φ over a bound positive context Δ (possibly empty) and a cone target Φ, legs at every model, a cone rule along strong model morphisms, Λ, β, η and Λ on cells. Chapter 6's REP is its instance with an empty bound part, and the limit form of INIT is its instance with Φ = X. INIT-form, J1 and J2 are derived from BREP by Freyd's argument in syntax, with no span translation (Prop. B.1, proved; Agda `CaTTExp.HIT.LimFormInit`). Colim and ⟦Γ⟧ remain μ(Cocone) and μ(Δ_Γ). The comparison is in `binder-representability.md` §5: one schema instead of two; INIT derived unconditionally, where Kernel I needs S46 for the limit form; no change to side conditions or decidability; soundness inherited from INIT's (proved) and B.3. **What would overturn this:** a defect in B.1, or a construction that needs INIT-J1/J2 with a different strength than BREP's cone rule provides. Open: S52(a)–(c).

## 14. Selections of Split are theorems, not marks (2026-12-16, ledger S63)

*Thread "Revisit trust policy, split_F and the universe cost"; full comparison in `archive/split-kernel-form.md`.* S55 had made the split mark a parametric family `split_F` over decidable selections of Split's schemas (spec §2.3, 2026-12-15). Options compared: A, keep the parameter; B, one mark `split` with the selection family as metatheory; C, `iord` and `ord` only. **Decision: B.** A's entailment needs inclusion of selections decided, which is undecidable for decidable predicates, so A was not a fully specified decidable system without an extra description language; A makes the mark lattice per object infinite, which spec Q3.3's mark inference relies on being finite; and no development or model class needs a proper sub-selection as a hypothesis. The generality is kept by two theorems: the family theorem (every selection is admissible, decidable and limit-closed; S55) and degree compactness (a derivation with types of dimension ≤ N reads only the schemas of degree ≤ N + 1, so its conclusions hold where only those finitely many schemas hold; argued, `archive/split-kernel-form.md` §3.2). Adding A later is conservative (§3.3 there). B over C is §12's comparison, unchanged.

## 15. Trust comes from the kernel checker (2026-12-16, ledger S62)

*Same thread; full comparison in `trust-policy.md`.* Options: A, trust producers by formalized proofs and do not re-check (the S19 (2) policy); B, the kernel checker re-checks all producer output, on shared input, with formal proofs of producers as a confidence tool; C, B with producers promoted into the trusted base once proved. **Decision: B.** (It was prompted by an external review that Anthony forwarded as a whole, saying "which I think are right"; `stated-preferences.md` §1.) *Open since 2026-12-22 for an always-strict surface (S87):* under uniform L strictness was not conservative, so option A had no strict surface to be compared on. Evidence: the large results of the project were certified by re-checking shared output (Horiz3, `dag-certificates.md`), while the proof of the RC generator is still incomplete after weeks of producer changes; producers had real bugs (`catt.py`, 2026-11-25); the memory failures came from tree walks, which sharing removes. Sharing is the kernel's input format (hash-consed tables, named definitions as named nodes) and adds no definitional equality. Spec §0.5, §0.6, §4.4 restated.

## 16. Opacity by opaque definitions (2026-12-16, ledger S76)

*Thread "Add opaque definitions without postulates"; full comparison in `opaque-definitions.md`.*

**Options:**
- A, opaque heads in the kernel;
- B, opacity in the surface only, with the kernel checking unfolded terms;
- C, interfaces as context variables (sections);
- D, transparent definitions only.

**Decision: A.**

**Evidence:**
- The refactoring test: one client file checks unchanged over two implementations of ℕ addition. The same change without an opaque block breaks vignette 05's proofs.
- `--opaque-all` measures where existing proofs use unfoldings: 75 of 756 items, all in the BREP-built objects.
- B keeps kernel types dependent on bodies.
- C cannot state `add(m)` without currying, since a context variable has a fixed boundary.

**Justification:** An opaque head is an operation head (spec §1.1). It is eliminable by unfolding (conservativity, `CaTTExp.Opaque.Conservative`), so it is not a postulate and adds no definitional equality.

**Spec:** §1.5 and §1.6 restated, kernel summary §5.

## 17. The kernel is two-tier L (2026-12-16)

*Full comparisons: `archive/kernel-uniform-vs-two-tier.md` (uniform L) and `archive/pseudo-vs-gray.md` §§5–7 (P).* Options: P, a pseudo ambient (CaTT unchanged, lax transformations constructed); two-tier L, directed interchange between cells composed across objects, ordinary interchange inside an object; uniform L, directed interchange inside objects too.

**Decision: two-tier L** (Anthony, 2026-12-16).
- *Over uniform L.* The intended model does not ask for uniform L: 𝒦's homs Fun^lax(B, C) are ordinary ω-categories, so 𝒦's theory is two-tier. Uniform L only adds models outside 𝒦, and it proves nothing that two-tier L does not. Two-tier L is uniform L with every object marked `ord` (Proposition 1 of the comparison). In it, `inv` on heads is decided exactly (Proposition 6.1 above), and a certified checker exists. Uniform L would need the theory V, certificates for `inv`, and the marks `iord`, `split` and `ord`, all in the trusted base.
- *Over P.* The target, the ω-category of ω-categories with lax transformations, is an oriented category, and two-tier L is its internal language. Under P that target is a derived structure whose coherences coh never sees, and Gray contexts become a primitive with their own open problem (G1). Every P-model is an L-model (`pseudo-vs-gray.md` §2.4), so L forecloses nothing, and `ps` marks recover pseudo behaviour where it is wanted.
- *What it costs.* Statements about objects whose own composition interchanges directedly cannot be made, because every object is ordinary. Horizontal composites across objects have to choose a whiskering order.

**What would overturn this:** a construction the project needs whose objects are not ordinary ω-categories.

## 18. Invertibility is a judgment, with evidence where data is needed (2026-11-24)

*Full comparison: `archive/marking-alternatives.md` §§4–5. The proofs are in the live note `marking-alternatives.md`.* Options: (d) proof-irrelevant judgments; (a1) an invertibility type with evidence terms; (a2) marked arrow types; (b) complicial thin cells; (c) modes, one per strictness level.

**Decision: (d) as the decidable core, plus an equation-free evidence layer** (inv-intro and can, without β or η).
- (d) alone gives unique inverses and no evidence to write, but it cannot see an equivalence given by data. No decidable judgment on raw terms can (Theorem 3.3 of the live note), so that evidence has to be syntax.
- (a1) alone makes every use of an invertible cell carry evidence, and gives several inverses to one cell.
- (a2) needs subtyping, or two raw terms for one composite.
- (b) replaces CaTT's core with a simplicial one.
- (c) cannot express `ps`, since pseudo-ness is not determined by objects and 1-cells. Modes do describe the object marks.

§9 later made schemes the general form of these marks. **What would overturn this:** a decidable form of evidence with unique inverses.
