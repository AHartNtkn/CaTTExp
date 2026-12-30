# Chapter 8 as BREP over the multimap judgment (ledger S40(d), S49(f))

> **This note is about an earlier kernel**, whose binding former was BREP. The present kernel has one rule for first and last structures (`spec/kernel-summary.md` §6). The results here are kept for the proofs that cite them.

*Thread "Settle chapter 8's multimap judgment", 2026-12-16. Source of the question: an external review (Anthony, 2026-12-16), recommendation 2: chapter 8 is the last structural outlier beside `coh`, BREP, DESC and the mark schemes, with a second judgment form, planar substitution, corollas, rows, (GB-cut), (GB-dcut) and the one-sort leftovers GB-pt, the duplicate unit row and GB-probe (S49(f)). Either internalize the biclosed structure into BREP, or show the multimap judgment is needed and state it as a first-class principle. Inputs: spec ch. 8, §9.3, `one-sort-closed-structure.md` (S1, S2), `vestigial-review.md` §4.2, §10, `binder-representability.md`, `unified-engine.md` Lemma U4.5.*

*Markers: **[proved here]** a proof written out here; **[argument level]** the steps are given and each is a standard fact or cited, not all details written; **[agda]** machine-checked in `archive/agda/src/`; **[recall]** background, not re-checked.*

---

## 0. Answer

*Update 2026-12-16 (latest): item 3's GB-probe sentence is superseded. Prop. P derives GB-probe only from disk pairs, and at disk pairs GB-probe is derived from the one-index clause (a′) (§7.8, §7.9; argument level, independently checked). The spec now has (a′) in place of GB-probe, and chapter 8 has no heads.*

*Update 2026-12-16 after the independent check (`notes/archive/reviews/chapter8-brep-2026-12-16.md`) and the switch of the kernel to two-tier L (PR 938): see §7. Theorem N's proof is redone in ∞-groupoids (Set fails DESC), S1′ takes amendments (M1)–(M4), Lemma EP takes a triangle coherence, Prop. U passed, and Prop. P's disk-pair base case is repaired through chapter 6's cotensor. The spec now has tt and the unit row at ⊤ in place of GB-pt and the unit row at ⟦D⁰⟧.*

Both halves of the review's alternative hold, in a precise sense.

1. **A second judgment, or some primitive beyond BREP, is necessary (Theorem N, §2) [proved here; agda for a fragment].** No object term built without chapter 8's formers can be the residual A\C, C/A or A\ᵐC, and no unary representability statement (maps W → R are the W-data of a finite cone context over A, C) can define one. The proof is a cardinality bound in the 0-truncated model: every multimap-free former produces sets of size at most max(ℵ₀, |A|, |C|), while the residual at A = ℕ, C = Bool has the 2^ℵ₀ elements of ℕ → Bool. So option S2 of `one-sort-closed-structure.md` §3, read as "corollas and rows become INIT/REP instances in the unary judgment", is impossible for \ and /. What stays open is a unary *primitive* that is not a representability statement (an evaluation functor with its tower of functoriality cells), which is ledger S43(b)'s question (§5, S2′).
2. **Everything else in chapter 8 is BREP, once BREP reads the multimap judgment (§3) [argument level].** Let BREP's apex be a list of objects (Λ concludes (Φ ▸ ∀Δ.Ψ)), and let bound contexts and cone targets contain multimap entries. Then:
   - ⊗ is an initial model, U ⊗ V := μ(X, m : (U, V ▸ X)), and the unit is I := μ(X, x : ( ▸ X));
   - \ and / are limits with a list apex: A\C := ∀().(e : (A, Φ ▸ C)) and C/A := ∀().(e : (Φ, A ▸ C)), and A\ᵐC is the same with the cone entry marked mix(A|Φ);
   - the corollas m, e^ℓ, e^r, e^m and the unit point are generic models and universal cones;
   - every row at every slot is BREP's universal property at empty L, R, curried through \ and / (Lemma R);
   - (GB-cut) is Λ, β, η and the higher clauses, and (GB-dcut) is Λ at an apex list holding a time slot, which is BREP's existing "W ⊗ Dᵏ" clause written as the list (W, ⟦Dᵏ⟧).

   What chapter 8 then adds to the kernel is the multimap judgment with planar substitution, read as maps out of a tensor, and two coincidence axioms that are already in the spec: A1 (I is terminal) and C1′ (A × W is ⊗ with its mixed cells inverted, the (×-out) row). The corolla list, the row table and the two cut schemes leave the head table. This is option **S1′**. It promotes the multimap judgment to the kernel's judgment of maps (a unary map is arity 1). By Theorem N some such primitive is unavoidable, and S1′ makes it the only one.
3. **S49(f) closes either way (§4).** Under the current S1 as well as under S1′:
   - **Unit.** The unit corolla is a point of ⊤ itself, tt : ( ▸ ⊤), with the unit row at ⊤. GB-pt (pt : ( ▸ ⟦D⁰⟧)) and the unit row at ⟦D⁰⟧ are derived by transporting along ⟦D⁰⟧ ≃ ⊤ (Lemma EP) [argument level]. Under S1′, tt itself is the generic point of I.
   - **GB-probe.** The corolla p_{Δ,Θ} and the probe-pair row are derived from the pair row, the evaluation rows, INIT on ⟦Δ⟧, ⟦Θ⟧ and ⟦Δ ⊗ Θ⟧, and INIT's higher clause read through Lemma U4.5 (a model in [⟦Dⁿ⟧, A] is the Gray cylinder) (Proposition P) [argument level]. The substantive step is that a (Δ ⊗ Θ)-diagram and an iterated Δ-diagram of Θ-diagrams are the same data up to invertible cells, which is boundary correction when the two contexts have the same templates. A side effect: the kernel no longer needs the context Δ ⊗ Θ for every pair of shapes (ledger D3), only the derived statement does.
4. **Verdict (§6).** By the evidence, S1′ is the presentation chapter 8 should have. Adoption waits on an independent check of §3 and §4, as S1's did. The S49(f) part (§4) changes chapter 8's corolla list and row table even if S1′ is not adopted.

---

## 1. What chapter 8 has now

| Item | Kind | Spec |
|---|---|---|
| (X₁, …, Xₙ ▸ Z), planar substitution, time slots, inv at a slot by currying | judgment | §8.1 |
| ⊗, \, /, \ᵐ | formers | §8.1 (GB-form) |
| m, e^ℓ, e^r, e^m, p_{Δ,Θ}, pt | corollas | §8.2 |
| pair, probe pair, unit (at ⟦D⁰⟧), left and right evaluation, (×-out), marked evaluation | rows | §8.3 |
| (GB-cut_{ρ,n}), (GB-dcut_{ρ,k}) | template schemes | §8.3 |
| A1: the unit ⊤ is terminal | axiom of the model class | §8.1 |
| gap marks mix(P\|Q) with their clauses | mark judgment | §8.1 |

Chapter 9 §9.6 also uses "the unit row at ⊤" (weakening, (L, ⊤, R ▸ Z) ≃ (L, R ▸ Z)), which is not in the table. The table's unit row is at ⟦D⁰⟧, with vertex pt. That is the duplicate S49(f) names.

---

## 2. Theorem N: the residuals have no unary definition

Write 𝒰 for the **multimap-free kernel**: chapters 1–7 and 9 without chapter 8's judgment and formers, and without the parts of chapter 9 that read them (BREP sources and targets that mention ⊗ or a cotensor [A, –] by an object A that is not a free object ⟦Θ⟧; §9.6's function sets; (×-out)).

**Theorem N [argument level; the proof below fails at step 1 (Set is not a model of DESC), repaired in §7.1 with ∞-groupoids].** Let F be an object term of 𝒰 in context (A : ⋆, C : ⋆), or an object of 𝒰 defined by a representability statement in 𝒰's unary judgment (a BREP instance, possibly with bound part, whose cone target is a finite context over A and C). Then F is not equivalent to A\C, to C/A or to A\ᵐC in some model of the kernel (the Set model, at A = ℕ, C = Bool). In particular there is no derivation in the kernel of an equivalence F ≃ A\C for such F.

*Proof.*
1. **The Set model.** Read the kernel in Set, regarded as an ω-category whose cells above dimension 1 are identities. It is a strict ω-category, so L's coherences exist (every V-relation holds when all 2-cells are identities). Every mark clause holds or is vacuous: `inv` on a coherence is an identity, every object is `grpd_k`, `ord` and `trunc 0`, every mixed cell is an identity, so every gap mark holds. Finite lax, pseudo and partially lax limits are ordinary finite limits. INIT for a positive Δ is the initial model of a finitary essentially algebraic theory: sources are finite limits and colimits of X and of fixed objects, targets are finite limits of X, of Hom_X(x, y) (an equality, a subsingleton) and of cotensors by free objects (the Set reflection of ⟦Θ⟧ is a point, so [⟦Θ⟧, X] = X), cell variables are equations. Such initial models exist in Set [recall: Adámek–Rosický, *Locally presentable and accessible categories*, 3.36]. DESC holds in Set, a topos. Chapter 8 holds too: Set is cartesian closed, the Gray tensor of discrete objects is ×, and both residuals are the function set. A1 and C1′ hold. So Set is a model of the whole kernel, and 𝒰's formers are read there by the constructions just listed.
2. **The size bound.** For sets A, C put κ := max(ℵ₀, |A|, |C|). By induction on 𝒰's object formers, every object term over (A, C) is read as a set of size at most κ: finite limits and finite colimits of sets of size ≤ κ have size ≤ κ; the initial model of a finitary essentially algebraic theory with parameters of size ≤ κ is a subquotient of the set of finite terms over κ constants and finitely many finitary operations, so it has size ≤ κ; a BREP instance with both parts nontrivial is a finite limit evaluated at an initial model (spec §9.3), so it is bounded too; ⟦Γ⟧ for finite Γ is countable; the descent object of DESC is a colimit of a finite diagram. The same bound holds for an object defined by a representability statement in 𝒰's unary judgment: its elements are the ⊤-data of a finite cone context over objects of size ≤ κ, a finite limit.
3. **The residual is too large.** In the Set model, elements of A\C are maps ⊤ → A\C, which by the left row and the unit row are maps A → C. At A = ℕ, C = Bool there are 2^ℵ₀ of them, while F(ℕ, Bool) has at most ℵ₀ elements by step 2. A bijection is impossible by Cantor's theorem. The same holds for C/A and for A\ᵐC, whose elements are the maps A → C (the mix mark holds in Set). ∎

**Agda.** `CaTTExp.Gray.Biclosed.NoUnaryResidual` (`--safe`, no postulates; type-checked locally with Agda 2.6.3) checks step 2 at κ = ℵ₀ (parameters themselves given by codes, e.g. ℕ and Bool) and the Cantor part of step 3, for the fragment of 𝒰's Set readings built from 0, 1, binary sums, binary products (so cotensors by finite sets) and initial algebras of polynomial functors: `elCover` shows every such object is covered by a sequence of finite lists (enumeration by depth), `cantor` that ℕ → Bool has no such cover, and `noSurj` that no code F(A, C) read at A = ℕ, C = Bool (shown to be ℕ and Bool by mutually inverse maps, also at the two variables of `env₂`) has a surjection onto ℕ → Bool. Equalizers and Hom_X(x, y), pullbacks, quotients (the equations of essentially algebraic theories, DESC), the bound for ⟦Γ⟧, BREP instances and representability statements, the identification of A\C's elements with maps A → C, and the Set model's soundness (step 1) are on paper. Independent honesty review 2026-12-16: pass with wording fixes, applied.

**What Theorem N does not say.**
- It says nothing about ⊗. A ⊗ W has |A|·|W| elements in Set, so the size bound does not separate it. (A ⊗ W := μ(X, m : W → A\X) defines it from \, `one-sort-closed-structure.md` §3.)
- It does not exclude a **new unary primitive** for A\C whose rules are not a representability statement: for instance evaluation heads ev_Θ sending a Θ-diagram of elements of A\C to a Θ-diagram in 𝒦(A, C), for every pasting shape Θ, with comparison cells for composites in every dimension. That is an action of a functor on cells of all dimensions, the shape of ledger S43(b) (a classifier A^lax for arbitrary A, or a functor former). §5 records it as S2′.

So the multimap judgment is not the only conceivable way to add the residuals, but some primitive with a two-argument universal property is necessary, and BREP in the unary judgment cannot supply it.

---

## 3. S1′: BREP read in the multimap judgment

### 3.1 The two extensions

*(Amended after the independent check: (M1)–(M4) in §7.2 restrict (E1)–(E2) and are needed for correctness.)*

BREP (spec §9.3, `binder-representability.md` §1) keeps its rules. Two scope restrictions are lifted.

- **(E1) List apex.** The apex of a cone target may be a list Φ of objects, possibly holding time slots ⟦Dᵏ⟧, in place of one object W. A cone target places the apex list among fixed inputs: Ψ(Φ) is a finite context of multimaps whose input lists contain Φ as a consecutive block. BREP-intro concludes Λ c : (Φ ▸ ∀Δ.Ψ), β and η are as before, and the higher clauses are Λ at an apex list with a time slot. With Φ = (W) this is the current rule. BREP's existing higher clause, "W ⊗ Dᵏ in place of W", is the apex (W, ⟦Dᵏ⟧).
- **(E2) Multimap entries.** A bound context Δ may contain multimap entries x : (S₁, …, S_k ▸ T), with the positivity conditions of §9.3 read on T (target) and on the S_i (sources, covariant in X). A cone target may contain multimap entries, with marks (gap marks included), as diagram contexts already carry `inv` marks.

This is the standard notion of representability in a multicategory (Hermida, "Representable multicategories", Adv. Math. 151 (2000) [recall]; closed multicategories, Lambek 1969 [recall]): a tensor is a universal multimap out of a list, and a residual is an object representing multimaps with one fixed input.

### 3.2 Chapter 8's formers as instances

| Former | BREP instance | Generic model / universal cone |
|---|---|---|
| U ⊗ V | μ(X, m : (U, V ▸ X)) | m_{U,V} |
| unit I | μ(X, x : ( ▸ X)) | tt : ( ▸ I) |
| A\C | ∀().(e : (A, Φ ▸ C)), apex Φ | e^ℓ_{A,C} at Φ = (A\C) |
| C/A | ∀().(e : (Φ, A ▸ C)), apex Φ | e^r_{A,C} at Φ = (C/A) |
| A\ᵐC | ∀().(e : (A, Φ ▸ C) with mix(A\|Φ)), apex Φ | e^m_{A,C} |

Positivity: in μ(X, m : (U, V ▸ X)) and μ(X, x : ( ▸ X)) the target is X and the sources do not mention X. The residuals have empty bound part, so BREP-cone is vacuous and they are REP instances.

**Coincidence axioms.** Two identifications are not BREP consequences and stay as axioms. Both are already in the spec.
- **A1:** the map I → lim_ε given by lim_ε's `uni` is invertible (spec §8.1: the unit is terminal). Then ⊤ := lim_ε and I are interchangeable, and tt is a point of ⊤.
- **C1′ / (×-out):** the map μ(X, m : (A, W ▸ X) with mix(A|W)) → A × W given by INIT's rec at κ_{A,W} is invertible (spec §8.3, product row).

Each is an `inv` clause on one derived map, a syntax-directed axiom of chapter 3's mark judgment, like the head-mark clauses.

### 3.3 Rows at every slot (Lemma R)

**Lemma R [argument level].** Under S1′, every row of §8.3 at every slot, with its (GB-cut) and (GB-dcut) instances at every n, k, gap and mode, is derivable.

*Argument.*
1. *Empty L, R.* The pair row (U ⊗ V ▸ Z) ≃ (U, V ▸ Z) is INIT for μ(X, m : (U, V ▸ X)): a model in Z is a multimap (U, V ▸ Z), rec is c, the β cell is ε at n = 0, J2 is uniqueness (n = 1), and the higher clause gives every n. The unit row is INIT for μ(X, x : ( ▸ X)) in the same way. The two evaluation rows are the REP instances themselves: (Φ ▸ A\C) ≃ (A, Φ ▸ C) is Λ, β and η at apex Φ. The marked evaluation row is the same with the mark. (×-out) is C1′ followed by INIT for μ(X, m : (A, W ▸ X) mix).
2. *Slots inside L, R.* For a row ρ at slot i with context L = (L₁, …, L_a), R = (R₁, …, R_b), currying L₁, …, L_a by the left evaluation row and R by the right one gives (L, H₀, R ▸ Z) ≃ (H₀ ▸ L_a\(… \(L₁\(Z/R_b)…)/R₁)) for the row's input H₀, and the same for B. The row at slot i is the empty-context row with target L\(Z/R), conjugated by these equivalences. The conjugation commutes with the restriction r, since precomposition at slot i and currying at the other slots act on disjoint inputs (planar substitution). Cut goals at slot i are the empty-context goals conjugated, with collars from the currying ε's.
3. *Time slots in Φ.* (E1) allows apex lists with time slots, so a time slot stays in its gap, as §8.3 requires. Lax and oplax gaps come from the left and right evaluation REPs, as now. ∎

**Orientation and decidability.** The only directed goal of BREP is Λ on a cell, whose direction comes from its hypothesis, so S1′ admits no reverse cells for the same reason as §8.3. Matching a goal against BREP instances is syntactic (former, apex length, slot position, level), with finitely many candidates bounded by the goal's size, so Lemma GB-dec carries over.

### 3.4 Soundness, exactness, conservativity

- **Soundness in Cat_ω.** Cat_ω with Campion's Gray tensor and its two closures is a biclosed monoidal ∞-category, so its multimaps (X₁, …, Xₙ ▸ Z) := Map(X₁ ⊗ … ⊗ Xₙ, Z) form a representable, closed multicategory. (E1) instances hold because the residuals represent multimaps with one fixed input. (E2) instances reduce to current BREP instances: a multimap entry (S₁, …, S_k ▸ T) is an operation S₁ ⊗ … ⊗ S_k → T, and §9.3's source condition already allows ⊗ with fixed objects. So BREP's soundness argument applies, with no new obligation beyond the ones BREP already carries (B17, the general-Δ cases).
- **Exactness.** S1′ derives exactly S1's corollas, rows and cut goals (§3.2, Lemma R). Conversely, S1′'s new instances, such as μ(X, z : ( ▸ X), s : (A, X ▸ X)) (the free A ⊗ –-algebra, "Gray lists" ⊔ₙ A^{⊗n}), are interpreted by Cat_ω's own constructions. So the free model of S1's chapter 8 stays initial among models under the lax-grid probe base (spec §8.3) for the S1 fragment. The new instances are extensions, sound by the item above. *Open:* initiality for the whole of S1′ with (E2) instances that are not chapter 8 formers. This is BREP's own exactness question, not a chapter 8 one.
- **Conservativity over L (§8.5).** Unchanged: it is stated relative to C5⁺, which is already C5 for the whole kernel, and new BREP instances are covered by "the whole kernel".

### 3.5 What leaves the head table

Under S1′, spec §1.6's chapter 8 rows go: ⊗, \, /, \ᵐ are BREP formers, and the corollas and cut goals are BREP's generic models, legs, Λ, β and η. The multimap judgment stays as the one judgment form beyond §1.2's four, with A1 and C1′ as two mark-judgment clauses, and the gap marks as before.

### 3.6 Interpretation of the multimap judgment in the reference model (for whole-kernel soundness, E11 row 14) [argument level, 2026-12-22; independent check passed with amendments A1–A5, folded in (`reviews/multimap-interpretation-2026-12-22.md`)]

*Thread "Settle chapter 8's multimap judgment", for `kernel-soundness.md` row 14.* The model is the reference model X = S_L(Y) with 𝒱 = ∞Cat^coind, as in `marks-soundness.md` §1.1. It is closed for Campion's Gray tensor (Campion Cor. 3.15). The clauses are for the kernel in which planar substitution is a term former whose laws are cells (form (F) of the review; spec §8.1 states it since 2026-12-22). This holds under S1′ (`Binder/BrepMM`, `Binder/BrepMMSlot`) and under the encoded S1 (`Gray/Biclosed`'s `comp`).

*Independent check 2026-12-22 (`reviews/multimap-interpretation-2026-12-22.md`): **pass with amendments** A1–A5 there, for planar substitution read as a term former. The paragraph "Under S1 this would not be enough" is true of judgmental planar substitution, not of S1 as such, and the cuts are sound directly (§2 there). To be folded in by the author thread.*

**Interpretation clauses.**

| Syntax | In X |
|---|---|
| ⟪S₁ … S_k⟫ (`lst`) | ⟦S₁⟧ ⊗ … ⊗ ⟦S_k⟧, bracketed to the left once and for all, with ⟪⟫ := D⁰ and ⟪S⟫ := ⟦S⟧ |
| a multimap (S₁, …, S_k ▸ T), and its cells | a map ⟦⟪S⟫⟧ → ⟦T⟧, and the cells of 𝒱(⟦⟪S⟫⟧, ⟦T⟧). A time slot ⟦Dᵏ⟧ is the Gray factor Dᵏ (the free object on Dᵏ, INIT's row) |
| ⟪L, f, R⟫ (`act`), planar substitution x ∘ᵢ y | ⟪L, f, R⟫ is 1_L ⊗ f ⊗ 1_R composed with the associativity equivalences of the chosen bracketing, and with the unit equivalences D⁰ ⊗ A ≃ A ≃ A ⊗ D⁰ where a block is empty (review A1). Planar substitution is composition with it |
| ⟪L, α, R⟫ on k-cells (`sc`) | L ⊗ α ⊗ R. For R = [] this is 2-functoriality of L ⊗ – on lax cells. For R nonempty every tower level ≥ 1 is `inv`. Collapse every level (F1, k times), so that α is a k-ball in the space Map(Φ, S), with its boundary. – ⊗ R acts on mapping spaces, so α ⊗ R exists with the right boundary. One collapse at the top would not be enough (review A2, which also checks `BrepMMSlot`'s side condition) |
| `nest`, `unit`, `swap` | the monoidal ∞-category's own structure cells for functoriality, associativity and units of ⊗. Fillers of these types are not unique, because invertible cells between two given maps form a torsor, so the structure cells themselves are chosen. They are natural, hence sections in the sense of `kernel-soundness.md` §6 (review A5) |
| a time slot in a gap that is not last | a map out of ⟦L⟧ ⊗ Dᵏ ⊗ ⟦R⟧ whose faces are `act` at ⟦s⟧, ⟦t⟧. Its `inv` mark says it factors through the collapse in that slot, independent of the order of currying (review A3) |
| cells of maps ⟪Φ⟫ → C/A | there are no `rl`/`rb` for /. They are reached by residual BREP at apex ⟪Φ, Dᵏ⟫, the right row, and then (a′) with lim's horn form. All four are Map(Φ ⊗ Dᵏ ⊗ A, C) in X (review A4) |
| A\C, C/A (`rsd`), with π, Λ, β, η | the right adjoints of A ⊗ – and – ⊗ A. Λ is transposition, π is the counit, and β, η are the triangle cells, which are invertible |
| `rl`, `rb` (Λ, β on cells for \) | transposition of a cell (A, Φ, Dᵏ ▸ C) to (Φ, Dᵏ ▸ A\C). The time slot is last on both sides, so this is the same adjunction applied to Φ ⊗ Dᵏ |
| U ⊗ V and I (`brep` at pt over (X, m : ⟪U, V⟫ → X), resp. (X, x : ⟪⟫ → X)) | ⟦U⟧ ⊗ ⟦V⟧ and D⁰. INIT's universal object represents Map(⟦U⟧ ⊗ ⟦V⟧, –), so it is the tensor itself, with m the identity. The entry's source ⟪U, V⟫ is X-free, so INIT's positivity holds (INIT's row) |

**No coherence of choices is needed.** The laws of planar substitution are cells (the slot laws), not equations, so ⟦–⟧ need not satisfy them strictly. This is C′'s principle: no syntactic equation relates two terms. The bracketing is one choice, made once. The only strict compatibility needed is with substitution of kernel variables, which X has.

**Judgmental planar substitution would not be enough.** If planar substitution were a meta-operation on terms (form (J)), the two bracketings of a triple composite would be one term, and a compositional interpretation would need a strictly associative, unital and interchanging composition compatible with S_L(Y). That is not available (review §1). The distinction is (J) against (F), not S1 against S1′. Spec §8.1 now states (F), so no rectification is owed: **that item is closed as not needed.**

**GB-cut and GB-dcut.** These are proved sound directly, for every row, level, gap and mode, by `reviews/multimap-interpretation-2026-12-22.md` §2. The criterion is: if precomposition with L ⊗ v ⊗ R is an equivalence of mapping spaces for all L, R and Z, then every cut and directed-cut goal has a solution, and the space of solutions is contractible. That review checks the criterion for each row. Lemma R's derivation (§3.3) is not used for this. At levels ≥ 1 it rests on S52(b) and on the slot laws' action on cells (S40(e1)), and both are still open. *(2026-12-23: both are closed at argument level. The cuts at n ≥ 1 are the level-0 goals at longer lists, and composition is a coherence over planar trees: `reviews/cut-goals-higher-levels-2026-12-23.md`, read in `reviews/cut-goals-higher-levels-check-2026-12-23.md` and `reviews/cut-goals-higher-levels-reading-2026-12-23.md`.)*

**Marks.**
- A1, C1′ and (a′): `marks-soundness.md` §4.5.
- Gap marks: `marks-soundness.md` §4.6, for this semantic reading.
- Marks through slots: ⟪L, α, R⟫ preserves `inv` (F2).

**Dependency order.** These are the formers the clauses use, for C′'s head order. No later item is needed by an earlier one.
1. Objects and maps of L.
2. `lst`.
3. `act`, `rsd`'s ∀ and π, and INIT's ⊗ and I.
4. `rsd`'s Λ, β and η; `sc`; the slot laws, which use L's composite coherence.
5. `rl` and `rb`, which use `rsd`'s Λ and β, `sc`, and L's whiskers.
6. A1's inverse (DES); lim for ×, ⊤ and the lax cotensor; then (a′), which is the bridge between kernel k-cells and multimaps with a last slot ⟦Dᵏ⟧, and which cells of maps into C/A use (review A4).
7. κ_{A,W} = Λ_{lim}(c_A, c_W), which uses the unit row and A1.
8. (×-out), the gap marks and \ᵐ, which use `act`, ⊗ and κ. They are encoded by thread "Get the groupoid core by comprehension".

The multimap judgment's ⊗ is the BREP instance at a multimap context, so it comes after `lst`, as `kernel-soundness.md` expects.

**Still open.**
- Gap marks under C′ need their encoding, as in `residuals-unary.md` §10.6.
- ccoh's multi-slot outputs need the same (S2^cl only).
- The slot laws' action on cells (S40(e1)) adds more fillers of the same kind as `nest`, `unit` and `swap`. They are covered by the same clause once they are encoded.

---

## 4. S49(f): the one-sort leftovers

These hold under S1 (current) and under S1′.

### 4.1 Lemma EP: transporting a row along an equivalence

**Lemma EP [argument level; step 3 needs the triangle coherence of (θ, θ′), §7.3].** Let ρ be a row with H = (L, X, R ▸ Z), vertex v : (Φ_v ▸ X) at slot i, so r(x) = x ∘ᵢ v and B = (L, Φ_v, R ▸ Z), with all its (GB-cut) and (GB-dcut) instances. Let e : (Y ▸ X) and e′ : (X ▸ Y) be mutually inverse up to invertible cells θ : e′ ∘ e ≅ 1_Y and θ′ : e ∘ e′ ≅ 1_X. Put v′ := e′ ∘ v : (Φ_v ▸ Y) and let ρ′ be the row H′ = (L, Y, R ▸ Z) → B, r′(x′) = x′ ∘ᵢ v′. Then every (GB-cut_{ρ′,n}) and (GB-dcut_{ρ′,k}) goal is a derived term.

*Argument.*
1. r′ = r ∘ e′* where e′*(x′) := x′ ∘ᵢ e′ : H′ → H, because planar substitution is associative (x′ ∘ᵢ (e′ ∘ v) = (x′ ∘ᵢ e′) ∘ᵢ v; if the kernel's composition is only associative up to a coherence, the two differ by an invertible cell, which is absorbed into the collars below).
2. e′* has the pseudo-inverse e*(x) := x ∘ᵢ e: e* e′* x′ = x′ ∘ᵢ (e′ ∘ e), connected to x′ by x′ ∘ᵢ θ, which is invertible because whiskering into a slot is a map of one-hole homs and preserves inverse data (L's coherences in the hom, chapter 3's (COH-cert) for the coherence parts). Likewise e′* e* ≅ 1 by θ′.
3. A restriction with a pseudo-inverse has the relative lifting property of (GB-cut): given an invertible n-ball b of B, a sphere u′ of H′ and a collar a′ : r′(u′) ⊨ b|_∂, apply (GB-cut_{ρ,n}) to (b, e′*(u′), a′) to get c with boundary e′*(u′) and ε. Then e*(c) has boundary e* e′*(u′), and adjoining the invertible collars u′ ∘ᵢ θ on every face of ∂Dⁿ in order of dimension (the `glue` composite of §8.3's collars) gives c′ with boundary exactly u′. The comparison r′(c′) ⊨ b is ε pasted with the images of the collars under r. (GB-dcut) is the same with a time slot in a fixed gap, which whiskering does not move. ∎

This is the standard fact that a functor with a weak inverse is a weak equivalence, run in the template syntax.

### 4.2 The unit: one corolla, one row

**Change.** Replace (GB-pt) pt : ( ▸ ⟦D⁰⟧) by **(GB-unit) tt : ( ▸ ⊤)**, and the unit row at ⟦D⁰⟧ by the **unit row at ⊤**: H = (L, ⊤, R ▸ Z), B = (L, R ▸ Z), r(x) = x ∘ᵢ tt. This is the row chapter 9 §9.6 already calls weakening.

**Proposition U [argument level].** pt and the unit row at ⟦D⁰⟧, with all their cut instances, are derived.

*Argument.* ⟦D⁰⟧ ≃ ⊤ by e := ! : ⟦D⁰⟧ → ⊤ (lim_ε's `uni`) and e′ := η_x : ⊤ → ⟦D⁰⟧ (the generic point of μ(X, x : ⊤ → X)), with ! ∘ η_x ≅ 1_⊤ by `uni` and η_x ∘ ! ≅ 1 by INIT's uni₀. These are the cells `Binder/OneSignature` already checks as well-typed (their invertibility is ledger S26e). Put pt := η_x ∘ tt, and apply Lemma EP with X := ⊤, Y := ⟦D⁰⟧, v := tt. ∎

**Why a nullary corolla stays under S1.** A row removes an input by precomposing with a nullary multimap, so some nullary multimap into the unit is needed. tt is that one, and pt is now derived from it. Under S1′, tt is the generic point of I = μ(X, x : ( ▸ X)), so no corolla is left.

### 4.3 GB-probe

**Proposition P [argument level; the independent check found that step 3 is the probe-pair row at disk pairs in another form, so this proves only the reduction to disk pairs; repaired base case in §7.4].** The corolla p_{Δ,Θ} : (⟦Δ⟧, ⟦Θ⟧ ▸ ⟦Δ ⊗ Θ⟧) and the probe-pair row, with all cut instances, are derivable from: the pair, unit, left and right evaluation rows (with their cuts); INIT at level 0 for ⟦Δ⟧ = μ(Δ_Δ), ⟦Θ⟧ and ⟦Δ ⊗ Θ⟧; INIT's derived higher clause (spec §9.3) read through Lemma U4.5 of `unified-engine.md`; and boundary correction by (DES).

*Argument.* Write T for an arbitrary target object.
1. **Elements of a right residual.** By the right row and the unit row, maps ⊤ → T/⟦Θ⟧ are maps ⟦Θ⟧ → T, and a k-cell between two of them is, by the cut instances at level k, a multimap (⟦Dᵏ⟧, ⟦Θ⟧ ▸ T) with the time slot first: an oplax k-cell between maps ⟦Θ⟧ → T.
2. **Its cells, by INIT on ⟦Θ⟧.** By the left row, (⟦Dᵏ⟧, ⟦Θ⟧ ▸ T) ≃ (⟦Θ⟧ ▸ ⟦Dᵏ⟧\T), a Θ-diagram in ⟦Dᵏ⟧\T by INIT on ⟦Θ⟧. Its j-cells are, by the same two steps with the slot on the other side, lax j-cells between maps ⟦Dᵏ⟧ → T.
3. **Base case, by INIT's higher clause.** A lax j-cell between maps out of ⟦Dᵏ⟧ = μ(Δ_{Dᵏ}) is a model morphism into the lax cotensor T/⟦Dʲ⟧ (spec §9.3, higher). Δ_{Dᵏ} is hom-shaped (Lemma U4.5's hypothesis, with B = ⊤), so such a model with fixed boundary is a substitution of the cylinder context Dᵏ ⊗ Dʲ relative to Dᵏ ⊗ ∂Dʲ, entry index first. That is a (Dᵏ ⊗ Dʲ)-shaped diagram in T relative to its boundary.
4. **Assembly.** Steps 1–3 identify a map ⟦Δ⟧ → T/⟦Θ⟧ (by INIT on ⟦Δ⟧) with a family indexed by pairs (a, b) of cells of Δ and Θ, whose (a, b) component is a (D^{|a|} ⊗ D^{|b|})-diagram in T relative to its boundary, compatible on faces up to the invertible cells of INIT's β at each stage. Where the context Δ ⊗ Θ exists (spec §5.3.2 when Θ is a disk, through T_n; in general ledger D3), its basis is the pairs a ⊗ b, and the boundary of a ⊗ b is the boundary of the top cell of D^{|a|} ⊗ D^{|b|} under (a, b), since T_n's boundary templates are the cylinder's. The family is then a (Δ ⊗ Θ)-diagram in T after boundary correction entry by entry in order of dimension. Each correction is a composite of whiskered invertible cells (β's and their (DES) inverses), as in `binder-representability.md` Proposition B.1 step 1, so it needs no coherence beyond composition and whiskering. *Fallback:* if the boundary templates of the iterated cylinders and of Δ ⊗ Θ differ by more than entry order (they are both found by RC lifts), the two contexts are related by a context equivalence of the kind Lemma U4.6 builds, which in L is Conjecture U4.6-L (FULL and EL) at the contexts Δ ⊗ Θ (ledger S37(e′); outbox). *Where D3 gives no context Δ ⊗ Θ,* the iterated family is itself the meaning of a map ⟦Δ⟧ ⊗ ⟦Θ⟧ → T, and nothing more is needed. So deriving GB-probe also removes the kernel's dependence on D3: the corolla p_{Δ,Θ} needs the context Δ ⊗ Θ, the derived statement does not.
5. **p.** Take T := ⟦Δ ⊗ Θ⟧ and the generic diagram η_{Δ⊗Θ}. Step 4 turns it into a map g : ⟦Δ⟧ → ⟦Δ ⊗ Θ⟧/⟦Θ⟧, and p := e^r ∘ (g, 1_{⟦Θ⟧}).
6. **The row.** For any Z, both (⟦Δ ⊗ Θ⟧ ▸ Z) (by INIT on ⟦Δ ⊗ Θ⟧) and (⟦Δ⟧, ⟦Θ⟧ ▸ Z) (by steps 1–4 with T := Z) are equivalent to (Δ ⊗ Θ)-diagrams in Z. Restriction along p corresponds to pushing the generic diagram forward along x, which by INIT-J2 (rec_{σ ; x} ≅ rec_σ ; x) is the identity on diagrams up to an invertible cell. So the probe-pair restriction is an equivalence, and its cut instances are the composite equivalences' lifts, as in Lemma EP step 3. ∎

**Status of the steps.** Steps 1–2 and 5–6 use only rules of chapters 7–9. Step 3 is §9.3's derived higher clause plus Lemma U4.5 (argument level, strict model proved relative to cited results). Step 4 is boundary correction, at argument level, with Conjecture U4.6-L as the fallback if the templates differ.

### 4.4 What S49(f) becomes

| Item | Before | After |
|---|---|---|
| GB-pt | corolla | derived: pt := η_x ∘ tt (Prop. U) |
| unit row at ⟦D⁰⟧ | row | derived by Lemma EP (Prop. U) |
| unit row at ⊤ | used in §9.6, not in the table | the table's unit row, vertex tt |
| tt : ( ▸ ⊤) | — | corolla under S1; generic point of I under S1′ |
| GB-probe, probe-pair row | corolla, row | derived (Prop. P) |
| inv mode at a slot | — | closed 2026-12-15 (`vestigial-review.md` §10) |

Under S1 the corolla list goes from six (m, e^ℓ, e^r, e^m, p, pt) to five (m, e^ℓ, e^r, e^m, tt), and the row table from seven rows to six. Under S1′ both are empty.

---

## 5. The options compared

- **S1 (current, adopted 2026-12-14).** One sort, the multimap judgment, six corollas, seven rows, two cut schemes. With §4: five corollas, six rows.
- **S1′ (this note).** One sort, the multimap judgment as the kernel's judgment of maps, BREP with (E1)–(E2), axioms A1 and C1′. No chapter 8 corollas, rows or cut schemes.
- **S2 (no multimap judgment; corollas and rows as INIT/REP instances in the unary judgment).** Impossible for \ and / by Theorem N.
- **S2′ (no multimap judgment; residuals as new unary primitives with an evaluation tower).** Not excluded by Theorem N. It needs a functor former acting on cells of every dimension with comparison cells, the question of ledger S43(b). Open, depends on S43(b).

| | S1 | S1′ | S2 | S2′ |
|---|---|---|---|---|
| Judgment forms beyond §1.2 | multimap | multimap (maps are arity 1) | none | none |
| Universal-construction schemas | BREP + row table + cuts | BREP | BREP | BREP + an evaluation-tower schema |
| Chapter 8 heads in §1.6 | 4 formers, 5 corollas (after §4), cut goals | none | — | 4 formers, ev_Θ for every Θ, comparison cells |
| Possible | yes | yes (§3, argument level) | **no** (Thm N) | yes as S2^cl (`residuals-unary.md`, argument level) |
| Decidable | yes (GB-dec) | yes (BREP matching) | — | depends on S43(b) |
| Sound in Cat_ω | yes | yes | — | yes if S43(b)'s former is |
| New objects beyond S1 | — | free A ⊗ –-algebras and other (E2) instances | — | — |

**Worked examples.**
1. *A lax transformation* α between F, G : B → C. All of S1, S1′: α : (B, ⟦D¹⟧ ▸ C). In S1′ its curried form (⟦D¹⟧ ▸ B\C) is Λ for the REP instance B\C at apex (⟦D¹⟧); in S1 it is c of the left row. Same term up to renaming.
2. *An element as a point.* e : ⊤ → C. S1 (after §4): the unit row at ⊤ gives ( ▸ C), as e ∘ tt. S1′: the same, with tt the generic point of I and A1 giving I ≃ ⊤.
3. *⟦D¹⟧ ⊗ ⟦D¹⟧ ≃ ⟦D¹ ⊗ D¹⟧.* S1 before §4: by the probe-pair row (primitive). After §4 and in S1′: Prop. P, with the base case D¹ ⊗ D¹ from INIT's higher clause on ⟦D¹⟧.
4. *Free monoid for the Gray tensor.* S1: not expressible as one former (μ's sources may use ⊗ with fixed objects, so μ(X, z : ⊤ → X, s : A ⊗ X → X) works, but needs ⊗ first). S1′: μ(X, z : ( ▸ X), s : (A, X ▸ X)) directly, the same object.
5. *Function sets.* All: A\ᵐB. In S1′ it is a REP instance with a marked cone entry, and F8 is derived as now (§9.6).
6. *A residual from unary data.* Try A\C := lim of some finite diagram built from A and C, as S2 would need. At A = ℕ, C = Bool it has countably many elements, so it is not ℕ → Bool (Theorem N; `NoUnaryResidual.noSurj`).

---

## 6. Verdict and open items

**By the evidence: S1′.** It removes every chapter 8 universal-construction primitive (corollas, row table, (GB-cut), (GB-dcut)) and reads them as BREP instances. It keeps the multimap judgment, which Theorem N shows cannot be replaced by BREP in the unary judgment, and it states that judgment as the kernel's judgment of maps, of which unary maps are the arity-1 case. It keeps decidability, soundness and conservativity, and it adds objects (free algebras for ⊗-signatures) that S1 reaches only through ⊗ in sources. Adoption waits on an independent check of §3 and §4, as S1's adoption did.

**S49(f) (§4)** changes chapter 8 under S1 too: tt and the unit row at ⊤ replace GB-pt and the unit row at ⟦D⁰⟧, and GB-probe with the probe-pair row become derived. The spec change waits on the same check.

**Open items (owner: this thread unless stated).**
- **S40(d)** independent check of §3 (Lemma R, the BREP instances, soundness) and §4 (Lemma EP, Props. U and P). Requested.
- **S40(e)** if the check passes: spec ch. 8 rewritten as S1′ (BREP instances table in place of §8.2–8.3; (GB-cut)/(GB-dcut) as BREP's clauses at list apices), §9.3 with (E1)–(E2), §1.6's chapter 8 rows removed, and the Agda: a translation of `Gray/Biclosed`'s corollas and template goals into `Binder/Brep` terms over a multimap-entry extension, checked on examples as `Binder/BrepInit` does for INIT.
- **S40(f)** exactness for the whole of S1′ (instances with multimap entries that are not chapter 8 formers): part of BREP's existence/exactness question (B17).
- **S2′** a unary evaluation-tower presentation of the residuals. *Update 2026-12-16: attempted in `residuals-unary.md` (S2^cl, one `coh`-style head family ccoh; argument level, check S40(i)); it does not depend on S43(b).* Not needed by S1′.
- Prop. P step 4: check that T_n's boundary templates agree with the iterated cylinders' (otherwise it rests on Conjecture U4.6-L at Δ ⊗ Θ, already in the outbox under S37(e′)).

---

## 7. Repairs after the independent check (2026-12-16; kernel now two-tier L)

The check (`notes/archive/reviews/chapter8-brep-2026-12-16.md`, thread "Check chapter 8 as BREP instances") passed Lemma R with amendments, Lemma EP with one amendment, and Prop. U. It failed Theorem N's step 1 and Prop. P's step 3. Since PR 938 the kernel's core is **two-tier L** (inner interchange strict, directed only across objects); everything below is stated for it. Lemma R, Lemma EP and Theorem N's repair do not depend on the choice; Prop. P's template step does.

### 7.1 Theorem N in ∞-groupoids (S40(g)) [argument level]

**Statement.** As in §2, with "some model of the kernel" now the model 𝒮 of ∞-groupoids, and with the scope of §7.1.3: F is an object term of 𝒰 over (A, C), or an object defined in 𝒰 by a **cone-shaped** representability statement (a BREP instance in the unary judgment). Then F ≄ A\C, C/A, A\ᵐC in 𝒮 at A = ℕ, C = Bool. Relative to: soundness of two-tier L in a weak model whose cells are all invertible (ledger E11; the comparison Mod(𝕋_L)[W_L⁻¹] ≃ 𝒪 of `semantics-gaps.md` contains the (∞,1)-categories).

*Proof.*
1. **The model 𝒮.** ∞-groupoids, read as an ω-category whose cells above dimension 0 are all invertible. Chapter 8 reads as in Set: ⊗ is ×, both residuals are the mapping space, the gap marks, A1 and C1′ hold because every cell is invertible. A free object ⟦Θ⟧ is contractible (the free ∞-groupoid on a contractible computad). DESC holds: 𝒮 is an ∞-topos, every map into an ∞-groupoid is cocartesian, and DESC-tr is the classification of n-truncated families by the (n+1)-type of n-types. INIT holds: 𝒮 is presentable and the positivity conditions give an accessible forgetful functor creating limits. Marks: `inv` holds of every cell; `grpd_k`, `trunc n` and `iord` are read as stated; `ord` holds where it is derived. Two-tier L: every directed cell is invertible, so both tiers are interpreted once L is sound in weak models (the relative clause above). Set fails here because DESC fails in Set (spec §9.2: ΩS¹ ≄ ℤ in Set; `Descent/InitNotDesc`), which the first version missed.
2. **The bound.** Let 𝒞 be the ∞-groupoids of **countable homotopy type**: countably many components and countable homotopy groups at every base point (the ℵ₁-compact objects of 𝒮 [recall: HTT §5.4.1–5.4.2]). 𝒞 is closed under finite limits (long exact sequences), countable colimits and truncation. By induction on 𝒰's formers every object term over (A, C) with A, C ∈ 𝒞 lies in 𝒞:
   - finite lax, pseudo and partially lax limits are finite limits in 𝒮;
   - ⟦Θ⟧ is contractible;
   - μΔ for a finitary positive Δ with parameters in 𝒞 is the colimit of an ω-chain of finite limits and colimits of objects of 𝒞 (the free algebra of an ω-accessible monad on a countable object), so it is in 𝒞; a BREP instance with both parts nontrivial is a finite limit evaluated at such a μΔ;
   - DESC's glue is the total space of a family with fibres in 𝒞 over a base in 𝒞, which is in 𝒞 (long exact sequence of the fibration, countable union over components);
   - a cone-shaped representability statement defines an object whose points are the ⊤-data of a finite cone context over objects of 𝒞, a finite limit.
3. **The residual.** In 𝒮, A\C is Map(A, C). Map(ℕ, Bool) is discrete with 2^ℵ₀ components, while every object of 𝒞 has countably many. So no equivalence. ∎

**Agda.** `NoUnaryResidual` stays a correct shadow: its codes (0, 1, +, ×, initial algebras of polynomial functors, with discrete parameters) denote discrete objects, the same in Set and in 𝒮, and the module checks the count for them. Its header now says the model is 𝒮 and the module covers the 0-truncated part.

**7.1.3 Scope.** Theorem N excludes cone-shaped representability (apex W). It does not exclude a unary rule with W in a source beside a fixed object, such as the old (exp): maps W → [A, C] ≃ maps A × W → C. That is a unary primitive for A\ᵐC and it works (it was a kernel rule before F8 was derived, spec §9.6). For the lax residual the analogue needs a primitive ⊗ in the unary judgment, whose own universal property is again two-argument. So §5 gains **S2″**: unary rules with W under × or under a primitive ⊗ beside a fixed object; for A\ᵐC this is (exp), for A\C it is S2′'s question in another form. The conclusion "some primitive with a two-argument universal property is necessary" stands.

### 7.2 S1′ amendments (S40(h))

- **(M1) Variance of cone-target entries (needed for correctness).** In a multimap entry of a cone target: each bound sort Xᵢ occurs only in the output, under the target condition; the sources are Xᵢ-free apart from the apex block; the apex block Φ occurs exactly once, as one consecutive block of inputs, never in an output; Φ may be empty. Without the first clause a target like (X, Φ ▸ C) is contravariant in the model and its limit over models is the value at a terminal model, so Λ/β/η would be unsound. The empty apex is used by Lemma R for the unit row inside L, R: ( ▸ L\(Z/R)) ≃ (L, R ▸ Z).
- **(M2) Gap marks in Δ.** Bound contexts may carry gap marks on multimap entries, carried to the generic model by BREP-mark. (×-out)'s μ(X, m : (A, W ▸ X) mix(A|W)) needs this. Sound because, by C1′, its models are the models of μ(X, m : A × W → X).
- **(M3) Time slots curried into the target.** Lemma R step 3 covers a slot after the row's input (it goes into the apex). A slot in a gap left of the input is curried into the target (as ⟦Dᵏ⟧\(…)), and the (GB-dcut) goal becomes a level-0 factorization through INIT into a residual with prescribed faces u^±: factor to d₀ := rec(b), connect d₀'s faces to u^± by the n = 1 cut (uniqueness), and correct the boundary with §8.3's `glue` collars. Step 2's commutation of r with currying at other slots is BREP's naturality in W, (C1); the row's vertex is a 0-cell, so no interchange is used, and the argument is the same under two-tier L.
- **(M4) Status and wording.**
  - Under S1′ the cuts at n ≥ 1 are *derived* only as far as BREP's higher clauses and (C1)–(C4) are (S52(b): Proposition B.1 is proved at level 0, the higher levels are a sketch). Soundness is unchanged. So adopting S1′ ties derivability of chapter 8's cuts to S52(b). *(2026-12-23: no longer. Under the sheet's rules the cuts at n ≥ 1 are the level-0 goals at longer lists, `reviews/cut-goals-higher-levels-2026-12-23.md`, read in `reviews/cut-goals-higher-levels-reading-2026-12-23.md`.)*
  - (E1) is not only a lifted scope restriction of a limit rule: residuals are not limits, and their content is Gray closedness, the fact the S1 rows assert. The unification is at the level of the schema (Hermida's representable multicategories).
  - Under S1′, A1 changes kind: an `inv` clause on the derived map I → lim_ε, listed with C1′ as a mark-judgment clause (§3.5).
  - (E2) sources: entries such as (X, X ▸ X) (a Gray monoid) have X ⊗ X in the source. §9.3's "⊗ with fixed objects" does not cover that; admit it explicitly (⊗ preserves filtered colimits in each variable, so the diagonal preserves sifted colimits and the source is accessible).

With (M1)–(M4), §3.2's instance table and Lemma R pass at argument level (check §2). Decidability: the cone-target check is syntactic once (M1) is stated.

### 7.3 Lemma EP with the triangle coherence

Step 3's comparison r′(c′) ⊨ b restricts on the boundary to a′ composed with the loop formed by u′ ∘ θ ∘ e′ and u′ ∘ e′ ∘ θ′, which is the identity only if (θ, θ′) satisfy the triangle identity. Repair: first **adjointify** the equivalence: keep θ and replace θ′ by θ″ := the composite of θ′⁻¹-whiskered, θ-whiskered and θ′ cells (the standard half-adjoint construction; the inverses come from (DES)), which satisfies θ e′ ≅ e′ θ″ by a 3-cell built from L's coherences in the hom. At level n the same is done one dimension up, using the level-(n−1) triangle cell. Then step 3 runs with (θ, θ″) and the comparison restricts to a′ exactly. Nothing here reads interchange across objects; it holds under two-tier L. Prop. U is unaffected (it only applies Lemma EP).

### 7.4 Prop. P′: the disk-pair base case through chapter 6's cotensor (S49(f)′) [argument level]

The check showed that step 3 of Prop. P is the probe-pair row at disk pairs in disguise: unrolling INIT and the rows alternates (⟦Dᵐ⟧, ⟦Dⁿ⟧ ▸ T) ↔ (⟦Dⁿ⟧, ⟦Dᵐ⟧ ▸ T) and never reaches cells of T, and Lemma U4.5 supplies the identification only in the strict model. The repair reads the cells through **chapter 6's lax cotensor**, a limit whose higher clauses are stated in plain cells of T, and uses chapter 8 only at level 0.

Fix m, n ≥ 0 and T. Put L_n := lim_{(Dⁿ)°}(const T), chapter 6's lax cotensor (§6.5).

1. **Level-0 identification (time-slot reading).** For every object W, a multimap (W, ⟦Dⁿ⟧ ▸ T) is a lax n-cell between maps W → T (spec §8.1: a time slot at the rightmost gap of a unary multimap is an ambient cell), and an ambient n-cell between maps W → T is, up to the unit coherences of L, a cone with apex W over const T of shape (Dⁿ)° (chapter 5, §5.4.1; the cone over a constant globe is a pasting context, where FULL and EL hold). By L_n's universal property at level 0 this is a map W → L_n. The check agreed that this level-0 step goes through (its §3.3 (i)); spec §8.4 already asserts it ("all three represent the same functor").
2. **Object equivalence.** Step 1 for all W, with the right row (Φ ▸ T/⟦Dⁿ⟧) ≃ (Φ, ⟦Dⁿ⟧ ▸ T) on one side and L_n's `uni` on the other, gives maps T/⟦Dⁿ⟧ ⇄ L_n (the images of the two identities). Their composites correspond to the identity data, so by uniqueness (the n = 1 cut of the right row, resp. `uni` at level 1) they are connected to the identities by invertible cells. So T/⟦Dⁿ⟧ ≃ L_n as objects, and by Lemma EP (§7.3 form) maps and cells into the one transport to the other at every level.
3. **INIT on ⟦Dᵐ⟧ into L_n.** (⟦Dᵐ⟧, ⟦Dⁿ⟧ ▸ T) ≃ (⟦Dᵐ⟧ ▸ T/⟦Dⁿ⟧) (right row) ≃ (⟦Dᵐ⟧ ▸ L_n) (step 2) ≃ Dᵐ-models in L_n (INIT, ⟦Dᵐ⟧ = μ(Δ_{Dᵐ})).
4. **Cells of L_n are cylinder data in T.** A Dᵐ-model in L_n is a point of L_n for each object of Dᵐ and a k-cell of 𝒦(⊤, L_n) for each k-cell of Dᵐ. By chapter 6's horn form (§6.2), a k-cell of 𝒦(⊤, L_n) with given boundary is the Tr_k data over the constant (Dⁿ)° diagram with apex ⊤, which are plain cells of T. This step reads cells of L_n by L_n's own rule, never through chapter 8's rows, which is why the alternation of Prop. P step 3 does not arise.
5. **Assembly.** The family of step 4, indexed by the cells of Dᵐ, is a substitution of the context assembled from the Tr_k(const; ⊤), relative to their shared faces, after boundary correction by the invertible cells of INIT's and `uni`'s β (composites of whiskered invertible cells, as in Prop. B.1 step 1). Its generators are the pairs (a, b) of cells of Dᵐ and Dⁿ, as in T_m's Dᵐ ⊗ Dⁿ (spec §5.3.2). **Template agreement:** if the boundary templates of the assembled context and of T_m's Dᵐ ⊗ Dⁿ agree up to entry order, the two contexts are the same and the family is a (Dᵐ ⊗ Dⁿ)-diagram in T. Otherwise they are two contexts with the same strict image in one object, and under two-tier L the comparison is **Conjecture U4.6-L** (FULL and EL) at these contexts (ledger S37(e′); partially answered). Both are cylinder contexts of globes, strong Steiner (Steiner 2004; Ara–Maltsiniotis [recall]).
6. **Conclusion.** (⟦Dᵐ⊗Dⁿ⟧ ▸ T) ≃ (Dᵐ ⊗ Dⁿ)-diagrams in T (INIT). With steps 3–5, (⟦Dᵐ⟧, ⟦Dⁿ⟧ ▸ T) ≃ (⟦Dᵐ⊗Dⁿ⟧ ▸ T) for every T. p_{Dᵐ,Dⁿ} is the image of the generic diagram at T := ⟦Dᵐ⊗Dⁿ⟧, and the probe-pair row at (Dᵐ, Dⁿ) is restriction along it, an equivalence by Prop. P step 6's argument. Higher cut instances: each link is an equivalence at all levels (the right row's cuts, Lemma EP for step 2, INIT's higher clause for steps 3 and 6, L_n's horn form at all levels for step 4), and the composite's lifts come from Lemma EP step 3. ∎

With Prop. P steps 1–2 and 4–6 (which the check passed as a reduction to disk pairs), GB-probe is derived at every (Δ, Θ), relative to: the time-slot reading at level 0; chapter 6's horn form at every level (stated for every Γ; built in Agda for globular Γ of dimension ≤ 1 at every n, ledger S27(e′)); and template agreement or U4.6-L in step 5 here and step 4 of Prop. P. **Fallback (check §3.3 (ii)):** under S1′, state "⟦Dᵐ ⊗ Dⁿ⟧ → ⟦Dᵐ⟧ ⊗ ⟦Dⁿ⟧ is `inv`" as one coincidence scheme beside A1 and C1′.

### 7.5 What the spec takes now

- **Taken (passed the check):** tt : ( ▸ ⊤) and the unit row at ⊤ replace GB-pt and the unit row at ⟦D⁰⟧ in spec §8.2–8.3, §1.6; pt and the ⟦D⁰⟧ row are derived (Prop. U with Lemma EP as in §7.3). The Agda `Gray/Biclosed` still encodes pt at ⟦D⁰⟧ (equivalent by Prop. U).
- **Waiting on the re-check of §7:** GB-probe at general shapes (§7.4), S1′ (§3 with §7.2).

### 7.6 Open items (owner: this thread)

- **Re-check of §7.1, §7.3, §7.4** (independent). Requested.
- **S40(g)** done in §7.1 at argument level, relative to weak soundness of L (E11).
- **S40(h)** done in §7.2; goes into S40(e)'s spec text.
- **S49(f)′** §7.4; template agreement in step 5 (and Prop. P step 4) to be checked against T_m's templates, else U4.6-L.
- **S49(f) Agda:** move `Gray/Biclosed`'s unit corolla to a point of ⊤ (needs a ⊤ formula in `Fm`, or the `OneTop` ⊤ through `Binder/Multimap`).
- **S2″** recorded (§7.1.3); its A\C case is S2′, depending on S43(b).

### 7.7 Prop. P″: the disk-pair base case without the object equivalence (S49(f)″) [argument level]

The re-check (addendum to `notes/archive/reviews/chapter8-brep-2026-12-16.md`) passed §7.1, §7.3 and §7.4 at level 0, and found step 2 of §7.4 circular for n ≥ 1: the cell T/⟦Dⁿ⟧ → L_n → T/⟦Dⁿ⟧ ≅ 1 and the n = 1 cut's ball are two-slot multimaps (T/⟦Dⁿ⟧, ⟦Dⁿ⟧, ⟦D¹⟧ ▸ T), and building them from L_n's Tr₁ data is the disk-pair claim at (n, 1). Step 6's higher cuts used step 2. The repair drops step 2 and reduces every level to level 0 at another target.

1. **Level 0, for every target.** For every object T: (⟦Dᵐ⟧, ⟦Dⁿ⟧ ▸ T) is, by the time-slot reading with W := ⟦Dᵐ⟧ (§7.4 step 1), a cone with apex ⟦Dᵐ⟧ over const T of shape (Dⁿ)°, i.e. a map ⟦Dᵐ⟧ → L_n(T); by INIT a Dᵐ-model in L_n(T); by L_n(T)'s horn form, cylinder data in T; by assembly (§7.4 step 5) and INIT on ⟦Dᵐ ⊗ Dⁿ⟧, a map ⟦Dᵐ ⊗ Dⁿ⟧ → T. Write Φ_T : (⟦Dᵐ⊗Dⁿ⟧ ▸ T) → (⟦Dᵐ⟧, ⟦Dⁿ⟧ ▸ T) for restriction along p, and Ψ_T for the composite of the steps just listed, in the other direction. Each step is a level-0 universal property (time-slot reading, lim's Λ/β, INIT's rec/β, uni in horn form) or a boundary correction by invertible cells, so Ψ_T Φ_T ≅ 1 and Φ_T Ψ_T ≅ 1 at level 0 (the β cells, and J2/η for uniqueness).
2. **Naturality in T.** Every step is natural in the target up to invertible cells: postcomposition with g : T → T′ sends cones to cones and models to models (lim's (C1)-type naturality, INIT-J2's rec_{σ;g} ≅ rec_σ ; g), and boundary corrections are whiskered along g. So Φ and Ψ commute with postcomposition up to invertible cells, coherently (the cells are composites of β's whiskered along g).
3. **Higher levels as level 0 at another target.** A (GB-dcut) instance of the probe-pair row at level k has its time slot at gap 0 or gap 1 of H = (⟦Dᵐ⊗Dⁿ⟧ ▸ T), hence at gap 0 or gap 2 of B = (⟦Dᵐ⟧, ⟦Dⁿ⟧ ▸ T); a planar cut never puts it between the pair. At gap 2, the right row curries it into the target: (⟦Dᵐ⟧, ⟦Dⁿ⟧, ⟦Dᵏ⟧ ▸ T) ≃ (⟦Dᵐ⟧, ⟦Dⁿ⟧ ▸ T/⟦Dᵏ⟧), and the same on H. At gap 0 the left row gives target ⟦Dᵏ⟧\T. The prescribed boundary u^± becomes prescribed images under the face maps T/⟦Dᵏ⟧ → T/⟦Dᵏ⁻¹⟧ (restriction along ⟦s⟧, ⟦t⟧). A (GB-cut) instance at level n with an invertible n-ball is the same with ⟦Dⁿ⟧ curried and the `inv` mark read by currying (§8.1).
4. **The relative correspondence.** By step 2 applied to the face maps, Φ_{T/⟦Dᵏ⟧} and Ψ_{T/⟦Dᵏ⟧} commute with the faces up to invertible cells. So given b at target T/⟦Dᵏ⟧ and a lift u^± of its faces, Ψ(b) has faces connected to u^± by invertible cells, and the `glue` collars (§8.3) correct its boundary to u^± exactly; this is d. The comparison r(d) ⊨ b is the level-0 cell Φ Ψ b ≅ b at target T/⟦Dᵏ⟧, pasted with the collar images.
5. **ε coinductively.** The comparison of step 4 is itself a level-(k+1) goal relative to its boundary, and is obtained by step 3–4 at target T/⟦Dᵏ⁺¹⟧. Each level uses only level 0 at a new target, so the construction is a coinductive family indexed by the level, with no level depending on a higher one. ∎

No step builds a two-slot multimap from L_n's data at a higher level, so the circularity found by the re-check does not arise: the only two-slot multimaps used are the given b and the targets' residuals, handled by the left and right rows.

**Step 5 of §7.4 (template agreement) and R1's one-cut class.** Theorem 6.6 of `conjectures/answered/gray-catt-relative-coherence-steiner-2026-12-14.md` gives EL and FULL for L on contexts that are one-cut extensions of a graph B: every positive-dimensional variable outside B has its 0-source in U and its 0-target in V for a fixed partition B₀ = U ⊔ V with no edge from V to U, and F of the context is strong Steiner on the declared variables. For Dᵐ ⊗ Dⁿ take B the 1-skeleton:
- **m ≤ 1 or n ≤ 1: one-cut.** For m = 1, n ≥ 2 the cells of dimension ≥ 2 are i ⊗ b ((i,0) → (i,1)) and a ⊗ b ((0,0) → (1,1)); U = {(0,0), (1,0)}, V = {(0,1), (1,1)} works, and the 1-cells (0,j) → (1,j) and (i,0) → (i,1) never go from V to U. The case n = 1 is the mirror; m or n = 0 is a globe. So the fallback is **proved** for these pairs, and step 5 holds there whether or not the templates agree.
- **m, n ≥ 2: not one-cut.** Write c : x → x′ for a 1-cell and d a 2-cell of Dⁿ with 0-source and 0-target x, x′, and likewise y, y′ in Dᵐ. The cell (a 2-cell of Dᵐ) ⊗ x′ has 0-target (y′, x′) and 0-source (y, x′), while y ⊗ d has 0-source (y, x) and 0-target (y, x′). So (y, x′) is the 0-target of one cell of dimension ≥ 2 and the 0-source of another, which puts it in both V and U. These pairs are an instance for the U4.6-L line (ledger S37(e′)), unless the templates agree up to entry order.

**Status.** Prop. P″ at argument level; re-check requested. Until it passes, GB-probe at disk pairs stays a kernel rule (the reduction from all shapes to disk pairs passed). For m, n ≥ 2 step 5 additionally needs template agreement or U4.6-L. Fallback: the coincidence scheme (§7.4, check §3.3 (ii)).

### 7.8 Outcome for GB-probe (S49(f)‴): it is the kernel's mixed-cell primitive

Addendum 2 of the review found that Prop. P″'s level-0 ε, an invertible cell Φ Ψ b ≅ b in (⟦Dᵐ⟧, ⟦Dⁿ⟧ ▸ T), is a two-slot cell (⟦Dᵐ⟧, ⟦Dⁿ⟧, ⟦D¹⟧ ▸ T), and nothing in the kernel produces it: the time-slot reading covers one slot, and step 5's coinduction defers the cell forever. This is the third repair in which the same cell reappears. The diagnosis:

- **The missing cell is the level-1 time-slot reading.** Every route to a (Dᵐ ⊗ Dⁿ)-cell of T from two independent cells passes through a two-input multimap applied to two higher cells. The kernel has no rule for that except the probe-pair row: (MIX-intro)'s sq(t; a, b) reads it "through the probe-pair row at ⟦D¹ ⊗ D¹⟧" (spec §8.1), and the comparison j : ⟦Dᵐ⊗Dⁿ⟧ → ⟦Dᵐ⟧ ⊗ ⟦Dⁿ⟧ that the review's repair (ii) would mark `inv` needs the same cells (m applied to two generic cells), so j is not available either.
- **So GB-probe at disk pairs is not a one-sort leftover.** It is the kernel's mechanism for mixed (Gray) cells. S49(f) treated it as a candidate leftover; the evidence of §7.4–7.7 and the three checks says it is load-bearing.
- **Semantically there is no gap.** In any model where multimaps are Map(X₁ ⊗ … ⊗ Xₙ, Z) for an associative ⊗, the level-0 reading for all W gives every level, since (W ⊗ Dⁿ) ⊗ D¹ is again W′ ⊗ D¹. So a countermodel showing the cell underivable (the review's move (b)) must read multi-slot types non-associatively, i.e. leave the planar-multicategory semantics the judgment is designed for. That is why the cell is plausibly underivable syntactically and harmless semantically.

**The equivalent one-index form (a′).** The level-0 reading gives a canonical map κ_n : T/⟦Dⁿ⟧ → L_n(T) = lim_{(Dⁿ)°}(const T) (the reading applied to e^r : (T/⟦Dⁿ⟧, ⟦Dⁿ⟧ ▸ T)). The clause "κ_n `inv`" says chapter 8's residual by a disk is chapter 6's lax cotensor, which spec §8.4 asserts and which is derivable only at level 0. With it, §7.4's step 2 is given rather than circular, and §7.4 derives the probe-pair row at every disk pair, unconditionally when min(m, n) ≤ 1 (one-cut, §7.7) and relative to template agreement or U4.6-L when m, n ≥ 2; Prop. P then gives every (Δ, Θ) under the same condition. (a′) is indexed by n alone, against GB-probe's pairs (Δ, Θ), and it has A1's form (an `inv` clause on a canonical comparison).

**Decision, by the evidence.**
- The kernel keeps GB-probe for now. Replacing it by (a′) would make the kernel weaker at m, n ≥ 2 until the template-agreement / U4.6-L instance is settled, and standard 4 (most general until a concrete reason) argues against a conditional weakening.
- Spec §8.4's claim that C/⟦Θ⟧ and chapter 6's lax cotensor "represent the same functor" is corrected: they agree at level 0 by derivation, and at higher levels through the probe-pair row (equivalently (a′)).
- Once the Dᵐ ⊗ Dⁿ (m, n ≥ 2) comparison is settled, (a′) replaces GB-probe: one scheme indexed by n, with every probe derived. **Settled in §7.9:** the comparison is a one-cut instance once the contexts are read in 𝒦(⊤, T), as they must be.
- The underivability question (b) stays recorded, low priority (owner this thread). It is not posed to researchers: it is a question about this kernel's syntax, which cannot be stated without the project's rules (rule 2's self-containment), and the semantic remark above shows it carries no mathematical content beyond that.

**S49(f) final state.** GB-pt and the unit row at ⟦D⁰⟧: removed (spec, Prop. U). GB-probe: kept, as the mixed-cell primitive, with a recorded one-index replacement (a′) pending the m, n ≥ 2 comparison. The inv mode at slots: closed 2026-12-15.

### 7.9 GB-probe from (a′) at every disk pair (S49(f)⁗) [argument level; independently checked: passes with one repair]

*Independent check 2026-12-16 (`archive/reviews/chapter8-brep-2026-12-16.md` Addendum 3): step 1 and the gap-2 route pass. The gap-0 / level-0 bullet of step 2 does not pass as written, for two reasons. Its comparison cells land at gap 1 of B, while the probe row's templates put them at gap 0 or 2, at gap 2 for n = 0. And B′'s gap-0 cells are oplax, not cells of the unary hom. Repair in Addendum 3 B.4: gap 0 is read as the points of (T/⟦Dⁿ⟧)/⟦Dᵐ⟧ ≃ L_m L_n T through (a′) twice, and level 0 comes from the gap-2 route. To be folded in here by the author thread, with Lemma C's composition step stated (Addendum 3 B.2).*

*Thread "Remove GB-probe from the head table", 2026-12-16. Source: an external review of the repo (Anthony, 2026-12-16) noted that the spec's head table still lists GB-probe while §4.3 reads as deriving it. §4.3 is superseded by §7.4–7.8; this section closes the one gap §7.8 left open for (a′), and checks the higher levels of the (a′) route, which §7.8 asserted without a check.*

**Result.** With the one-index clause **(a′)** (κ_n : T/⟦Dⁿ⟧ → L_n(T) = lim_{(Dⁿ)°}(const T) is `inv`, for every n and T), the probe corolla p_{Dᵐ,Dⁿ} and the probe-pair row at every disk pair (m, n), with all their (GB-cut) and (GB-dcut) goals, are derived, with no condition on m, n. With Prop. P's reduction (checked), GB-probe is derived at every pair of pasting shapes. Relative to: chapter 6's horn form at every level (S27(e′)); INIT's derived higher clause and the left and right rows' cuts at every level (S52(b), as for every BREP instance under S1′); the one-cut theorem of R1 (below); Lemma U4.6 in 𝔉 form with Lemma U4.3.

**1. Step 5 of §7.4 is a one-cut instance, for every m, n.** §7.7 tested R1's one-cut class on Dᵐ ⊗ Dⁿ with its 0-cells as objects, found it fails for m, n ≥ 2, and left those pairs to Conjecture U4.6-L. That was the wrong context. Step 5 compares two presentations of the same family of cells **in the one hom 𝒦(⊤, T)**, as review Addendum A.3 itself says: a (Dᵐ ⊗ Dⁿ)-diagram in T is a model of Δ_{Dᵐ⊗Dⁿ}, which places Dᵐ ⊗ Dⁿ in 𝒦(⊤, X) (spec ch. 7, ⟦Γ⟧ := μ(Δ_Γ)), and the family assembled from L_n's horn data consists of cells of 𝒦(⊤, T) whose boundaries carry identity whiskers 1_T, removed by unitors (interchange-free coherences of class (H1), no marks). Write the two contexts with a base variable o in place of ⊤ (substitute o := ⊤ at the end):
- Σ_o(Dᵐ ⊗ Dⁿ): o, X : ⋆ and the variables of T_m's Dᵐ ⊗ Dⁿ, each shifted up one dimension with 0-source o and 0-target X;
- Σ_o A_{m,n}: the same with the assembled context A_{m,n} (generators the pairs (a, b), boundaries from Tr_k(const; o) after unitor correction).

Both are **sink extensions** of the one-vertex graph B = {o} at X (R1 Part VII §1): every positive-dimensional variable has 0-source o and 0-target X, and B has no edges. In Theorem 6.6's terms, U = {o}, V = {X}. Their strict models are Σ(λDᵐ ⊗ λDⁿ) with the declared variables as basis, which is strong Steiner: tensors of strong Steiner complexes are strong Steiner (Steiner 2004; Ara–Maltsiniotis 1607.00668 App. A [recall]), and so is a suspension (a new source and sink at degree 0). So Theorem 6.6 gives **EL and FULL in every dimension** on both contexts, and its Lemma 2.1 gives 𝔉 = F there. The strict isomorphism θ : F(Σ_o A_{m,n}) ≅ F(Σ_o(Dᵐ ⊗ Dⁿ)) fixing o and X is the transposition of §7.4 step 5 (generators (a, b), entry index first, Lemma U4.5's orientation, passed at level 0 by the re-check). Lemma U4.6 with 𝔉 in place of F (its two inputs are exactly FULL and EL, `unified-engine.md` §5.3) then gives a context equivalence fixing o and X, and Lemma U4.3 transports INIT's universal property: μ(Δ_{A_{m,n}}) ≃ ⟦Dᵐ ⊗ Dⁿ⟧ at every level. Template agreement is not needed.
- *Check.* `tools/suspended_disk_tensor_one_cut.py` builds λDᵐ ⊗ λDⁿ and its suspension for m, n ≤ 5 (its default bound) and confirms d² = 0, unitality and strong loop-freeness of both, every positive-degree basis element of the suspension running from − to +, and, as a control, that the unsuspended complex is one-cut iff min(m, n) ≤ 1 (§7.7's computation). Mutation test: dropping the Koszul sign in the tensor differential makes it fail.
- *Second route.* R2 Part X (`conjectures/answered/gray-catt-relative-coherence-steiner-r2-2026-12-14.md` §3.7): for every finite suspended context, L's coherence is equivalent to plain CaTT's for the translated context, so plain CaTT's RC on strong Steiner contexts (spec §5.1) gives the same conclusion with the Part III unit criterion.
- *Same step in Prop. P (general shapes).* Prop. P step 4 compares Δ ⊗ Θ with the iterated family, again in 𝒦(⊤, T); for pasting Δ, Θ the suspended context is a strong Steiner sink extension, so the same argument applies wherever chapter 5 supplies the context Δ ⊗ Θ (and where it does not, Prop. P step 4 already needs nothing).

**2. Higher levels without a two-slot ε.** Review Addendum 2 found that Prop. P″ needed an invertible cell r(d) ≅ b of type B = (⟦Dᵐ⟧, ⟦Dⁿ⟧ ▸ T), a two-slot cell that nothing produced. Under (a′) every comparison is a cell between unary maps, because each goal family is moved by one evaluation row onto a unary hom-type:
- **Unary reading (Lemma C).** For every object A, every m and j: the lax j-cells between maps ⟦Dᵐ⟧ → A, at every level and relative to their boundary, are equivalent to (Dᵐ ⊗ Dʲ)-diagrams in 𝒦(⊤, A). Proof: INIT's higher clause makes them model morphisms of Δ_{Dᵐ} into A/⟦Dʲ⟧; (a′) and Lemma EP (§7.3 form) move these to models in L_j(A), at every level, since κ_j is an equivalence of objects and only unary maps and their cells are transported; the horn form reads the models' cells as Tr data in A (§7.4 step 4); step 1 above compares the assembled context with T_m's. This is §7.4 steps 2–5 with step 2 supplied by (a′), and it is where the alternation of Prop. P step 3 stops: the cells of A/⟦Dʲ⟧ are never read through chapter 8's rows.
- **Composition step (review Addendum 3, B.2).** Lemma C is compatible with composition and whiskering in 𝒦(⟦Dᵐ⟧, A) and natural in restriction along L-substitutions of the slot: every link is a hom-wise universal property (INIT's higher clause, κ_j with Lemma EP, the horn form, step 1's context equivalence), each natural in those restrictions. So a Θ-diagram in 𝒦(⟦Dᵐ⟧, A), for Θ any shape with a strong Steiner presentation (not only a pasting shape; Dⁿ ⊗ Dʲ is used below), read entry by entry by Lemma C, assembles into a (Dᵐ ⊗ Θ)-diagram in 𝒦(⊤, A) relative to its boundary, the entries' boundaries being composites. Together with 𝒦(⊤, A′\A) ≃ 𝒦(A′, A) as ω-categories (left and unit rows, their cuts at the slot after the apex), this is the "assembled" step used below.
- **Gap 2 (lax goals), and level 0.** Curry both data inputs away with the left row (list apices; the slot stays in the apex block): (⟦Dᵐ⟧, ⟦Dⁿ⟧, ⟦Dʲ⟧ ▸ T) ≃ (⟦Dʲ⟧ ▸ Z_B), Z_B := ⟦Dⁿ⟧\(⟦Dᵐ⟧\T), and (⟦Dᵐ⊗Dⁿ⟧, ⟦Dʲ⟧ ▸ T) ≃ (⟦Dʲ⟧ ▸ Z_H), Z_H := ⟦Dᵐ⊗Dⁿ⟧\T. So the probe row at gap 2, at every level, says that r_* : Z_H → Z_B induced by p is an equivalence on 𝒦(⊤, –), and an ε at level j is a (j+1)-cell of the same ω-category. Cells of 𝒦(⊤, Z_B): lax cells of maps ⟦Dⁿ⟧ → ⟦Dᵐ⟧\T; Lemma C at ⟦Dᵐ⟧\T and the composition step give (Dᵐ ⊗ (Dⁿ ⊗ Dʲ))-diagrams in 𝒦(⊤, T). Cells of 𝒦(⊤, Z_H): lax cells of maps ⟦Dᵐ⊗Dⁿ⟧ → T; Lemma C with Dᵐ ⊗ Dⁿ in place of Dᵐ gives ((Dᵐ ⊗ Dⁿ) ⊗ Dʲ)-diagrams. Both are suspended strong Steiner sink extensions with the same strict image (associativity of the strict Gray tensor), so step 1 compares them. Write E″ : Z_H → Z_B-cells for the composite of these readings and the comparison; L ∘ r ≅ E″ by three unary cells: the left row's naturality in the target ((C1)), its β, and INIT-J2's rec_{σ;x} ≅ rec_σ ; x through each link; here p := the uncurrying of E″(1) at T := ⟦Dᵐ⊗Dⁿ⟧. **Level 0** is j = 0 with the 1-cells of 𝒦(⊤, Z_B), which are gap-2 cells of B, so the n = 0 template's ε comes out at gap 2, as the template requires (spec §8.3; `Gray/Biclosed/Rows.agda`, `okT`/`egoal` at `rgap`).
- **Gap 0 (oplax goals).** Curry both data inputs away with the right row: (⟦Dʲ⟧, ⟦Dᵐ⟧, ⟦Dⁿ⟧ ▸ T) ≃ (⟦Dʲ⟧ ▸ Y_B), Y_B := (T/⟦Dⁿ⟧)/⟦Dᵐ⟧, and (⟦Dʲ⟧, ⟦Dᵐ⊗Dⁿ⟧ ▸ T) ≃ (⟦Dʲ⟧ ▸ Y_H), Y_H := T/⟦Dᵐ⊗Dⁿ⟧. The gap-0 goals say that r^* : Y_H → Y_B is an equivalence on 𝒦(⊤, –). Cells of 𝒦(⊤, Y_B), **through (a′) twice**: κ_m at T/⟦Dⁿ⟧ and L_m(κ_n) (a limit preserves equivalences) give Y_B ≃ L_m(L_n(T)), an equivalence of objects; the horn form twice reads its points' j-cells as ((Dʲ ⊗ Dᵐ) ⊗ Dⁿ)-diagrams in 𝒦(⊤, T). No oplax cell of a unary hom is ever read: B′'s oplax cells are the points of Y_B. Cells of 𝒦(⊤, Y_H), **through the left row**: a j-cell is (⟦Dʲ⟧, ⟦Dᵐ⊗Dⁿ⟧ ▸ T), i.e. a map ⟦Dᵐ⊗Dⁿ⟧ → ⟦Dʲ⟧\T, i.e. by INIT a (Dᵐ ⊗ Dⁿ)-model in ⟦Dʲ⟧\T, whose entries are cells of 𝒦(⊤, ⟦Dʲ⟧\T) ≃ 𝒦(⟦Dʲ⟧, T), lax, so Lemma C and the composition step give (Dʲ ⊗ (Dᵐ ⊗ Dⁿ))-diagrams; faces in j are restrictions along ⟦s⟧, ⟦t⟧ in the first factor. Step 1 compares the two, and r^* matches the composite by unary cells between maps Y_H → Y_B (the right row's (C1), its β, INIT-J2). The gap-0 goals, with comparisons at gap 0, are the lifts of this equivalence of ω-categories, carried to B by the right rows' cuts at gap 0, a gap they keep.
- **Gap 1 is never a goal** (a planar cut never puts the slot between the pair), and no cell at gap 1 of B is used. *Correction:* the first version of this section built the level-0 ε from R ∘ r ≅ E with B′ := (⟦Dᵐ⟧ ▸ T/⟦Dⁿ⟧); those cells land at gap 1 of B, not at the template's gap, and B′'s gap-0 cells are oplax cells, which none of E's links covers (review Addendum 3, B.3). The two bullets above replace it (Addendum 3, B.4).
- **No two-slot cell is constructed.** The only cells built in B are images, under the left or right rows' cuts at a gap they keep, of cells of 𝒦(⊤, Z_B) or 𝒦(⊤, Y_B), and the rows' cut goals supply those images (BREP terms under S1′). This answers Addendum 2's objection: Prop. P″ needed the level-0 ε as a cell of B at the goal's own gap with no row to produce it; here each gap is reached by the row that keeps it.

**3. What this changes.**
- The decision of §7.8 ("keep GB-probe until the m, n ≥ 2 comparison is settled") is met: (a′) derives every probe and the probe-pair row, unconditionally in m, n, relative to the items listed under **Result**. Since GB-probe also gives (a′) (spec §8.3, (lhom)), the two are equivalent, and the replacement loses no generality (standard 4).
- **Kernel change (made 2026-12-16, after the check):** replace GB-probe and the probe-pair row by (a′), an `inv` clause of chapter 3's mark judgment on the canonical comparison κ_n, listed with A1 and C1′. Chapter 8 then contributes **no heads** to spec §1.6 and kernel-summary §5. What chapter 8 adds beyond BREP becomes: the multimap judgment, three `inv` clauses (A1, C1′, (a′)), and the gap marks. (MIX-intro)'s sq(t; a, b) reads the derived probe-pair row at D¹ ⊗ D¹.
- §4.3's Prop. P is kept as the reduction from general shapes to disk pairs (passed); its step 3 is replaced by §7.4 with (a′) and step 1 above.
- Independent check: **passed with the repair above** (`archive/reviews/chapter8-brep-2026-12-16.md` Addendum 3, PR 1017); the replacement is made in the spec. **Agda:** (a′) as a mark clause and the probe row's removal from the corolla list belong to the S40(e) translation (owner: thread "Encode BREP at general diagrams and its inverse laws"); `Gray/Biclosed` keeps p as a primitive corolla until then, equivalent by this section.

**4. Third route for step 1: Theorem HSS (2026-12-22, thread "Settle chapter 8's multimap judgment", on the S37 handover).** The S37 thread handed over "ELid/FULL on Dᵐ ⊗ Dⁿ for m, n ≥ 2" as the step that would let (a′) replace GB-probe. That step was already met by step 1 above, and the replacement is in the spec (spec/08 §8.0 item 3, (GB-probe) marked derived). Step 1 used R1's one-cut Theorem 6.6, and R2 Part X as a second route. Theorem HSS (`unified-engine.md` §5.3, independently checked 2026-12-22) gives a third route that uses neither:
- Σ_o(Dᵐ ⊗ Dⁿ) and Σ_o A_{m,n} have endpoint graph o → X, which is acyclic.
- Their only hom with positive-dimensional generators is 𝔉(o, X). Its word basis is λDᵐ ⊗ λDⁿ shifted up one degree. That basis is finite strong Steiner, because disks are strong Steiner and ⊗ preserves strong Steiner (AM 1607.00668 Prop. A.3). The homs 𝔉(o, o) and 𝔉(X, X) are trivial.
- Each declared generator's face table is its Steiner atom table ⟨a⟩ ⊗ ⟨b⟩. For Σ_o(Dᵐ ⊗ Dⁿ), this holds because the variables are chapter 5's tensor templates, read in 𝔉. For Σ_o A_{m,n}, it holds after the unitor correction of step 1. This is the same proviso step 1 already carries (the template boundaries evaluate to the atom faces).
- So both contexts pass r2 Part V's homwise strong Steiner test, and Theorem HSS gives **ELid and FULL in every dimension**, for every m and n.

The unsuspended context, with Dᵐ ⊗ Dⁿ's 0-cells as objects (§7.7), is not used by any step of §7.4–7.9. Its coherence is therefore not an open item for chapter 8. This closes the S37 handover item, with nothing left over.
