# Chapter 8 as BREP over the multimap judgment (ledger S40(d), S49(f))

*Thread "Settle chapter 8's multimap judgment", 2026-12-16. Source of the question: an external review (Anthony, 2026-12-16), recommendation 2: chapter 8 is the last structural outlier beside `coh`, BREP, DESC and the mark schemes, with a second judgment form, planar substitution, corollas, rows, (GB-cut), (GB-dcut) and the one-sort leftovers GB-pt, the duplicate unit row and GB-probe (S49(f)). Either internalize the biclosed structure into BREP, or show the multimap judgment is needed and state it as a first-class principle. Inputs: spec ch. 8, §9.3, `one-sort-closed-structure.md` (S1, S2), `vestigial-review.md` §4.2, §10, `binder-representability.md`, `unified-engine.md` Lemma U4.5.*

*Markers: **[proved here]** a proof written out here; **[argument level]** the steps are given and each is a standard fact or cited, not all details written; **[agda]** machine-checked in `src/`; **[recall]** background, not re-checked.*

---

## 0. Answer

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

**Theorem N [proved here].** Let F be an object term of 𝒰 in context (A : ⋆, C : ⋆), or an object of 𝒰 defined by a representability statement in 𝒰's unary judgment (a BREP instance, possibly with bound part, whose cone target is a finite context over A and C). Then F is not equivalent to A\C, to C/A or to A\ᵐC in some model of the kernel (the Set model, at A = ℕ, C = Bool). In particular there is no derivation in the kernel of an equivalence F ≃ A\C for such F.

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

---

## 4. S49(f): the one-sort leftovers

These hold under S1 (current) and under S1′.

### 4.1 Lemma EP: transporting a row along an equivalence

**Lemma EP [argument level].** Let ρ be a row with H = (L, X, R ▸ Z), vertex v : (Φ_v ▸ X) at slot i, so r(x) = x ∘ᵢ v and B = (L, Φ_v, R ▸ Z), with all its (GB-cut) and (GB-dcut) instances. Let e : (Y ▸ X) and e′ : (X ▸ Y) be mutually inverse up to invertible cells θ : e′ ∘ e ≅ 1_Y and θ′ : e ∘ e′ ≅ 1_X. Put v′ := e′ ∘ v : (Φ_v ▸ Y) and let ρ′ be the row H′ = (L, Y, R ▸ Z) → B, r′(x′) = x′ ∘ᵢ v′. Then every (GB-cut_{ρ′,n}) and (GB-dcut_{ρ′,k}) goal is a derived term.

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

**Proposition P [argument level].** The corolla p_{Δ,Θ} : (⟦Δ⟧, ⟦Θ⟧ ▸ ⟦Δ ⊗ Θ⟧) and the probe-pair row, with all cut instances, are derivable from: the pair, unit, left and right evaluation rows (with their cuts); INIT at level 0 for ⟦Δ⟧ = μ(Δ_Δ), ⟦Θ⟧ and ⟦Δ ⊗ Θ⟧; INIT's derived higher clause (spec §9.3) read through Lemma U4.5 of `unified-engine.md`; and boundary correction by (DES).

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
| Possible | yes | yes (§3, argument level) | **no** (Thm N) | open (S43(b)) |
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
- **S2′** a unary evaluation-tower presentation of the residuals: depends on ledger S43(b) (owner UFREE). Not needed by S1′.
- Prop. P step 4: check that T_n's boundary templates agree with the iterated cylinders' (otherwise it rests on Conjecture U4.6-L at Δ ⊗ Θ, already in the outbox under S37(e′)).
