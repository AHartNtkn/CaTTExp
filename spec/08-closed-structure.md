# Chapter 8. Closed structure: the Gray biclosed rules

The ambient's Gray tensor and its two internal homs become object formers: A ⊗ B, A\C = Hom_lax(A, C) and C/A = Hom_oplax(A, C), for arbitrary objects. They are instances of BREP (chapter 9, §9.3) read in the **multimap** judgment, the kernel's judgment of maps out of a list of objects, of which unary maps are the arity-1 case (§8.0). Nothing here adds a definitional equation or a universe, and the rules never change L's coherences (§8.6).

Names follow `notes/conventions.md` §3.2: A\C has evaluation (A, A\C ▸ C), taking the argument first; the "lax hom" [Θ, C] of earlier notes is C/⟦Θ⟧.

## 8.0 What this chapter adds to BREP

**Statement (ledger S40; `notes/chapter8-brep.md` §3, §7).** With BREP read in the multimap judgment ((E1) list apices, (E2) multimap entries, chapter 9 §9.3):
- ⊗ and the unit I are initial models, U ⊗ V := μ(X, m : (U, V ▸ X)) and I := μ(X, x : ( ▸ X)); \, / and \ᵐ are BREP instances with empty bound part and a list apex (they represent multimaps with one fixed input; they are not limits, and their content is Gray closedness), A\C := ∀().(e : (A, Φ ▸ C)), C/A := ∀().(e : (Φ, A ▸ C)), A\ᵐC := ∀().(e : (A, Φ ▸ C) mix(A|Φ));
- the universal multimaps m, tt, e^ℓ, e^r, e^m (§8.2) are their generic models and legs;
- every row of §8.3 at every slot except the shape-pair row, with its (GB-cut) and (GB-dcut) goals, is derived from BREP's universal property at empty L and R, curried through \ and / (Lemma R of the note, argument level); the unit row at ⊤ uses A1 and (×-out) uses C1′. A shape input to the left of the row's input is curried into the target, and its directed goal is a factorization with prescribed faces, corrected by the boundary comparisons of §8.3.

What the chapter adds beyond BREP:
1. the multimap judgment with planar substitution (a term former whose laws are cells, §8.1) and shape inputs (§8.1). Some primitive with a two-argument universal property is necessary: no object built without chapter 8 can be A\C, and no unary cone-shaped representability statement can define it (Theorem N of the note, argument level, relative to weak soundness of L; an (exp)-style unary rule for A\ᵐC is not excluded);
2. two canonical comparisons that are invertible, with the witness `const` of chapter 3, §3.2: **A1**, the map I → lim_ε = ⊤ is `inv` (the unit is terminal), and **C1′**, the map μ(X, m : (A, W ▸ X) mix(A|W)) → A × W is `inv` (the product row (×-out));
3. **(CEN), invertible time slots are central** (adopted 2026-12-23 in place of the former mark clause (a′); `notes/residual-beta-gap.md` §§3.2–3.4; independently checked, `notes/reviews/cen-check-2026-12-22.md` §2 and `notes/reviews/cen-and-a-prime-independent-check-2026-12-23.md`). It is not a new former. It is a reading of (SLOT-coh)'s `inv` form, under which the gap of an `inv` cell between multimaps is forgotten.
   - A k-cell θ at gap g of a multimap type (L ▸ Z) is a multimap (L₁, ⟦Dᵏ⟧, L₂ ▸ Z) with |L₁| = g. If θ is fully invertible, that is, elements of Inv are given for it and for every cell of its boundary, it counts as a cell entry ∂₀θ ≅ ∂₁θ of the `inv` form, at any gap.
   - A head of the `inv` form may be placed at any gap g′. Its faces are checked as usual.
   - The pasting test runs on the nodes together with these entries. So a loop θ : m ≅ m, or two parallel entries, are refused.
   - Directed cells, and cells with a directed boundary, are refused: moving them would move a directed boundary (§8.3, B = C = D¹).
   - *Soundness:* for an ∞-groupoid K, X ⊗ K ≃ X × K ≃ K ⊗ X naturally and relative to sub-spaces ((Q), note §3.1). So a fully invertible cell at any gap is the same path in the core of the multimap object, and the `inv` form's soundness applies.

   *What it derives, in this order:*
   - (i) β at gap 2 as gt(β₁), so the right residual has one native β;
   - (ii) the transport (GT) at every A;
   - (iii) the inverse λ_n of κ_n : C/⟦Dⁿ⟧ → lim_{(Dⁿ)°}(const C), with cancellations l, r of type ≡, and hence an element of Inv(κ_n), by **path(κ_n; data(λ_n, λ_n; l, r))** (chapter 3, §3.2). κ_n is the level-0 shape-input reading of e^r : (C/⟦Dⁿ⟧, ⟦Dⁿ⟧ ▸ C), followed by lim's Λ. The right residual by a disk is chapter 6's lax cotensor;
   - (iv) the mixed cells where two shape inputs meet: the multimap p_{Δ,Θ} : (⟦Δ⟧, ⟦Θ⟧ ▸ ⟦Δ ⊗ Θ⟧) with the shape-pair row (GB-probe). These are derived at disk pairs (Dᵐ, Dⁿ), every m and n, by `notes/chapter8-brep.md` §7.9, and at general pasting shapes by Prop. P's reduction.
     - §7.9 uses κ_j only through its inverse data (Lemma EP), which (iii) supplies (and not through the element of Inv) (`notes/residual-beta-gap.md` §3.3).
     - In §7.9 the context comparison sits in the one hom 𝒦(⊤, C), where both contexts are strong Steiner one-cut extensions (R1 Thm 6.6). Each goal gap is reached by currying both data inputs away with the row that keeps it. (iv) and (lhom) are equivalent (§8.3).
     - Argument level, independently checked (`notes/archive/reviews/chapter8-brep-2026-12-16.md` Addendum 3), relative to chapter 6's horn form at every level (S77(e)), INIT's and the rows' higher clauses (S52(b)) and R1 Part VII.

   **No circularity.** The proof of (iii) uses only the item-1 rows: the right row's β₁, the left row, the right row's cut (GB-cut_{r,1}), INIT's higher clause, lim's β and L's `uni`, together with (CEN). It never uses (iv). The order is: BREP rows, then (CEN), then κ_n's inverse data, then the shape-pair row and (GB-probe). **The derivation of κ_n's inverse must never depend on the shape-pair row or on (GB-probe).** If a row used by (iii) is ever re-derived through them, that derivation becomes circular.

   **Why this is a gain, although one rule comes in as one goes out.**
   - (a′) was an axiom about one family of canonical maps. It asserted an invertibility that nothing else in the kernel explains.
   - (CEN) is not a new former and asserts no invertibility. It is a uniform reading of the `inv` form's existing side condition, sound for one semantic reason, (Q), that holds for every object crossed.
   - From it, κ_n's inverse, the second gap's β (formerly a separate chosen cell, Agda's `betaTy`, with a tie law), the transport (GT) at every A, and the shape-pair row are all *derived*.
   - So the kernel loses an axiom and a chosen cell. It gains one clause in a test it already has. Every use of κ_n's invertibility (§8.3's (lhom), (OP-inv), (INV-fac), FULL) takes the derived element of Inv(κ_n), so nothing that held before is lost (`notes/kernel-shortcuts.md` row 6).
4. pseudo gaps, `mix`, which are a definition (§8.1), with one primitive input, the two connections (CONN).

§8.2–8.3 state the universal multimaps, rows and templates in the form a checker uses, as chapter 6 does for limits.

**Status.** Argument level. The statement above and Lemma R: independently checked, amendments (M1)–(M4) applied (`notes/archive/reviews/chapter8-brep-2026-12-16.md` §2). Theorem N: re-checked at argument level in the model of ∞-groupoids (review, Addendum A.1). The derivation of p and the shape-pair row (item 3 (iv), note §7.9): independently checked; since 2026-12-23 it takes κ_j's inverse from (CEN) instead of the former clause (a′). Derivability of the cut goals at levels ≥ 1 rests on BREP's higher clauses (ledger S52(b)); their soundness does not (§8.3). Agda: the templates of §8.3 (`Gray/Biclosed`); the translation of the universal multimaps and goals into `Binder/Brep` terms is open (ledger S40(e)).

## 8.1 Judgments

**Rule.**
```
(GB-form)   Γ ⊢ A : ⋆    Γ ⊢ B : ⋆   ⟹   Γ ⊢ A ⊗ B : ⋆,   Γ ⊢ A\B : ⋆,   Γ ⊢ B/A : ⋆,   Γ ⊢ A\ᵐB : ⋆
Γ ⊢ t : (X₁, …, Xₙ ▸ Z)        n ≥ 0; a map X₁ ⊗ … ⊗ Xₙ → Z, the list never bracketed
```
- With n = 1 a multimap is an ambient 1-cell. With one shape input it is a **shape diagram**: (⟦Δ⟧ ▸ C) is a map out of chapter 7's free object ⟦Δ⟧ = μ(Δ_Δ), i.e. a Δ-shaped diagram in C. A point ( ▸ C) is a map out of the unit, which is ⊤ = lim_ε, i.e. an element ⊤ → C of chapter 6.
- A **shape input** is an input position holding a representable ⟦Θ⟧, i.e. the free object on a pasting context Θ (chapter 7). The notes and rule labels also call it a time slot or a probe. (B, ⟦Dᵏ⟧ ▸ C) is a lax k-cell between maps B → C; (⟦Dᵏ⟧, B ▸ C) is an oplax one; a slot between two data inputs gives mixed cells. Faces are restrictions along ⟦s⟧, ⟦t⟧ : ⟦Dᵏ⁻¹⟧ → ⟦Dᵏ⟧.
- **Invertible cells.** The type t ≡ u of chapter 3 is formed at parallel multimaps too, and at cells of multimaps with a shape input in any gap. A cell (Z, ⟦Dᵐ⟧, Z′ ▸ C) is `inv` iff its full currying, the m-cell (⟦Dᵐ⟧ ▸ Z\(C/Z′)) given by the left and right rows, is `inv` in the sense of chapter 3. This is a definition, not a second mechanism, and it does not depend on the gap or on the order of currying. In the rightmost gap it is the same as an extra slot all of whose cells are invertible. use_k, (T-fill) and the core's (CORE-tail) (chapter 6, §6.9) read the slot in any gap: a cell at a shape input whose output is C, with C's `grpd_k` datum (resp. its `trunc n` telescope) and hom-dimension ≥ k (resp. level ≥ n + 1), is `inv` (resp. has fillers). The reading is admissible from the `grpd_k` cotensor datum at the last gap, for inputs on the left of the slot, for free shapes on its right, and at k ≤ 2; with a general object on the right it is derived through GT′ (chapter 3, §3.3), and it is sound because Cat_{k−1} is an exponential ideal for both Gray homs (`notes/grpd-k-cotensor.md` §4; `notes/collage-rule.md` §8.3 for the core). Ledger S49(f), S51(b)(2); `notes/vestigial-review.md` §10.
- **Pseudo gaps, `mix`** (ledger S53; `notes/no-go-reexamined.md` §1). Let t : (L, P, Q, R ▸ Z), where P and Q are consecutive nonempty **blocks** of inputs. Curry L and R into Z and merge the blocks by the pair row, so that t : (A, W ▸ Z). With the evaluations ev_A : (A/⟦D¹⟧, ⟦D¹⟧ ▸ A) and ev_W : (⟦D¹⟧, ⟦D¹⟧\W ▸ W), put

      □_t := sq(t; ev_A, ev_W) : (A/⟦D¹⟧, ⟦D²⟧, ⟦D¹⟧\W ▸ Z),

  where sq(t; a, b) is t ∘ (a, b), read through the shape-pair row at ⟦D¹ ⊗ D¹⟧ and restricted along the L substitution σ_□ : D² → D¹ ⊗ D¹ that picks the generating square. **t mix(P|Q)** means that an element of Inv(□_t) is given. It is a definition, not a judgment. It says that t inverts every mixed cell: the image of u_p ⊗ u_q along every pair of maps Dᵖ → ⊗P, D^q → ⊗Q with p, q ≥ 1. At a gap where the later block is a shape, it is `ps` of chapter 3, §3.4. A gap entry of a context stands for t and the two entries of Inv(□_t).

  *Lemma M* (`notes/object-mark-certificates.md` §5, checked). An element of Inv(□_t) gives one of Inv(sq(t; a, b)) for every a : (X, ⟦D¹⟧ ▸ A) and b : (⟦D¹⟧, Y ▸ W), because a and b are the evaluations cut along maps X → A/⟦D¹⟧ and Y → ⟦D¹⟧\W. So the rules for gaps are lemmas:
  - *(MIX-intro):* if sq(t; a, b) is `inv` for generic X, Y, a, b that t, A, W and Z do not mention, then t mix(A|W). It is the substitution of the evaluations for a and b. By the lemma on families tested at points and arrows (chapter 3, §3.9), the premise at X may be replaced by the two premises X := ⊤ and X := ΣA′, A′ generic;
  - *closure:* `mix` survives every cut into L, R, P or Q (a multi-input cut into a slot of P enlarges the block P; a nullary cut that would empty a block concludes nothing), and every cut along κ (below) has it;
  - *conj:* t mix(P|Q) and t ≡ t′ give t′ mix(P|Q), by (ind). The cell t ≡ t′ may sit at a shape input in any gap;
  - *cells:* for a k-cell α at a shape input, `mix` is Inv(□_α), read on the cell itself, with its slot inside the curried target, never on its endpoints alone. Pseudo endpoints do not give a pseudo cell: the hom is not locally full (C1″, `notes/conjectures/gray-vs-cartesian.md` researcher §7);
  - *source:* if every input of P, or every input of Q, has a `grpd_1` datum, then t mix(P|Q). Every factor of □_t along that block is `inv` (use_1 on each input), so □_t is `inv` by (INV-fac). One `grpd_1` input in a longer block is not enough: with ⊤ in the block (⊤, A), closure at the point of ⊤ would make the universal (A, W ▸ A ⊗ W) pseudo, and every interchanger would be `inv` (`notes/reviews/proof-versus-spec-conditions-2026-12-23.md` §2, F1);
  - *target (graded)* (ledger S90(o); `notes/components-test.md` Theorem C, checked with its mirror C° in `notes/reviews/components-test-check-2026-12-23.md` §§2–4, second reading `notes/reviews/inner-gap-and-cart-check-2026-12-23.md` §6): if every input of P has a `linv_p` datum, every input of Q a `linv_q` datum, and Z a `grpd_{p+q}` datum (p, q numerals ≥ 1), then t mix(P|Q). The components of □_t at globes are mixed cells of t, which are `inv` by P's data, by Q's, or by use_{p+q} on Z, and Theorem C (or C°) makes □_t `inv`. Theorem C uses (OBJ-gap) for `grpd_{p+q}`, which is derived through the homs of Z (`notes/inner-gap-without-globes.md`, base case Lemma A1), and (EQ-pt). The case p = ∞ or q = ∞ is the source clause. The target is absolute. A relative target π : Z → B gets the clause only when Z is `grpd_N` for some numeral N (components-test check §5).

  **(CONN), the connections, primitive.** Let min, max : (⟦D¹⟧, ⟦D¹⟧ ▸ ⟦D¹⟧) be the two connection multimaps: the maps D¹ ⊗ D¹ → D¹ of free objects that send the generating square to the identity on the arrow, with (0, –), (–, 0) at 0 and (1, –), (–, 1) the identity for min, dually for max. The witness `const` of chapter 3, §3.2, applies to □_min and □_max. These are two closed cells of type ≡, with no parameter. (EQ-pt) needs them, to read min and max as maps I × I → I by (×-out). They cannot come from the target clause, because its derivation uses (EQ-pt) (components-test check §4, line 3). The derivation of the lemma on families tested at points and arrows uses them too, so that lemma does not give them (`notes/connection-marks.md`). Sound: the mixed cell of either map is an identity 2-cell of D¹.

  *Soundness.* Inv(□_t) is read as chapter 3 reads Inv. That it says "t inverts every mixed cell" is the two-sided Lemma L with the collapses q_{k,1}, q_{1,k} and C1′. Completeness of the two Campion models (invertible iff the cell factors through σ_k), shared with (GRPD-intro), is cited: ORW arXiv:2603.11005 Lemma 5.23 for the coinductive one, and Remark 2.19 there with Gepner–Haugseng arXiv:1312.3178 Cor. 5.2.10 for the inductive one (`notes/marks-soundness.md` §2, F1 and F1⁻). The target clause is also sound directly, by Theorem 1.3 of `notes/conjectures/answered/gray-cartesian-locality-classes-2026-12-15.md`. `notes/no-go-reexamined.md` §1.6, independent check §4.5; `notes/reviews/mix-evidence-2026-12-22.md` for `conj` and *cells*. Agda: `Gray/Biclosed/MixIntro.agda` (the former rule with generic a, b, over an abstract interface, independently reviewed) and `Binder/GapMark` (the former gap mark).
- **Substitution** is planar, as in a planar multicategory. **Planar substitution is a term former, not a meta-operation:** a composite f ∘ (1_L, g, 1_R) is a term node (the slot action ⟪L, g, R⟫ followed by f), and its laws (associativity, units, interchange of disjoint slots, the action on cells) are cells, as CaTT's composites are coherences rather than equations (standard 5). They are the instances of one former, **(SLOT-coh)**: `coh` over a planar pasting context, always at a cell type s ⇒ t of dimension ≥ 2 (s, t parallel multimaps or cells), whose side condition is chapter 2's, decided in the free planar multicategory on the context instead of 𝔉(Γ). The terms of the type are built only from the context's variables, list objects, slot actions, `coh` and (SLOT-coh) itself. The device interprets no other head, so any other head is refused, refl, ind and path included (`notes/slot-coherence.md` §2.2; `notes/kernel-without-marks-rules.md` §4 for a wider reading that is sound and is not adopted). A planar pasting context has object entries, single-output multimap entries (nodes), and cell entries of two kinds. **The label `inv` on a cell entry is the one label that a side condition reads** (chapter 3, §3.2). A substitution gives an element of Inv(x[σ]) for each labelled x:
  - **`inv` cells, in any slot.** The cells over the nodes of one hom form a pasting context there, and each such context is collapsed to one node. The condition then asks for equal forests after collapsing, with every class and every object occurring on both sides. The pasting condition is needed: two parallel `inv` cells would be a loop once inverted, and the rule would identify them.
  - **Directed cells,** only on nodes of the last tree of the forest whose path to its root runs through last slots, with the context linear.
  - **Optional extension, not in the kernel: `inv` 2-cells between composites (the rewriting form).** Its soundness rests on Claim D, a homotopical Squier theorem for planar operads. Claim D is proved at argument level by the researchers' answer (`notes/conjectures/answered/planar-operad-squier-{comparison,branchings}-2026-12-22.md`), checked with no gap (`notes/reviews/planar-operad-squier-{comparison,branchings}-check-2026-12-22.md`). So the extension is sound unconditionally at argument level. It was moved out on 2026-12-22, because its uses, the cylinder and (HR), are covered otherwise: first by the tensored form, and since 2026-12-23 by the translation's own construction from the kernel forms (S96). It adds only coherence for user-chosen `inv` cells between composites of non-cylinder shape (`notes/slot-coherence.md` §2.8, with a worked example). Each cell is read as a rule between planar trees. The rules must be oriented by the lexicographic path order and have no critical pairs. The condition asks for equal normal forms, with every object and class occurring in the type. The cylinder of a bare context is an instance: two copies, arbitrary maps e_x : x₀ → x₁, and `inv` squares f₁ ∘ ⟪e⟫ ⇒ e ∘ f₀. So the squares of maps are instances, and so is the comparison of a single coherence across a transition cylinder, a cell one dimension up, which is what the span translation's (HR) uses. That holds for every coherence by `notes/slot-coherence.md` §2.5's argument, and Agda checks it at one coherence. Over a context with inv cells between nodes, those cells are collapsed first. The squares with one rule, together with their 3-cell fillers (the cylinder's components σ_α), must then form a tree, which is collapsed to one rule. That gives (HR) for coherences over such contexts too, by the sketch in `notes/slot-coherence.md` §2.5. The compatibility of the group collapse with the node collapse is proved (`notes/slot-coherence.md` §2.6, T1), and Agda checks the instance at one coherence.

`nest`, `unit`, `swap`, their reverses, their inverse laws and every higher coherence between them are instances. So is ⟪L, α, R⟫ for an `inv` α and any L, R, with its functoriality and the naturality of the laws in α. ⟪L, α, []⟫ for a lax α is an instance of the directed form. Every coherence of the `inv` form, and every one in the coherence case, is `inv`, with the witness `coh`.

**What is derivable.** The coherences over contexts with `inv` cells follow from those over contexts without them, by (ind), whenever every head of the `inv` form in the type sits at cell variables, at any depth of nesting. They are not derived at a type where such a head sits at a coherence, such as the pentagon at an `inv` associator (`notes/hr-without-a-rule.md` §§2.4, 2.8). So the label stays in the rule.

The two `inv` forms of the kernel, and the extension's rewriting form, are decidable tests for one condition: the operad presented by the context, with its cells inverted, has discrete operation spaces, and the lowest maps lie in one component. Soundness is shown once for that condition, and the bare and node-cell tests are shown to imply it, all at argument level, independently checked. The extension's rewriting test implies it by Claim D, a homotopical Squier theorem for planar operads, proved at argument level (`notes/slot-coherence.md` §2.6; `notes/conjectures/answered/planar-operad-squier-prompt-2026-12-22.md`). **Cylinders and spans are not a rule.** *(Removed 2026-12-23, ledger S96.)* The tensored form (SLOT-coh⊗) over Π ⊗ J, formerly here, was used only by the canonicity proof, for the comparison cells (HR) of the span translation. Every such cell, at every shape the translation uses, is built by the translation itself. It uses only (SLOT-coh)'s bare and combined forms, (CYL-ind) with comp, and `coh`, by a sweep over the nodes. The argument is checked independently (`notes/hr-without-a-rule.md` §§2–2.7; `notes/reviews/hr-without-a-rule-check-2026-12-23.md`). The class 𝒮 of shapes and the closed formula P ⊗ J ≃ P × |J|^⊔ stay as facts about the proof (`notes/slot-coherence.md` §2.7, `notes/kernel-soundness.md` §41.3). Source: `notes/slot-coherence.md`. Soundness: argument level, L's argument with the free planar multicategory as the device, checked in `notes/archive/reviews/slot-coherence-check-2026-12-22.md` and `slot-coherence-cells-check-2026-12-22.md`. Agda: the bare form and the `inv`-cell form, with `nest`, `unit`, `swap` and `sc` (R nonempty) checked as instances (`Binder/SlotCohSide`, `Binder/BrepMMSlotCohExamples`), and the former in `CaTTExp.Kernel`. The rewriting form is in Agda too, with the cylinder checked in the binder and in the kernel (`BrepMMSlotCohExamples` §6, `KernelSlotCohExamples.cyl-kernel`). The directed form, and cylinders of contexts with cells (which need 3-cell fillers of critical pairs), are not (ledger S40(e1)). Both checkers already work this way (`Gray/Biclosed`'s `comp`, `Binder/BrepMMSlot`). A judgmental planar substitution would force a strictly associative model of the Gray multicategory (`notes/reviews/multimap-interpretation-2026-12-22.md` §1) and is not used. An L substitution σ : Θ′ → Θ restricts a shape input along ⟦σ⟧, so composition inside a one-hole hom is L's coherence with its side condition (computed in 𝔉, chapter 2, §2.2).
- **One sort of objects (`notes/design-decisions.md` §10; ledger S40).** The shapes ⟦Θ⟧ in multimap types are chapter 7's free objects, not a separate shape sort. Any object, a free object included, may stand in any input or output position, and context entries are unrestricted. The unit of the tensor is ⊤ = lim_ε, which is terminal (A1, §8.0: the comparison I → ⊤ from the BREP unit I = μ(X, x : ( ▸ X)) is `inv`, so every multimap space into the unit is contractible because ⊤ has `uni`), and ⟦D⁰⟧ ≃ ⊤ by Yoneda. No bridge rule between shapes and objects is needed (§8.8).

**Status.** **Agda-checked** (`src/CaTTExp/Gray/Biclosed/Syntax`, `Typing`: formulas, multimap types, cell types with a gap and a mode, a checker; the boundary-comparison term `glue` has a stated typing rule standing for an L composite not derived in Agda; its boundary comparisons must sit at the gap of the level they are glued to; Theorem S holds in Agda with inv read as strictly invertible, `Gray/Biclosed/Inv/Soundness`). One sort in Agda: `Gray/Biclosed/OneSort` (kernel instances with no sort condition, closed under substitutions whose object part is shp-free; the step-4′ instance accepted; A1's carrier fact in the poset model: the unit is the one-point poset), and the here-node check of the operation symbols mm and mmc does not ask for data-sortedness (`Binder/Multimap`); shapes in their types are Agda-checked on instances (ledger S26m (3); that every admitted ⟦Θ⟧ is typed ⋆, and the presupposition law of that signature, are open: S26m (3b), S77), for the shapes generated from the disks by Θ ⊠ D⁰, D⁰ ⊠ Θ, Θ ⊠ D¹ and D¹ ⊠ Θ (iterated) whenever the Gray cylinder construction returns a context: in `Binder/OneSignature` the type of mmc may mention such a ⟦Θ⟧, read as INIT's free object μ(Δ_⟨Θ⟩) on the shape's pure context (`Binder/MultimapCells`' `CellsConstruction` is parametric in which shapes are admitted and their objects); the data of ⟦D⁰⟧ ≃ ⊤ is checked there (both maps and both 2-cells well typed: e ; ! ⇒ id by `uni`, id ⇒ ! ; e by INIT's uni_0; that the 2-cells are invertible is not checked); a tensor Θ ⊠ Θ′ in which neither factor is D⁰ or D¹ (e.g. D² ⊠ D²) waits on a pure context for it (ledger D3). `SortDisc` and `ShapeRow` encode a two-sort variant and are not used by the kernel. **Source:** `notes/closed-structure.md` F.7.4 §1.

## 8.2 The universal multimaps

These are the multimaps through which the objects of this chapter have their universal properties: the pairing into ⊗, the evaluations out of the residuals, and the point of the unit.

**Rule.**
```
(GB-pair)   (U V : ⋆)  ⊢  m_{U,V} : (U, V ▸ U ⊗ V)
(GB-evℓ)    (A C : ⋆)  ⊢  e^ℓ_{A,C} : (A, A\C ▸ C)
(GB-evr)    (A C : ⋆)  ⊢  e^r_{A,C} : (C/A, A ▸ C)
(GB-probe)  ⊢  p_{Δ,Θ} : (⟦Δ⟧, ⟦Θ⟧ ▸ ⟦Δ ⊗ Θ⟧)      for pasting shapes Δ, Θ   [derived from (CEN) via κ_n's inverse, §8.0 item 3 (iv)]
(GB-unit)   ⊢  tt : ( ▸ ⊤)       (the image of I's generic point under I → ⊤, `inv` by A1)
(GB-evm)    (A C : ⋆)  ⊢  e^m_{A,C} : (A, A\ᵐC ▸ C),   an element of Inv(□_{e^m})
```
A\ᵐC is the **marked residual**, the left residual restricted to the multimaps with a pseudo gap. Its BREP cone target is Φ with the *label* `mix` at the gap: the context of cones is computed to contain the entries of Inv(□_e). The label is on the diagram, and is read by no rule about a term (chapter 3, §3.2). In Cat_ω it is the cartesian Fun(A, C), a sub-object of A\C that is not locally full (C1″).
Δ ⊗ Θ in (GB-probe) is the Gray tensor of contexts (chapter 5, §5.3), and p is its pair of inclusions. p and the shape-pair row are not primitive: they are derived from (CEN), through κ_n's inverse (§8.0 item 3 (iv); `notes/chapter8-brep.md` §7.9). The derivation of κ_n's inverse never uses them. They are listed here because the other rows and (MIX-intro) use them.
tt is the unit's point: ⊤ is the unit (§8.1), and a row removes an input by precomposing with a nullary multimap, so some nullary multimap into the unit is needed. The point of ⟦D⁰⟧ is derived as pt := η_x ∘ tt : ( ▸ ⟦D⁰⟧), and the unit row at ⟦D⁰⟧ is derived from the unit row at ⊤ by transport along ⟦D⁰⟧ ≃ ⊤ (`notes/chapter8-brep.md` Prop. U, Lemma EP with §7.3; independently checked, ledger S49(f)). The Agda `Gray/Biclosed` encodes the unit's multimap as pt at ⟦D⁰⟧, equivalent by that derivation.

## 8.3 Rows, cuts and directed cuts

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

**Status.**
- Soundness and exactness: **proved** (verified researcher answer, `notes/conjectures/answered/gray-biclosed-coherence-r3-2026-11-20.md`, Response 2). Lemma GB-ext (element generators, shapes as bound arguments, the L shape base through its interpretation): **proved** at argument level and independently checked (D7c, closed). Soundness of the combination depends on L's soundness in Cat_ω (E11).
- Lemma GB-dec, the templates, `admit?` sound and complete, `no-reverse` and `dir-needs-dir` for the template relation: **Agda-checked** (`Gray/Biclosed/Templates`). Every row, gap, mode and n gives well-formed contexts and goals: **Agda-checked** (`TemplatesTyped`, D7f). Closure under substitution: **Agda-checked** (`Subst`, `Instances`, D7e; for one-sort kernel instances under shp-free substitution `OneSort.oinst-subst`; a two-sort variant in `SortDisc`). Soundness in every model of the abstract interface, with a nontrivial poset model: **Agda-checked** (`Soundness`, `PosetModel`). No reverse cell for the generic directed contexts: **Agda-checked** (`D7g`).
- Not pursued: no reverse cell for directed **instances** in Agda beyond the generic `d7g` (D7g, D7g-link, C5b′; nothing uses it); the ∞-categorical initiality stays on paper. The main checker (`checker/`) implements a slice of the multimap judgment: types, universal multimaps, planar substitution, and the n = 0 goals of the left, right, pair and unit rows (`notes/kernel-checker.md` K14). The rest of the judgment is ledger S73(c).

**Source.** `notes/closed-structure.md` F.7.4 §2–4, §7; `notes/design-decisions.md` §3; ledger D7, D7c–D7g.

**The product rows (chapter 9, §9.6; ledger S53).** (×-out) and the marked evaluation are rows like the others. They hold because × is ⊗ with its mixed cells inverted (C1′), so maps out of A × W are the multimaps (A, W ▸ Z) with a pseudo gap. Where `mix` at the gap of a plain multimap (L, A, W, R ▸ Z) follows from the target or source clause, (×-out) turns it into a map out of A × W (the rules called L-× in the notes). Weakening, (L, ⊤, R ▸ Z) ≃ (L, R ▸ Z), is the unit row itself, since the unit is ⊤ (one sort, §8.1). With these rows, function sets are A\ᵐB and F8 is derived at every pair (§9.6). Without them the kernel has no projection out of ⊗ (graded countermodel, `notes/ordinary-math.md` Theorem 6.4).

**Semantics of the product rows.** (×-out) at every gap: by the left and right rows, (L, A × W, R ▸ Z) ≃ (A × W ▸ L\(Z/R)), and C1′ with target L\(Z/R) says maps A × W → X are exactly the maps A ⊗ W → X that invert the mixed cells (`notes/conjectures/gray-vs-cartesian.md`, researcher proof verified). The marked evaluation: representing the marked multimaps gives Map(X, A\ᵐC) ≃ Map(A × X, C), so A\ᵐC is the cartesian Fun(A, C) by Yoneda, and its r-cells are the strong ones of C1″ (the mark tests boundary faces too). **Model scope:** C1′ is proved for the inductive Cat_ω and every finite n (Campion's cube density), and holds in the coinductively complete model by transfer through its reflector (Campion Thm 3.14, Cor. 3.15).

**Status.** Soundness: **proved** relative to C1′ (verified answer) and the locality-classes answer (verified); independent check passed (`notes/no-go-reexamined.md` §4.1). Agda: `Gray/Biclosed/ProdMarked.agda` (binary, L and R empty, no shape input, 1-truncated, independently reviewed): (×-out) as `MixRow`, the graded clauses, the derivation of FunSetsLoc's graded row (`clauses⇒graded`), and F8 at every pair from the marked residual (`ExpMix`). Block gaps, cuts at every gap and the cell-level reading are not in Agda (ledger S64(c⁗)(v)).

## 8.4 Derived rules

All of these are derived, none primitive:
- **(lhom):** [Θ, C] := C/⟦Θ⟧, the lax cotensor for shape diagrams. `notes/internal-hom.md` §5.1 states (lhom) for maps out of free objects (Δ ⊳ C), and chapter 6, §6.5 defines a lax cotensor as a limit. Both agree with C/⟦Θ⟧: at level 0 (maps W → –) by derivation, since under one sort (§8.1) all three represent the same functor on maps; at higher levels because the comparison κ_n : C/⟦Dⁿ⟧ → lim_{(Dⁿ)°}(const C) is `inv`, by the inverse data derived from (CEN) (§8.0 item 3 (iii)), which is equivalent to the shape-pair row, the kernel's mechanism for mixed cells (two shape inputs meeting), and derives it (`notes/chapter8-brep.md` §7.8–7.9; ledger S49(f)). Abstraction restricts φ : (⟦Δ⊗Θ⟧ ▸ C) by the shape-pair row to (⟦Δ⟧, ⟦Θ⟧ ▸ C) and applies c of the right row at n = 0; β is ε at n = 0; η is c at n = 1; naturality in Δ and C are n = 1 instances.
- **B ⊗ ⟦Θ⟧** (`notes/closed-structure.md` E.2; Θ is a free object): u_B := c_{right,0}(m_{B,⟦Θ⟧}), h♯ := c_{pair,0}(e^r ∘ (h, 1)), and its uniqueness is the n = 1 pair row. ⟦Δ⟧ ⊗ Θ ≃ ⟦Δ ⊗ Θ⟧ because both represent the same operation space.
- **Shape absorption** and **E.1's warning:** (B⊗C, ⟦Dᵏ⟧ ▸ D) ≃ (B, C, ⟦Dᵏ⟧ ▸ D) by the pair row, and the right row curries C together with the shape input, giving (B ▸ D/(C ⊗ ⟦Dᵏ⟧)).
- **(A\C)/B ≃ A\(C/B):** canonical but not literal; both represent (A, Φ, B ▸ C).
- 2-functoriality of A ⊗ – on lax cells and of – ⊗ B on oplax cells.

## 8.5 Conservativity over L

A **pure judgment** is (⟦Δ₁⟧, …, ⟦Δₖ⟧ ▸ ⟦Θ⟧) in a context with no hypotheses into a free object.

**Statement (one sort, Proposition S40.1 of `notes/one-sort-closed-structure.md`).** Assume C5⁺: for every pasting context Θ, the comparison F(Θ) → N⟦Θ⟧ is an ω-weak equivalence, where F(Θ) is the free CaTT model on Θ and N⟦Θ⟧ the CaTT model of closed derivable cells of the hom 𝒦(⊤, ⟦Θ⟧) (ledger C5, for chapters 1–9). In dimension 0 this says that the maps ⊤ → ⟦Θ⟧ are the images of CaTT terms over Θ up to invertible cells. In higher dimensions it cannot be put that way, because the ends of a cell need not be of the form t[η] (`notes/reviews/kernel-soundness-desc-gluing-2026-12-22.md` §3). With L-terms in place of CaTT terms it is false at Θ = D² ∨₀ D² (`notes/reviews/kernel-soundness-2026-12-22.md` §7). (C5⁺ is not a corollary of soundness and needs a gluing argument, `notes/kernel-soundness.md` §15). Then every pure judgment is connected by an invertible cell to the image of a CaTT substitution in the single hom: Σ_oΘ ⊢ σ : Σ_o(Δ₁ ⊗ … ⊗ Δₖ), fixing o and the carrier (Σ_o as in `notes/chapter8-brep.md` §7.9 step 1; the tensor's declared boundaries are chapter 5's templates read in that hom). The same holds for cells between pure judgments. So the pure judgments are exactly CaTT's in one hom, up to equivalence. They are **not** L substitutions Θ ⊢ σ : Δ₁ ⊗ … ⊗ Δₖ in general: for k = 1 and Δ₁ = D², the reverse interchanger is a map ⟦D²⟧ → ⟦D² ∨₀ D²⟧ and is not one (`notes/one-sort-closed-structure.md` §2).
- Semantic form, without C5⁺: for a signature whose generators all have outputs in 𝒜 (atoms, and X\T, T/X with T ∈ 𝒜), the free model's pure operation spaces are the shape base's (Theorem S40(a)′ part 3, by gluing along the nerve). This covers every pure context.
- **Hypothetical contexts (exact criterion, `notes/one-sort-closed-structure.md` §7.5, verified researcher answer).** For a context with hypotheses Σ, the pure operation spaces are the shape base's iff no hypothesis x : (F₁, …, F_k ▸ F) whose inputs are all derivable from Σ with shapes erased to I (Lambek calculus with unit and weakening) has a non-unit shape ⟦Θ⟧ in a positive position of F reached only through residual domains X that are themselves derivable. This is decidable for finite Σ. When it fails, the context derives a new point ⊤ → ⟦D¹⟧, as a hypothesis into a shape should (§7.4's x : ( ▸ ⟦D¹⟧ ⊗ A)). In particular every hypothesis with no positive non-unit shape in its output keeps the pure judgments L's (Theorem B there).

**Status.** **Proved** at argument level, relative to C5⁺, whose non-collapse half is proved under L (𝔖) and whose weak half is open. Soundness of the whole kernel (E11) gives only that a derivable cell between two terms over Θ comes from a term. That every derivable cell of ⟦Θ⟧ is connected to a term by a derivable invertible cell needs a gluing argument for the whole kernel, of the kind used for chapter 8 alone in the semantic form above (`notes/reviews/kernel-soundness-2026-12-22.md` §7). The semantic form is independently checked (`notes/one-sort-closed-structure.md` §7.3). **Source:** `notes/one-sort-closed-structure.md` §2, §7.

## 8.6 What the closed structure does not change

L's coherence rule and its side condition (chapter 2, §2.2); the type ≡ of chapter 3. The pseudo (cartesian) hom of `notes/internal-hom.md` §5.4–5.5 is A\ᵐC (§8.2), so it is not a separate construction.

## 8.7 Dualities

The object duality (–)^K and the ambient duality D_J act differently on the biclosed rules.

**Rule.** None. The dualities are meta-operations on derivations, not rules.

**Statement.**
- **Ambient dualities with 1 ∈ J do not act.** A multimap (X₁, …, Xₙ ▸ Z) is an ambient 1-cell. Reversing it gives a map from Z to a tensor, which is not a multimap for n ≠ 1.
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
- **Other K** turn ⊗ into the twisted tensor ⊗_ε, which is not a formula. They have no action on the biclosed rules.

**Example.** Over L, the right curry of a lax transformation α : (B, ⟦D¹⟧ ▸ C) mirrors to the left curry of an oplax transformation of opposites, with the same derivation.

**Status.** The mirror's action on the rows: **Agda-checked** (`src/CaTTExp/Gray/Biclosed/Mirror.agda`: `mirRow-invol`, `H-mir`, `B-mir`, `rmap-mir`, `rowsOf-mir`, no postulates). The action on directed cuts, boundary comparisons and shape restrictions: **stated** (argued in the note). The core classification it relies on: chapter 2, §2.7. **Source.** `notes/closed-structure.md` §D.5; ledger D8.

## 8.8 Free objects and shapes: one sort

**One sort (`notes/design-decisions.md` §10; ledger S40).** The shapes ⟦Θ⟧ of this chapter are chapter 7's free objects, and the unit is ⊤ = lim_ε. There is no bridge rule between shapes and objects. (A rule of that kind, GB-shape, option K2 of `notes/design-decisions.md` §4, would have the identity as its multimap ι_Θ and the identity restriction as its row.)

**What this gives.** The following hold by definition: elements ⊤ → C are points ( ▸ C); maps out of ⟦Θ⟧ are shape diagrams (⟦Θ⟧ ▸ C); weakening is the unit row at ⊤; the projections out of ⊗ and the comparison κ_{A,W} come from it (chapter 9, §9.6); chapter 6's lax cotensor lim_{Θ°}(const C) and C/⟦Θ⟧ represent the same functor on maps (at higher levels through the shape-pair row, §8.4); and ⟦Δ⟧ ⊗ ⟦Θ⟧ ≃ ⟦Δ ⊗ Θ⟧ by the pair and shape-pair rows.

**Why.** A separate shape sort would duplicate every pasting shape and need a bridge rule per shape, a sort discipline on context entries, and a second ⊤ (ledger S26m). One sort keeps decidability (Lemma GB-dec: ⟦Θ⟧ is a syntactically recognisable form) and soundness in Cat_ω (shapes and free objects are both Θ there). Conservativity holds in the form of §8.5 relative to C5⁺, which a two-sort design would need anyway for its data copies of the shapes. Exactness is proved for one sort and independently checked, with amendment A1: the unit is terminal.

**Status.** Soundness: **proved** (Cat_ω). Exactness for one sort: **proved** at argument level, independently checked (`notes/one-sort-closed-structure.md` §7.2–7.3). Conservativity: §8.5. Agda: `Gray/Biclosed/OneSort` (one sort); a single ⊤ that is lim_ε, recognised by INIT: `Binder/OneTop`.

## 8.9 Open surface questions

**Q8.1. How multimaps are written.**
- *Option A: as in the kernel,* `t : (X₁, …, Xₙ ▸ Z)`. Exact; unfamiliar.
- *Option B: curried function types* `X₁ → … → Xₙ → Z`, elaborated by the rows. Familiar; hides that the inputs are tensored, not producted, and that the order of inputs is the order of time.
- *Worked example.* A lax transformation between F, G : B → C is `α : (B, ⟦D¹⟧ ▸ C)` in A, and `α : B → ⟦D¹⟧ → C` in B; in B the user must learn that swapping the two arguments gives an oplax transformation.
- **Decision (evidence: `notes/surface-decisions.md`):** Option A (`(X₁, …, Xₙ ▸ Z)`), by Q0.1's principle (align the surface with the kernel). B makes swapping two arguments silently turn lax into oplax. Tested in `checker/vignettes/15-multimaps.ktt`: `(B, D1 |> C)` and `(D1, B |> C)` are distinct types; the rows curry the lax one to `D1 -> B\C` or `B -> C/D1`, and asking for it at `D1 -> C/B` is a type error naming both types (`notes/kernel-checker.md` K14).

**Q8.2. Which residual names the user sees.**
- *Option A: A\C and C/A* (kernel). Short; the side of the slash encodes lax versus oplax, which is easy to misremember (the hazard of `notes/conventions.md` §3.2).
- *Option B: `Fun^lax(A, C)` and `Fun^oplax(A, C)`.* Self-describing; longer.
- **Decision (evidence: `notes/surface-decisions.md`):** Option A (`A\C`, `C/A`). Under Q8.1 A the slash is read off the input list (A leftmost or rightmost), so it encodes position, not orientation. Users may define `Fun^lax(A, C) := A\C`. Tested: the checker prints residuals positionally in every error, so a lax/oplax mix-up shows as `B -> (C/D1) against D1 -> (C/B)` (`15-multimaps`).

**Q8.3. Whether currying is explicit.** `c` and `ε` of the rows are explicit terms.
- *Option A: explicit* `curry`, `uncurry`. Every use is visible.
- *Option B: implicit,* inserted by the elaborator at type mismatches between (Φ ▸ A\C) and (A, Φ ▸ C). Convenient; every inserted ε is an invertible cell the user did not write.
- **Decision (evidence: `notes/surface-decisions.md`):** Option B (implicit), with `curry`/`uncurry` still writable. The inserted cells are invertible: with (LAM-inv) the η/Λ pattern is derivably `inv` (`09-lam-inv`), so this is the same kind of insertion as Q0.3. The insertion point is fixed by the types. Tested: implicit currying runs in the checker as an untrusted producer (c or r(x), several steps when needed, each re-checked) and never moves a shape input past an input (`15-multimaps`, negative controls; `notes/kernel-checker.md` K14).
