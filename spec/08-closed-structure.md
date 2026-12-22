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
2. two `inv` clauses of chapter 3's mark judgment on canonical comparisons: **A1**, the map I → lim_ε = ⊤ is `inv` (the unit is terminal), and **C1′**, the map μ(X, m : (A, W ▸ X) mix(A|W)) → A × W is `inv` (the product row (×-out));
3. a third `inv` clause, **(a′)**: for every n and C, the canonical comparison κ_n : C/⟦Dⁿ⟧ → lim_{(Dⁿ)°}(const C) is `inv` (the right residual by a disk is chapter 6's lax cotensor). *(Audit 2026-12-22, `notes/residual-beta-gap.md` §3.3: if (CEN) is adopted, κ_n's inverse data is derived. No adopted derivation reads (a′)'s mark, since GB-probe and (lhom) use κ_n only through Lemma EP's inverse data. The clause is kept, because removing it would unmark user terms that contain κ_n for (OP-inv), (INV-fac) and FULL, and the saturation theorem of §3 rules out recovering the mark from the inverse.)* κ_n is the level-0 shape-input reading of e^r : (C/⟦Dⁿ⟧, ⟦Dⁿ⟧ ▸ C) followed by lim's Λ. (a′) gives the kernel's treatment of mixed cells, where two shape inputs meet: the multimap p_{Δ,Θ} : (⟦Δ⟧, ⟦Θ⟧ ▸ ⟦Δ ⊗ Θ⟧) with the shape-pair row is derived from it (GB-probe). It is derived at disk pairs (Dᵐ, Dⁿ), every m, n, by `notes/chapter8-brep.md` §7.9 (the context comparison sits in the one hom 𝒦(⊤, C), where both contexts are strong Steiner one-cut extensions, R1 Thm 6.6; each goal gap is reached by currying both data inputs away with the row that keeps it), and at general pasting shapes by Prop. P's reduction. The two are equivalent (§8.3, (lhom)). Argument level, independently checked (`notes/archive/reviews/chapter8-brep-2026-12-16.md` Addendum 3), relative to chapter 6's horn form at every level (S77(e)), INIT's and the rows' higher clauses (S52(b)) and R1 Part VII;
4. the gap marks of §8.1.

§8.2–8.3 state the universal multimaps, rows and templates in the form a checker uses, as chapter 6 does for limits.

**Status.** Argument level. The statement above and Lemma R: independently checked, amendments (M1)–(M4) applied (`notes/archive/reviews/chapter8-brep-2026-12-16.md` §2). Theorem N: re-checked at argument level in the model of ∞-groupoids (review, Addendum A.1). The derivation of p and the shape-pair row from (a′) (item 3, note §7.9): independently checked. Derivability of the cut goals at levels ≥ 1 rests on BREP's higher clauses (ledger S52(b)); their soundness does not (§8.3). Agda: the templates of §8.3 (`Gray/Biclosed`); the translation of the universal multimaps and goals into `Binder/Brep` terms is open (ledger S40(e)).

## 8.1 Judgments

**Rule.**
```
(GB-form)   Γ ⊢ A : ⋆    Γ ⊢ B : ⋆   ⟹   Γ ⊢ A ⊗ B : ⋆,   Γ ⊢ A\B : ⋆,   Γ ⊢ B/A : ⋆,   Γ ⊢ A\ᵐB : ⋆
Γ ⊢ t : (X₁, …, Xₙ ▸ Z)        n ≥ 0; a map X₁ ⊗ … ⊗ Xₙ → Z, the list never bracketed
```
- With n = 1 a multimap is an ambient 1-cell. With one shape input it is a **shape diagram**: (⟦Δ⟧ ▸ C) is a map out of chapter 7's free object ⟦Δ⟧ = μ(Δ_Δ), i.e. a Δ-shaped diagram in C. A point ( ▸ C) is a map out of the unit, which is ⊤ = lim_ε, i.e. an element ⊤ → C of chapter 6.
- A **shape input** is an input position holding a representable ⟦Θ⟧, i.e. the free object on a pasting context Θ (chapter 7). The notes and rule labels also call it a time slot or a probe. (B, ⟦Dᵏ⟧ ▸ C) is a lax k-cell between maps B → C; (⟦Dᵏ⟧, B ▸ C) is an oplax one; a slot between two data inputs gives mixed cells. Faces are restrictions along ⟦s⟧, ⟦t⟧ : ⟦Dᵏ⁻¹⟧ → ⟦Dᵏ⟧.
- **Invertible cells** are the `inv` mark of chapter 3 at a shape input, in any gap. A cell (Z, ⟦Dᵐ⟧, Z′ ▸ C) is `inv` iff its full currying, the m-cell (⟦Dᵐ⟧ ▸ Z\(C/Z′)) given by the left and right rows, has chapter 3's `inv`. This is a definition, not a second mechanism, and it does not depend on the gap or on the order of currying. In the rightmost gap it is the same as an extra slot all of whose cells are invertible. (OBJ-k), (T-fill) and (SUB-tail) (chapter 6, §6.9; tail levels only, sound because Cat_n is an exponential ideal for both Gray homs) read the slot in any gap. With (SUB-tail) at every gap, the (OBJ-k) gap reading is admissible from the `grpd_k` datum (`notes/grpd-datum.md` §3.3, *Time slots*, S78(a2), argued): a cell at a shape input whose output is C, with `C grpd_k` (resp. `C trunc n`) and hom-dimension ≥ k (resp. level ≥ n + 1), is `inv` (resp. has fillers). Ledger S49(f), S51(b)(2); `notes/vestigial-review.md` §10.
- **Gap marks** (ledger S53; `notes/no-go-reexamined.md` §1, independent check §4.1). For a multimap t : (L, P, Q, R ▸ Z), where P and Q are consecutive nonempty **blocks** of inputs, `t mix(P|Q)` says that the full currying (⊗P, ⊗Q ▸ L\(Z/R)) inverts every mixed cell: the image of u_p ⊗ u_q along every pair of maps Dᵖ → ⊗P, D^q → ⊗Q with p, q ≥ 1. With singleton blocks this is a mark on one gap. The mark is a U1-style mark judgment with these clauses, each syntax-directed:
  - *declared:* a hypothesis may be declared with a gap mark, and a substitution must certify it;
  - *target (graded):* ⊗P `linv_p`, ⊗Q `linv_q` (read factorwise: every input of the block, with p, q the minima) and Z `grpd_{p+q}` (p, q ∈ {1, …, ∞}). The clause reads the actual target Z at every gap, because Cat_{k−1} is an exponential ideal for both Gray homs (Campion Thm 3.14), so L\(Z/R) is `grpd_{p+q}` when Z is. Sound by Theorem 1.3 of `notes/conjectures/answered/gray-cartesian-locality-classes-2026-12-15.md` with C1′;
  - *source:* some input of P, or of Q, is `grpd_1`. Sound by `notes/vestigial-review.md` Proposition 9.3: κ is then an equivalence;
  - *closure:* the mark survives every cut into L, R, P or Q (precomposition preserves inverted cells; a multi-input cut into a slot of P enlarges the block P), and every cut along κ (below) produces it;
  - *cells:* for a cell at a shape input, the mark is read on the cell itself, with its slot inside the curried target, never on its endpoints alone. Marked endpoints do not give a marked cell: the marked hom is not locally full (C1″, `notes/conjectures/gray-vs-cartesian.md` researcher §7).
  - *witnessed intro* (MIX-intro): for t : (A, W ▸ Z) (L, R curried into Z, blocks merged by the pair row),
    ```
    Γ, X : ⋆, Y : ⋆, a : (X, ⟦D¹⟧ ▸ A), b : (⟦D¹⟧, Y ▸ W)  ⊢  w : (inverse data for sq(t; a, b), as in inv-intro)
    ───────────────────────────────────────────────────────────────────────────
    Γ ⊢ t mix(A|W)
    ```
    where sq(t; a, b) : (X, ⟦D²⟧, Y ▸ Z) is t ∘ (a, b), read through the shape-pair row at ⟦D¹ ⊗ D¹⟧ and restricted along the L substitution σ_□ : D² → D¹ ⊗ D¹ that picks the generating square. X, Y, a, b are generic and w is an explicit term, the internal ∀ of (GRPD-intro) (§3.9, (S-∀)). Sound: two-sided Lemma L with the collapses q_{k,1}, q_{1,k}. Semantically exact: by C1′ the premise, read in a model over all X, Y, a, b, is equivalent to the mark; a term w need not exist whenever the mark holds, and such marks come through the other clauses. It derives the target clause at p = q = 1 and the source clause (the latter through L's coherences for the generic square's pasting and identity laws); the target clause at higher (p, q) stays a clause. Citation owed: completeness of the two Campion models (invertible iff the cell extends along σ_k); the coinductive half is supplied by ORW Lemma 5.23 (`notes/marks-soundness.md` §2, F1), the inductive half stays owed, shared with (GRPD-intro). `notes/no-go-reexamined.md` §1.6, independent check §4.5. Agda: `Gray/Biclosed/MixIntro.agda`, over an abstract interface (independently reviewed).
  - *evidence at mix premises* (argument level, independently checked, `notes/reviews/mix-evidence-2026-12-22.md`). Wherever a rule has a premise `t mix(P|Q)`, the premise may be met by evidence, the way §3.7 meets `inv` and `ps` premises. The evidence layer has four forms for it, and each is checked structurally:
    ```
    m ::= !                       the judgment itself
        | intro(e)                (MIX-intro), with its premise met by inv evidence e (§3.7) for sq(t; a, b), read through its full currying, in Γ, X, Y, a, b with X, Y, a, b generic
        | conj(θ; e_θ; m)         t′ mix(P|Q) from m : t mix(P|Q), along a cell θ : t ⇒ t′ or t′ ⇒ t at a shape input in any gap, with e_θ inv evidence for θ
        | cut(m; s)               the *closure* clause applied to m: the cut of s into L, R, P or Q has the mark (with the enlarged block for a multi-input cut into P or Q)
    ```
    A rule whose mix premise is met by evidence concludes by evidence that records it (cut(m; s) for *closure*; the rows (×-out) and marked evaluation, and cuts into C1′'s entry, take m as part of their own evidence), never by the bare judgment. The judgment `t mix(P|Q)` itself does not read evidence. Under the *cells* clause the same forms apply one level up, to a k-cell α at a shape input read with its slot in the curried target: intro(e) with sq(α; a, b), and conj along θ : α ⇛ α′ or α′ ⇛ α, a (k+1)-cell at the same slot between parallel k-cells, with e_θ inv evidence. Neither reads α's endpoints, so the warning of the *cells* clause stands.

    *Soundness* (reference model).
    - *intro(e):* (MIX-intro)'s argument (two-sided Lemma L) uses its premise only as invertibility of sq(t; a, b), as a 2-cell of X\(Z/Y), at every X, Y, a, b. Inv evidence in the generic context gives exactly that (§3.7). Sound relative to (MIX-intro)'s owed citation.
    - *conj:* θ inv means its full currying extends along D¹ → E¹, so θ extends to X ⊗ E¹ ⊗ Y → Z in its slot. The tensor preserves equivalences, so X ⊗ E¹ ⊗ Y ≃ X ⊗ Y, and both endpoint inclusions are sections of that equivalence. Hence t ≃ t′ in Map(⊗L ⊗ ⊗P ⊗ ⊗Q ⊗ ⊗R, Z) ≃ Map(⊗P ⊗ ⊗Q, L\(Z/R)). `mix(P|Q)` holds on a union of path components (the image of maps out of the localization at the mixed cells), so t′ has it iff t does. When θ's slot is at the end of Q (a lax transformation between the curried maps; the start of P is the oplax mirror), there is also a direct argument, valid wherever Lemma 2.1 holds. An invertible lax transformation has invertible components and naturality cells at every level (Lemma 2.1, §3.3; conversely Theorem 2.2′). At a mixed n-cell c, n = p + q, the naturality cell θ_c (the cylinder formula, §2.5) has on one side t(c) and on the other t′(c). Each side's n-cell is whiskered only by naturality cells θ_x at boundary cells x of c and composed in dimension n − 1 with the naturality cell at a codimension-1 face, all invertible. By 2-out-of-3 and whisker reflection along invertible cells, t′(c) is invertible iff t(c) is. Which side carries which depends on the parity of n and on the direction of θ, but the conclusion does not.
    - *cells:* θ ∘ q_{k,1} (q_{k,1} : Dᵏ ⊗ D¹ → Dᵏ⁺¹ the collapse) is a cell from α to α′ of the multimap hom of α read as a multimap, with naturality cells identities and θ, so it is inv by Theorem 2.2′ and the base case applies.
    - *Scope:* checking is decidable. sq(t; a, b) is built from t, θ is type-checked with t or α as an endpoint, and e, e_θ, m are checked recursively by §3.7 and this layer. conj and cut add no term; intro(e) adds only the terms inside e, type-checked as in §3.7. No term former is added. A substitution may certify a declared gap mark by evidence ((S-sub), §3.9). Marks derived from it then survive the substitution as evidence, through cut. Substitutions certified by the judgment keep the judgment's substitution stability.

    Agda: not yet encoded (`Binder/GapMark` has the declared and closure clauses only).
- **Substitution** is planar, as in a planar multicategory. **Planar substitution is a term former, not a meta-operation:** a composite f ∘ (1_L, g, 1_R) is a term node (the slot action ⟪L, g, R⟫ followed by f), and its laws (associativity, units, interchange of disjoint slots, the action on cells) are cells, as CaTT's composites are coherences rather than equations (standard 5). They are the instances of one former, **(SLOT-coh)**: `coh` over a planar pasting context, whose side condition is chapter 2's, decided in the free planar multicategory on the context instead of 𝔉(Γ). A planar pasting context has unmarked object entries, unmarked single-output multimap entries (nodes), and cell entries of two kinds:
  - **`inv` cells, in any slot.** The cells over the nodes of one hom form a pasting context there, and each such context is collapsed to one node. The condition then asks for equal forests after collapsing, with every class and every object occurring on both sides.
  - **Directed cells,** only on nodes of the last tree of the forest whose path to its root runs through last slots, with the context linear.
  - **Optional extension, not in the kernel: `inv` 2-cells between composites (the rewriting form).** It is conditional on Claim D. Claim D has a researchers' positive answer, received 2026-12-22 (`notes/conjectures/answered/planar-operad-squier-branchings-2026-12-22.md`, Q3), which is under independent check. It was moved out on 2026-12-22, because every use of it in the kernel, the cylinder and (HR), is an instance of the tensored form. It adds only coherence for user-chosen `inv` cells between composites of non-cylinder shape (`notes/slot-coherence.md` §2.8, with a worked example). Each cell is read as a rule between planar trees. The rules must be oriented by the lexicographic path order and have no critical pairs. The condition asks for equal normal forms, with every object and class occurring in the type. The cylinder of a bare context is an instance: two copies, arbitrary maps e_x : x₀ → x₁, and `inv` squares f₁ ∘ ⟪e⟫ ⇒ e ∘ f₀. So the squares of maps are instances, and so is the comparison of a single coherence across a transition cylinder, a cell one dimension up, which is what the span translation's (HR) uses. That holds for every coherence by `notes/slot-coherence.md` §2.5's argument, and Agda checks it at one coherence. Over a context with inv cells between nodes, those cells are collapsed first. The squares with one rule, together with their 3-cell fillers (the cylinder's components σ_α), must then form a tree, which is collapsed to one rule. That gives (HR) for coherences over such contexts too, by the sketch in `notes/slot-coherence.md` §2.5. The compatibility of the group collapse with the node collapse is proved (`notes/slot-coherence.md` §2.6, T1), and Agda checks the instance at one coherence.

`nest`, `unit`, `swap`, their reverses, their inverse laws and every higher coherence between them are instances. So is ⟪L, α, R⟫ for an `inv` α and any L, R, with its functoriality and the naturality of the laws in α. ⟪L, α, []⟫ for a lax α is an instance of the directed form. Every coherence of the `inv` form, and every one in the coherence case, is `inv`.

The two `inv` forms of the kernel, and the extension's rewriting form, are decidable tests for one condition: the operad presented by the context, with its cells inverted, has discrete operation spaces, and the lowest maps lie in one component. Soundness is shown once for that condition, and the bare and node-cell tests are shown to imply it, all at argument level, independently checked. The extension's rewriting test implies it given a homotopical Squier statement for planar operads, which is open (`notes/slot-coherence.md` §2.6; `notes/conjectures/answered/planar-operad-squier-prompt-2026-12-22.md`). **Cylinders and spans (the tensored form, `notes/slot-coherence.md` §2.7):** the rule also applies over Π ⊗ J, for J a shape with a derivation in the class 𝒮, which the rule checks. 𝒮 is generated from pt and [1] by gluing along one object, filling a path with a new arrow and an `inv` 2-cell, and **Leibniz (Gray) products**, which have a generator for every pair of generators. Every J in 𝒮 realizes to a poset (Lemma S). The parallel pair is excluded. *Repaired 2026-12-22:* the version merged first built products with only `inv` squares, and it accepted an unsound head at [1]³ (`notes/reviews/slot-tensor-closed-formula-check-2026-12-22.md`). The repaired rule passed its brute-force recheck at [1]³, [2]×[1], [1]×[2] and [1]⁴ (same review, §5). Here Π ⊗ J is the Gray tensor of the context with J, built entry by entry. Its generators (c, j) are `inv` once j is not an object and c is not one. The side condition tests Π alone, with a base test of the kernel (not the rewriting test), and asks that the projection of A to Π have its two top faces of one image. So every (HR) cell of the span translation is an `inv` coherence-case instance. Soundness is at argument level, with the closed formula P ⊗ J ≃ P × |J|^⊔ for every shape (`notes/kernel-soundness.md` §41.3), checked against the gluing's 15 items. Source: `notes/slot-coherence.md`. Soundness: argument level, L's argument with the free planar multicategory as the device, checked in `notes/archive/reviews/slot-coherence-check-2026-12-22.md` and `slot-coherence-cells-check-2026-12-22.md`. Agda: the bare form and the `inv`-cell form, with `nest`, `unit`, `swap` and `sc` (R nonempty) checked as instances (`Binder/SlotCohSide`, `Binder/BrepMMSlotCohExamples`), and the former in `CaTTExp.Kernel`. The rewriting form is in Agda too, with the cylinder checked in the binder and in the kernel (`BrepMMSlotCohExamples` §6, `KernelSlotCohExamples.cyl-kernel`). The directed form, and cylinders of contexts with cells (which need 3-cell fillers of critical pairs), are not (ledger S40(e1)). Both checkers already work this way (`Gray/Biclosed`'s `comp`, `Binder/BrepMMSlot`). A judgmental planar substitution would force a strictly associative model of the Gray multicategory (`notes/reviews/multimap-interpretation-2026-12-22.md` §1) and is not used. An L substitution σ : Θ′ → Θ restricts a shape input along ⟦σ⟧, so composition inside a one-hole hom is L's coherence with its side condition (computed in 𝔉, chapter 2, §2.2).
- **One sort of objects (`notes/design-decisions.md` §10; ledger S40).** The shapes ⟦Θ⟧ in multimap types are chapter 7's free objects, not a separate shape sort. Any object, a free object included, may stand in any input or output position, and context entries are unrestricted. The unit of the tensor is ⊤ = lim_ε, which is terminal (A1, §8.0: the comparison I → ⊤ from the BREP unit I = μ(X, x : ( ▸ X)) is `inv`, so every multimap space into the unit is contractible because ⊤ has `uni`), and ⟦D⁰⟧ ≃ ⊤ by Yoneda. No bridge rule between shapes and objects is needed (§8.8).

**Status.** **Agda-checked** (`src/CaTTExp/Gray/Biclosed/Syntax`, `Typing`: formulas, multimap types, cell types with a gap and a mode, a checker; the boundary-comparison term `glue` has a stated typing rule standing for an L composite not derived in Agda; its boundary comparisons must sit at the gap of the level they are glued to; Theorem S holds in Agda with inv read as strictly invertible, `Gray/Biclosed/Inv/Soundness`). One sort in Agda: `Gray/Biclosed/OneSort` (kernel instances with no sort condition, closed under substitutions whose object part is shp-free; the step-4′ instance accepted; A1's carrier fact in the poset model: the unit is the one-point poset), and the here-node check of the operation symbols mm and mmc does not ask for data-sortedness (`Binder/Multimap`); shapes in their types are Agda-checked on instances (ledger S26m (3); that every admitted ⟦Θ⟧ is typed ⋆, and the presupposition law of that signature, are open: S26m (3b), S77), for the shapes generated from the disks by Θ ⊠ D⁰, D⁰ ⊠ Θ, Θ ⊠ D¹ and D¹ ⊠ Θ (iterated) whenever the Gray cylinder construction returns a context: in `Binder/OneSignature` the type of mmc may mention such a ⟦Θ⟧, read as INIT's free object μ(Δ_⟨Θ⟩) on the shape's pure context (`Binder/MultimapCells`' `CellsConstruction` is parametric in which shapes are admitted and their objects); the data of ⟦D⁰⟧ ≃ ⊤ is checked there (both maps and both 2-cells well typed: e ; ! ⇒ id by `uni`, id ⇒ ! ; e by INIT's uni_0; that the 2-cells are invertible is not checked); a tensor Θ ⊠ Θ′ in which neither factor is D⁰ or D¹ (e.g. D² ⊠ D²) waits on a pure context for it (ledger D3). `SortDisc` and `ShapeRow` encode a two-sort variant and are not used by the kernel. **Source:** `notes/closed-structure.md` F.7.4 §1.

## 8.2 The universal multimaps

These are the multimaps through which the objects of this chapter have their universal properties: the pairing into ⊗, the evaluations out of the residuals, and the point of the unit.

**Rule.**
```
(GB-pair)   (U V : ⋆)  ⊢  m_{U,V} : (U, V ▸ U ⊗ V)
(GB-evℓ)    (A C : ⋆)  ⊢  e^ℓ_{A,C} : (A, A\C ▸ C)
(GB-evr)    (A C : ⋆)  ⊢  e^r_{A,C} : (C/A, A ▸ C)
(GB-probe)  ⊢  p_{Δ,Θ} : (⟦Δ⟧, ⟦Θ⟧ ▸ ⟦Δ ⊗ Θ⟧)      for pasting shapes Δ, Θ   [derived from (a′), §8.0 item 3]
(GB-unit)   ⊢  tt : ( ▸ ⊤)       (the image of I's generic point under I → ⊤, `inv` by A1)
(GB-evm)    (A C : ⋆)  ⊢  e^m_{A,C} : (A, A\ᵐC ▸ C)  with  e^m mix(A|A\ᵐC)
```
A\ᵐC is the **marked residual**, the left residual restricted to the marked multimaps. In Cat_ω it is the cartesian Fun(A, C), a sub-object of A\C that is not locally full (C1″).
Δ ⊗ Θ in (GB-probe) is the Gray tensor of contexts (chapter 5, §5.3), and p is its pair of inclusions. p and the shape-pair row are not primitive: they are derived from the clause (a′) (§8.0 item 3; `notes/chapter8-brep.md` §7.9). They are listed here because the other rows and (MIX-intro) use them.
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

For the last two rows, B is the marked multimap space: the ball b of (GB-cut) and the cell b of (GB-dcut) must carry the mark, read on b itself (§8.1, *cells*). κ_{A,W} : (A, W ▸ A × W) is the comparison of §9.6, given by ×'s `uni` from the projections. (×-out) has no premise on A, W or Z.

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

**The product rows (chapter 9, §9.6; ledger S53).** (×-out) and the marked evaluation are rows like the others. They hold because × is ⊗ with its mixed cells inverted (C1′), so maps out of A × W are the multimaps (A, W ▸ Z) with the gap marked. Where the gap mark of a plain multimap (L, A, W, R ▸ Z) follows from the target or source clause, (×-out) turns it into a map out of A × W (the rules called L-× in the notes). Weakening, (L, ⊤, R ▸ Z) ≃ (L, R ▸ Z), is the unit row itself, since the unit is ⊤ (one sort, §8.1). With these rows, function sets are A\ᵐB and F8 is derived at every pair (§9.6). Without them the kernel has no projection out of ⊗ (graded countermodel, `notes/ordinary-math.md` Theorem 6.4).

**Semantics of the product rows.** (×-out) at every gap: by the left and right rows, (L, A × W, R ▸ Z) ≃ (A × W ▸ L\(Z/R)), and C1′ with target L\(Z/R) says maps A × W → X are exactly the maps A ⊗ W → X that invert the mixed cells (`notes/conjectures/gray-vs-cartesian.md`, researcher proof verified). The marked evaluation: representing the marked multimaps gives Map(X, A\ᵐC) ≃ Map(A × X, C), so A\ᵐC is the cartesian Fun(A, C) by Yoneda, and its r-cells are the strong ones of C1″ (the mark tests boundary faces too). **Model scope:** C1′ is proved for the inductive Cat_ω and every finite n (Campion's cube density), and holds in the coinductively complete model by transfer through its reflector (Campion Thm 3.14, Cor. 3.15).

**Status.** Soundness: **proved** relative to C1′ (verified answer) and the locality-classes answer (verified); independent check passed (`notes/no-go-reexamined.md` §4.1). Agda: `Gray/Biclosed/ProdMarked.agda` (binary, L and R empty, no shape input, 1-truncated, independently reviewed): (×-out) as `MixRow`, the graded clauses, the derivation of FunSetsLoc's graded row (`clauses⇒graded`), and F8 at every pair from the marked residual (`ExpMix`). Block gaps, cuts at every gap and the cell-level reading are not in Agda (ledger S64(c⁗)(v)).

## 8.4 Derived rules

All of these are derived, none primitive:
- **(lhom):** [Θ, C] := C/⟦Θ⟧, the lax cotensor for shape diagrams. `notes/internal-hom.md` §5.1 states (lhom) for maps out of free objects (Δ ⊳ C), and chapter 6, §6.5 defines a lax cotensor as a limit. Both agree with C/⟦Θ⟧: at level 0 (maps W → –) by derivation, since under one sort (§8.1) all three represent the same functor on maps; at higher levels by the clause (a′) that the comparison C/⟦Dⁿ⟧ → lim_{(Dⁿ)°}(const C) is `inv` (§8.0 item 3), which is equivalent to the shape-pair row, the kernel's mechanism for mixed cells (two shape inputs meeting), and derives it (`notes/chapter8-brep.md` §7.8–7.9; ledger S49(f)). Abstraction restricts φ : (⟦Δ⊗Θ⟧ ▸ C) by the shape-pair row to (⟦Δ⟧, ⟦Θ⟧ ▸ C) and applies c of the right row at n = 0; β is ε at n = 0; η is c at n = 1; naturality in Δ and C are n = 1 instances.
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

L's coherence rule and its side condition (chapter 2, §2.2); the marks of chapter 3. The pseudo (cartesian) hom of `notes/internal-hom.md` §5.4–5.5 is A\ᵐC (§8.2), so it is not a separate construction.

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
