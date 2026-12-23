# Which design elements follow from the aims? (2026-12-14, ledger S49)

*Thread "Remove vestigial design elements". Anthony (2026-12-14): "the design should be reviewed for other vestigial elements that don't follow from the big picture aims." The precedent is `archive/split-marks-review.md` (S48): `lsplit`/`rsplit` came from the research route (T₁₂), not from the aims, and were removed. This note applies the same test to every element of spec chapters 0–9 (standards 3, 4: options with a practical comparison, evidence decides, most general version).*

> **Current state (2026-12-22):** this review was made while the kernel was uniform L. The kernel is now two-tier L. The parts about uniform L, and the inventory and candidate lists, are in [archive/vestigial-review.md](archive/vestigial-review.md). The results of §3, §7.1, §7.2, §8.1, §8.2, §9 and §10 are still used.

## 0. Result

**Removed or demoted (evidence decisive):**
1. **`ps*` as a kernel judgment** (S49(a), §3.1). Since S47 no rule reads it. It is now a defined abbreviation over `ps`. Agda: `Gray/MarksNoPsStar.agda`.
2. **Free-object heads in the §1.6 head table** (S49(c), §3.2). ⟦Γ⟧, η_{Γ,x}, ⟨–⟩ and LIFT are INIT terms (S23 closed). They are notation, not kernel formers.
3. **The law-set parameter "V + S" in kernel statements** (S49(d), §3.3). After S48 the kernel computes in V with `ord` objects killed. Chapters 3, 5, 8 and 9 no longer describe the kernel's theory as V + S.
4. **`trunc n` as its own mechanism** (S49(e), §3.4). It is the built-in scheme Trunc_n. (T-fill), (T-ctr) and (T-inv) are scheme instances, with no change to what is derivable.

**Open (not decisive), each with an owner:** the `inv` clause list against (COH-cert), and where certificates live (S49(b), §4.1); chapter 8's one-sort leftovers, GB-pt, the unit row at ⟦D⁰⟧, GB-probe and the inv mode (S49(f), §4.2); whether V's leastness depends on the T₁₂ signature and on the decision-device requirements (S49(g), §4.3); the colimit heads (S37(e′), §4.4).

**Kept** with the reason from the aims: §5.

## 1. The aims, and the test

CaTTExp designs a CaTT-style proof assistant whose reference reading is 𝒦, the ω-category of ω-categories with lax transformations (§0.1). It is one system, with no choice of model class (S31, S32); models justify rules and are not targets. Its commitments:
- **A1.** CaTT-style rule classes with published precedents (§0.3).
- **A2.** The most general version by derivability (§0.4): uniform L, with less general systems recovered by marks (lax / pseudo / strict).
- **A3.** No universe in the kernel (§0.2; a universe has been a research goal since 2026-12-23 (S139)).
- **A4.** No definitional equalities; universal properties are cells (§0.3).
- **A5.** A minimal, decidable kernel, with conveniences and fast paths above it, proved conservative (§0.5, §0.6, the ⊢hpol precedent).
- **A6.** Enough ordinary mathematics (chapter 9 criterion).
- **A7.** Few general principles rather than a growing list of special rules (P5, P6 of `stated-preferences.md`).

**The test.** An element belongs if one of these commitments requires it, or if it is an instance of a general mechanism that one of them requires. It is **vestigial** if it is history of the research route, a workaround, a special case of a mechanism the kernel already has, or derivable from other kernel rules.

## 2. Inventory

*Archived 2026-12-22 in [archive/vestigial-review.md](archive/vestigial-review.md): the inventory and the candidates describe the uniform kernel, and their items are closed or moved to the ledger.*

## 3. Changes made

### 3.1 `ps*` (S49(a))

**Evidence.**
- Since S47 the premises of (PS-fac), (OP-ps) and (PS-fac_V) are top-only `ps`. (OP-ps_S′) has no ps* branch, because it is unsound.
- No rule of the kernel has ps* as a premise.
- ps* is "hd 0, or ps and both boundaries ps*". That is a recursive conjunction of `ps` judgments on a term and its boundary terms.
- C1″, cited in §3.7 as forcing ps*, forces strongness to be read on every boundary. A conjunction of `ps` marks says exactly that.
- The declaration form `(x : A)^{ps*}` also asserted marks on the earlier boundary terms of A, which a declaration cannot do. It amounts to marking x and the boundary variables `ps`.

**Options.**
- *A: keep ps* as a judgment.* It costs a second judgment and a declaration form whose meaning involves earlier terms, and it gains nothing derivable.
- *B: make it a definition (adopted).* Every inv and ps judgment is unchanged. "Pseudo in P's sense" is still expressible.
- *C: drop `ps` and keep only ps*.* This is less general. A pseudo modification between lax transformations could not be declared, and its naturality cells would lose invertibility (S47).

**Agda** (type-checked locally, Agda 2.6.3, `--safe`), `Gray/MarksNoPsStar.agda`:
- `forget-judge`: for every fuel, marks, context and term, `judge` with its ps* component dropped equals `judge₀`, the rule set with no ps* component.
- `inv-same`, `ps-same`: hence every inv and ps judgment is unchanged.
- `pss-def`, `pss-is-psStar`: the encoded ps* equals a predicate defined from `judge₀`'s ps alone.
- The uniform rules (`Uniform/MarksRepaired`) never read the ps* field.
- Independent honesty review: PASS WITH FIXES. All three fixes were comment wording and have been applied.

**Spec.** §3.2 (the judgment list and declarations, plus the new definition paragraph), §3.4, §3.6, §3.7, §3.9, Q3.2 (now a surface question about a `pseudo` abbreviation), README.

### 3.2 Free-object heads (S49(c))

- S23 is closed: ⟦Γ⟧ := μ(Δ_Γ), LIFT_n is INIT's level n by Lemma U4.5 (argument level), and the Agda is `Binder/FreeAsInit`.
- The §1.6 table still listed ⟦Γ⟧, η_{Γ,x} and ⟨–⟩ as kernel heads. Listing a primitive and its derivation side by side is exactly the vestigial pattern.
- The rows are replaced by a paragraph: they are notation for INIT terms.
- S26k (separate Agda heads `Binder.FreeObj`, `GenHeads`) is superseded as kernel work. Those modules stay as the record and as examples.
- Removal costs nothing derivable. The INIT fragments that the Agda does not yet cover (S26b: rec_y and uni_y at cell variables) are formalization lag of INIT, already tracked.

### 3.3 The law-set parameter (S49(d))

- S48 left "V + S" in kernel descriptions: "side condition in V + S" (§8.1, §8.6), "Uniform V + S" (§5.0 table), F_{V+S} as the device (§3 preamble, §3.6), "over V + S" (§9 preamble), and the 𝕋 = V + S row of §2.2.
- These are reworded to V, or to the side condition of §2.3.
- Results that really quantify over all four law sets (r2's exactness "in all four settings", K73, Theorem D4) keep their form, since they are about those theories.
- §2.3's own decision procedure still uses V + S(Δ) for the mixed-`ord` device, which is correct.

### 3.4 `trunc n` as a scheme (S49(e))

- `trunc n` had its own formers (fill, ctr) and rules (T-fill, T-inv, T-ctr), outside the scheme mechanism that §3.9 adopted for Inv, Ps and Grpd_k.
- It has a scheme's shape: Trunc_n(C) := ∀ u, v parallel into C of level ≥ n + 1. ∃ f : u → v [Inv]. This is the same ∀-then-∃ nesting as Ps, whose ∀-clause ends in [Inv].
- Read that way:
  - (T-fill) and (T-ctr) are (S-∀) followed by (S-proj);
  - fill and ctr are the projections;
  - (T-inv) is (OBJ-k) through `trunc n ⇒ grpd_{n+1}`.
- Spec §3.9 and §9.1 now say so. Nothing derivable changes, so no Agda work is needed. The Agda of the T-rules (`Trunc/`) is unchanged.

## 4. Open candidates

*Archived 2026-12-22 in [archive/vestigial-review.md](archive/vestigial-review.md): the inventory and the candidates describe the uniform kernel, and their items are closed or moved to the ledger.*

## 5. Kept, and why

- **`iord` and `ord`.** These are the lax / pseudo / strict steps for interchange inside an object. `ord` must act through the side condition (E13).
- **The mixed-`ord` device.** It is a sound workaround until E15(a) gives the exact F_m test (r4).
- **(L-×).** It has the maximal target class (proved), and without it there are no maps out of products.
- **The forced lift.** It is the more general rule by A2 (§2.2).
- **Generator support in V and basis support in 𝔉.** Each is forced in its row (§2.2).
- **DES with two inverses.** This is ICaTT's form, the Inv scheme.
- **Two-tier L.** It is an implemented checker and a point of the generality ordering, not kernel.
- **The h-level clauses per former.** A syntax-directed judgment on object terms needs one clause per former.

## 6. Owners

*Archived 2026-12-22 in [archive/vestigial-review.md](archive/vestigial-review.md): the inventory and the candidates describe the uniform kernel, and their items are closed or moved to the ledger.*

## 7. Unifying the kept list (2026-12-14, ledger S49(h))

Anthony read the §5 "kept" list as the special cases that stand out. This section takes each item as a target for unification, not as a keep-or-remove decision. Since §5 was written, `split` has returned as one canonical mark (S48(c)) and (COH-ord⁺) has been added (E15). This section uses that state.

### 7.1 The two-inverse destructors: collapsed into the Inv scheme

- (DES) is (S-proj) of the Inv scheme. t⁻ˡ, t⁻ʳ, λ_t, ρ_t are the projections onto its ∃-clauses, and `λ_t inv`, `ρ_t inv` are the projections of its clause marks. Spec §3.3 and §1.6 now say so.
- **What resists:** `t⁻ˡ inv`, `t⁻ʳ inv`. They could become clause marks (Inv(t) := ∃ s [Inv], s′ [Inv], l [Inv], r [Inv]), which is coinductively fine and semantically redundant. The cost is that Inv's intro would then ask for inverse data for s and s′, and ICaTT's inv-intro would stop being Inv's generic intro (`Gray/MarkSchemes.inv₁-instance`). So they stay as one closure rule of Inv.
- "Two inverses" is not a special case. Bi-invertibility is the simplest invertibility scheme that is a property: quasi-inverse data is not a property (§9.1's Altenkirch–Scoccola example), and HAdj needs a triangle.

### 7.2 The per-former h-level clauses: partly collapsed

- **One principle (U3):**
  - (T-var) and (O-init) read declared marks;
  - (T-cum) and the entailments are inclusions of locality classes;
  - (T-lim) is one clause for every atom and marking.
  - For the inner atoms, closure under limits needed its own proof (the transfor entry lemma), so "locality class" is not yet one argument for every atom. Whether `iord`, `ord` and `split` are enriched locality classes, which would make (T-lim) a single proof, is open.
- *Update 2026-12-15 (`grpd-locality.md` §5, ledger S51(b), sketch):* (T-hom), (T-hom⁻) and the ⊤ half of (T-unit) are the finitary introduction rules of the locality reading, justified by one argument (corrected: they stay rules, since ∀-clauses have no intro). The exceptions of (T-hom⁻) are exactly the levels whose generators are not suspensions. Right-residual (T-exp) needs the use rules widened to every gap (proposal).
- **Resists, with reason:** (T-unit), (T-hom), (T-hom⁻), (T-init), (O-colim), (O-pd), (O-init-g). Each is a theorem about one class, with the same status as Inv's closure rules in §3.9. No general colimit or INIT clause exists: truncation is not closed under colimits (the circle is a colimit of points), and (T-init) with cell variables is undecidable (Adian–Rabin, §9.1). (O-colim) for `grpd_k` is coreflectivity of Cat_{k−1}, but `grpd_k` is the only coreflective atom, so a "coreflective atoms" clause would have one instance.
- Spec §9.1 now sorts the clauses into these kinds.

### 7.3 `iord`, `split`, `ord`: already one family; the menu resists

*Archived 2026-12-22 in [archive/vestigial-review.md](archive/vestigial-review.md): it is about uniform L, which the kernel does not use (it is two-tier).*

### 7.4 The forced lift: collapsed into the side condition

*Archived 2026-12-22 in [archive/vestigial-review.md](archive/vestigial-review.md): it is about uniform L, which the kernel does not use (it is two-tier).*

### 7.5 The mixed-`ord` device: one rule, approximated

*Archived 2026-12-22 in [archive/vestigial-review.md](archive/vestigial-review.md): it is about uniform L, which the kernel does not use (it is two-tier).*

### 7.6 (L-×): the locality reading of `grpd_2`; not a limit instance

- By soundness and maximality, `B grpd_2` holds exactly when B is local for every κ_{A,W} : A ⊗ W → A × W. So L-× is the U3 reading of `grpd_2`, used as a row.
- **It resists being an instance of limits.** It is about maps *out of* a product, and the graded and filtered countermodels (§9.6) prove it is not derivable from the other rules.
- A general "row along the generating maps of a locality mark" schema would have this as its only instance, so it would add a rule class without removing one.
- Spec §9.6 now says what L-× is.

### 7.7 Summary

| Item | Outcome |
|---|---|
| Two-inverse destructors | collapsed: (DES) = Inv's (S-proj); `t⁻ˡ inv` stays one closure rule |
| h-level clauses | partly collapsed: entailments, (T-lim), (O-init) are one principle; the colimit, INIT and hom clauses resist (per-class theorems) |
| `iord` / `split` / `ord` | already one family (U1/U2); the finite menu resists (undecidable admissibility) |
| Forced lift | collapsed: one side condition for every row (Agda); "simple" resists (loops) |
| Mixed-`ord` device | one rule, approximated; resists until E15(a) |
| (L-×) | the locality reading of `grpd_2`; not a limit instance (proved non-derivable) |

## 8. Are the object marks locality classes? (ledger S49(h), the locality question; 2026-12-14)

§7.2 left open whether `iord`, `ord` and `split` are locality classes in the strong (enriched) sense, which would make (T-lim) one proof for every atom. The answer splits into three parts. The strong sense is not the right notion over the kernel's model class. A weaker uniform notion does cover `trunc n`, `grpd_k`, `ord` and `iord`. `split` provably cannot be brought under it while keeping `ord` ⇒ `split`.

### 8.1 The strong sense needs transport, which V lacks

Enriched locality means: C is local for a class J of maps when 𝒦(j, C) : 𝒦(B, C) → 𝒦(A, C) is an isomorphism of hom structures for every j : A → B in J. Closure under genuine lax limits then follows in one line, *provided* the cone construction is natural in the apex: precomposition with j must commute with forming the cone entries, which are postwhiskerings and the cut-0 principals E(–, λ_α) (`archive/object-marks.md` §10, the all-shapes answer, §1). That is an exterior transport law for the principals.
- V does not have it. Exterior transport already fails for the inner naturality head N_L (degree 5) and for the outer join h (degree 4) (`archive/conjectures/answered/free-model-invertibility-r3-2026-12-14.md`, Q4 and C.1). Above degree 4 the only top-word equations of V are subdivisions and transports of the *unary* cut-0 heads; higher principals are rigid ([P] §§2, 4, as quoted there).
- So in a general V-algebra, 𝒦(–, C) is not a functor into V-algebras, and "C is local" in the strong sense is not a usable notion for the inner marks. This is the semantic content of (PW)'s failure (`unified-engine.md` §4, U3.2). In V^tr-algebras (exterior transport on both sides for every head; admissible by the r4 answer, Q3) the bare and contextual readings coincide, and `ord`, `iord` are locality classes (U3.2, sketch). The kernel's model class is every admissible theory, so this does not reach the kernel (`archive/object-marks.md` §9.4′).
- `trunc n` and `grpd_k` are locality classes in the reading of spec §9.1 (mapping objects, J_m between finite computads; U3.1). Their (T-lim) is the locality argument.

### 8.2 The uniform notion: entry-stable conditions

What Proposition 9.3 and the all-shapes answer (Q1, Part A) actually use is weaker than locality and needs no transport.

**Definition.** A *contextual condition* is a family Z = (Z_Γ) indexed by pasting diagrams Γ, with Z_Γ a set of cells of F_V(Γ) of positive hom degree in homs (aᵢ, aₙ) into the last object. It is **entry-stable** if it is closed under the two cone-entry operations:
- postwhiskering by a new final 1-generator q : aₙ → aₙ₊₁ (Γ ↦ Γ ∨ [1]);
- the cut-0 principal E(–, λ) against a new generator λ of any dimension landing in a new last object.
The *kill* mark of Z holds at C if every algebra map φ : F_V(Γ) → 𝒦 with φ(aₙ) = C sends Z_Γ to identities. The *invert* mark is the same with "strictly invertible" in place of "identity" (the saturated reading: operands not in the image of φ are allowed, as in the all-shapes answer, §1).

**Proposition 8.2 [proved at the level of the all-shapes answer A.5].** For every entry-stable Z, the kill mark and the invert mark of Z are closed under genuine lax limits over every finite computad, with any marking.

*Proof.* This is A.5 with Z in place of the Gray-null cells. Let L be a genuine lax limit of D and c ∈ Z_Γ with φ(aₙ) = L. Under 𝒦(X, L) ≅ Cone_J(X, D), the entries of φ(c) are φ′ of the postwhiskering q ▷ c (at a vertex) and of E(c, λ_α) (at a generator α), for the extension φ′ of φ that sends the new generators to the legs and the cone cells. Entry-stability puts these in Z at a diagram whose last object goes to D_v, so the vertex mark makes them identities (respectively strictly invertible). The transfor entry lemma (A.1–A.4: a transfor whose generating entries are identities, respectively strictly invertible, is an identity, respectively strictly invertible, in positive hom degree) gives the same for φ(c). ∎

**Instances, in the strict models of chapter 3:**

| Atom | Type | Z_Γ | Why entry-stable |
|---|---|---|---|
| `trunc n` | kill | cells of hom degree ≥ n + 1 | entries do not lower hom degree (a k-generator's entry has degree n + k) |
| `grpd_k` | invert | cells of hom degree ≥ k | the same |
| `ord` | kill | contextual cells with identity Gray image | postwhiskerings and principals are tensor atoms, so a Gray-null input gives a Gray-null output (all-shapes answer, §1) |
| `iord` | invert | the same | the same |

So for these four atoms, (T-lim) is one proof, the transfor entry lemma, plus a one-line stability check per atom. This is the uniform statement §7.2 asked for, with "entry-stable" in place of "enriched-local".

### 8.3 `split` cannot be entry-stable while `ord` ⇒ `split`

*Archived 2026-12-22 in [archive/vestigial-review.md](archive/vestigial-review.md): it is about uniform L, which the kernel does not use (it is two-tier).*

### 8.4 What stays open: a local limit-closed reading of `split`

*Archived 2026-12-22 in [archive/vestigial-review.md](archive/vestigial-review.md): it is about uniform L, which the kernel does not use (it is two-tier).*

### 8.5 Outcome for §7.2

- (T-lim) for `trunc n`, `grpd_k`, `ord`, `iord`: one proof (Proposition 8.2). Spec §9.1 is corrected: the uniform principle for the inner atoms is entry-stability, not locality, which V does not support.
- (T-lim) for `split`: provably not that proof under `ord` ⇒ `split` (Proposition 8.3). It stays a separate argument: the P-argument at the time, now ParObsSplit's skeleton-wise entry induction with a parallelism premise (local-marks-lax-limits answer, Part C).
- A local limit-closed reading of `split`: found (ParObsSplit, §8.4) and adopted by the split-marks thread (`archive/object-marks.md` §10, fifth decision).
- No kernel rule changes, so standard 9 asks for no new Agda work. `Uniform/ObjectMarks.agda` keeps `lim-innId`, `lim-innInv` and `lim-spl` as per-former assumption fields. Factoring the first two (and the strict `trunc`/`grpd` fields) through one entry-lemma field would need a transfor model in Agda, which does not exist yet.

## 9. L-× as one member of a family (ledger S49(i); 2026-12-14)

Anthony asked why L-× is product-specific: if maps out of a product need this rule, why is it not one member of a family of rules for maps out of other limit constructions? This section finds the general statement, sorts its members, and generalizes L-× where the evidence allows.

### 9.1 The general statement

`B grpd_k` means B ∈ Cat_{k−1} (spec §3.2 semantics), and Cat_{k−1} ⊂ Cat_ω is reflective with reflector τ_{k−1}. So:

> **(Loc-k)** For every map c : X → Y with τ_{k−1}(c) an equivalence and every B with `B grpd_k`, precomposition c* : Map(Y, B) → Map(X, B) is an equivalence.

This is the U3 reading of `grpd_k` (its locality class is exactly the τ_{k−1}-equivalences), and it is sound by reflectivity alone. L-× is its instance at k = 2 and c = κ_{A,W} : A ⊗ W → A × W, because τ₁ is strong monoidal for the Gray tensor and preserves finite products, so τ₁(κ) is an equivalence (Campion Thm 3.14 / Cor. 3.15; Goldthorpe Lemma 3.0.3; the verified answer `gray-cartesian-local-targets-2026-11-21.md`).

A kernel rule needs a *syntactic* family of comparisons. The candidates are the comparisons from a lax construction to its stricter counterpart.

### 9.2 The members, sorted

| Comparison c | τ_{k−1}(c) an equivalence? | In the kernel |
|---|---|---|
| lax colimit → colimit with more generators marked (any marking M ⊆ M′) | yes, for k ≤ the least dimension of the generators in M′ \ M | **derived**: a cocone into a `grpd_k` object has its cells of hom-dimension ≥ k invertible by (OBJ-k), so it is already a cocone for M′, and the colimit's universal property gives the map |
| INIT with an X marked `grpd_k` | yes | **derived**: (O-init) and INIT's universal property |
| ⊤ (the empty product): (L, ⊤, R ▸ Z) ≃ (L, R ▸ Z) | yes, for every B (an equivalence outright) | the unit row (weakening) |
| binary product: κ_{A,W} : A ⊗ W → A × W | yes for k ≤ 2; no for k ≥ 3 (D¹ ⊗ D¹ is the lax square in Cat₂) | **L-×**; not derivable (graded and filtered countermodels, §7.6) |
| lax or pseudo limit → stricter limit, or the reverse (maps out of a limit) | **no, not even for k = 1** | not a rule (countermodel below) |
| lax cotensor C^W → strict cotensor | no in general | not a rule; the kernel has no syntax for maps out of a cotensor |

*Countermodel for the limit row.* Take the cospan pt →⁰ D¹ ←¹ pt in Cat_ω, where D¹ = {0 → 1}. A lax cone needs cells 0 ⇒ q_c and 1 ⇒ q_c, so q_c is constantly 1, and the lax limit is pt. A pseudo cone needs 0 ≅ q_c ≅ 1, so the pseudo (and strict) limit is ∅. The comparison ∅ → pt is not inverted by τ₀: Map(pt, Bool) has two points and Map(∅, Bool) one. So no target class containing the sets is local for comparisons between limits of different laxness. The oplax orientation fails the same way, with 0 and 1 swapped.

**Why the product is special.** Two things have to hold at once. (i) τ_{k−1} has to invert the comparison. For colimits it always does, because τ is a left adjoint; for general limits it does not (the cospan). (ii) The lax side has to have *syntactic maps out*, so the rule says something. For colimits the universal property already supplies maps out, so those members are derived and need no rule. Among limits, only the products have a lax counterpart with known maps out: the Gray tensor, whose maps out are chapter 8's multimaps. So the binary product is the only member that is both sound and new. This is the reason, not an accident of how the rule was found.

### 9.3 A second premise for the same row: a groupoid factor

Read L-× as "κ_{A,W} is local at B". Then the premise on B is one sufficient condition, not the only one:

**Proposition 9.3 [proved].** In Cat_ω (Campion's inductive or coinductively complete model), κ_{A,W} is an equivalence whenever A or W is an ∞-groupoid. Hence (A × W, S ▸ B) ≃ (A, W, S ▸ B) for every B, when `A grpd_1` or `W grpd_1`.

*Proof.* The inclusion of ∞-groupoids S ⊂ Cat_ω is left adjoint to the core functor, so it preserves colimits, and every space is the colimit of the constant diagram at pt indexed by itself: A ≃ colim_A pt. – ⊗ W preserves colimits (⊗ is closed on both sides), and so does – × W (Cat_ω is cartesian closed). κ is natural, and κ_{pt,W} is the unitor W ≃ W (the unit of ⊗ is terminal). So κ_{A,W} ≃ colim_A κ_{pt,W} is an equivalence. The case W ∈ S is the mirror case, using the other closure. For a time slot S = ⟦Dᵏ⟧, apply the same argument to – ⊗ Dᵏ, which also preserves colimits. ∎

- *Not derivable from the kernel.* In the filtered model 𝒬 of `ordinary-math.md` Theorem 6.4(b), A = W = y(1) are pointwise discrete, so `grpd_1`, but A ⊗ W = y(2) and A × W = y(1). The identity of y(2) is a multimap (A, W ▸ y(2)), and there is no map y(1) → y(2). The kernel holds in 𝒬 (sketch level), so the source premise is new content.
- *Consequence.* With it, F8 is derived for every A with `A grpd_1` and **every** B: [A, B] := A\B is the cartesian exponential (Agda below). For example ℕ\B is the cartesian exponential B^ℕ (maps W → ℕ\B are maps ℕ × W → B) for an arbitrary B, a category or an (∞, 2)-category included, where the target premise covers only (∞, 1)-categories. Distributivity Bool × W ≃ W ⊔ W for every W follows, since ⊗ preserves colimits.
- *Not a separate rule.* L-× keeps one row with the premise "B grpd_2, or A grpd_1, or W grpd_1". The premise is still syntax-directed (chapter 3), so decidability is unchanged.

### 9.4 Most general form, and what is open

- The target premise is maximal: if κ_{A,W}* is an equivalence into B for all A, W, then `B grpd_2` (proved, spec §9.6).
- **(S49(i)(1)) closed 2026-12-15:** the source premise is maximal. A is an ∞-groupoid iff κ_{A,I} : A ⊗ I → A × I is an equivalence, where I is the interval (gray-cartesian-locality-classes answer, Theorem 1.2). So `A grpd_1` is exactly the class of sources for which the row holds at every target.
- **Open (S49(i)(2)):** whether the source premise is derivable from the kernel *with* the target-premise L-×. 𝒬 refutes both, so it does not separate them. An in-house attempt (2026-12-15) also fails to separate them: 𝒬 with the marks read as "a constant sequence, pointwise marked". There the target premise reduces to Cat_ω through colim, which is strong monoidal for Day convolution and commutes with finite products, but the source premise also holds, since const a ⊗ W = a ⊗ W_m. Either answer leaves the rule sound. It decides only whether the source premise is redundant. Low priority; owner this thread.
- **Open (S49(i)(3)), the general question:** the exact class of triples (A, W, B) with B κ_{A,W}-local, and more generally, for which lax-to-strict comparisons c of finite limit constructions τ_{k−1}(c) is an equivalence, and with which k. This is one question, and it is posed generally in `conjectures/answered/gray-cartesian-locality-classes-2026-12-15.md`. *Answered 2026-12-15, verified, complete* (`conjectures/answered/gray-cartesian-locality-classes-2026-12-15.md`): exact marking criterion for every triple; A is a space iff A ⊗ I → A × I is an equivalence; locality for A ∈ Cat_j, W ∈ Cat_ℓ depends only on c_{j+ℓ}B; for (∞,1)-factors, B is local iff A ⊗ W → c₂B inverts the interchange 2-cells; marked-limit locality is decided by two weight diagrams; pullbacks have no Gray counterpart and τ₁ preserves pullbacks over C iff C ∈ Cat_1.

- **Further generalization: adopted 2026-12-15** (§9.6 below).

### 9.5 Changes

- Spec §9.6: L-× takes the premise "B grpd_2, or A grpd_1, or W grpd_1"; a paragraph places it in the family of §9.2; the semantics gains Proposition 9.3.
- **Agda** `Gray/Biclosed/FunSetsLoc.agda`: the row with a general premise `Loc A W B` (`ContrLoc`); FunSets' row is the instance `Loc A W B := isSet B` (`contr⇒loc`); F8 derived for every pair with `∀ W → Loc A W B` (`ExpLoc`: `ev`, `lam`, `β`, `η`, `uni`); the three premises as fields of `LxRow`, with `exp-tgt` (every A, a `grpd_2` target) and `exp-src` (a `grpd_1` source, every target). Type-checked locally (Agda 2.6.3). 1-truncated, like FunSets; the soundness of the premises is semantic and is not proved in Agda; the countermodels are not encoded.

### 9.6 The graded row (adopted 2026-12-15)

The coordinator pointed out that "no use is known" is not a reason to specialize (standard 4). So the two-sided bound of Theorem 1.3 is adopted.

- **The atom.** `C linv_p` (p ≥ 1): every cell of C of dimension d, 1 ≤ d < p, is invertible. It is read on C's own cells. On every hom 𝒦(X, C) it would be false in general, because an n-cell of a lax hom has components of dimension above n. It cannot be derived from existing atoms: `grpd_k` constrains the cells *above* k, and `grpd_1` (all cells) is linv_∞.
- **Its rules.**
  - Declarations.
  - grpd_1 ⇒ linv_p, and linv_p ⇒ linv_p′ for p′ ≤ p.
  - On formers it is read through grpd_1. A limit, colimit, hom or INIT object is linv_p when it is grpd_1.
  - Sharper clauses, sound on paper but not in the decision procedure:
    - limits with a dimension shift: vertices linv_{p+d} ⇒ the limit is linv_p, for an indexing computad of dimension d, because an n-cell of the limit is invertible iff its entries, of dimensions n to n + d, are;
    - Hom_C linv_p from C linv_{p+1};
    - colimits and INIT. The linv_p objects are coreflective: keep the invertible cells below p and every cell above, which gives a right adjoint to the inclusion. So the class is closed under colimits.
  - **One paper obligation is in the decision procedure.** (O-init) gives μΔ the marks declared on X, linv_p included (Agda `mu-decl`). Its soundness is INIT's soundness when X ranges over the coreflective class: the class is closed under colimits, so the Adámek tower of the construction stays inside it. With the coreflector, the initial algebra among models whose X is linv_p is the ambient initial algebra of the restricted functor. That is argued here at sketch level and has not been checked independently.
  - The conjunctive entailment linv_p ∧ grpd_p ⇒ grpd_1 is sound, but it has no place in the unary entailment table, so it is omitted.
- **The row.** L-× reads "A linv_p, W linv_q, B grpd_{p+q}" with p, q ∈ {1, …, ∞}, where linv_1 and grpd_∞ are no condition and linv_∞ = grpd_1.
  - (1, 1) is the original premise. (∞, q) and (p, ∞) are the source premises (Theorem 1.2, Proposition 9.3).
  - The finite cases are Theorem 1.3, which is sharp.
  - The time slot works because B/Dᵏ stays in Cat_{p+q−1}.
  - The side condition stays decidable: try the largest derivable p and q.
- **What it does not cover.** Theorem 1.4 (upper bounds on A and W make locality depend on the core c_{j+ℓ}B) and Theorem 1.5 (the exact criterion for (∞, 1)-factors: interchange 2-cells inverted in c₂B) are not mark conditions on B alone. They would need a premise on the core of B or on maps out of A ⊗ W. They are not adopted, because no rule class of the kernel reads such premises. That is a concrete obstruction of form: these conditions are not atoms of the mark judgment.
- **Agda.**
  - `Uniform/ObjectMarks.agda`: the atom `linv l`, its entailments (`ent-refl`, `ent-trans`), the former queries (`limQ`, new, plus the `homQ`, `glevel` and `tlevel` cases), `md-up`, `md-subst`, `ent-sound` and `sound`. New Base fields `LowInv`, `inv⇒low`, `low-mono`; no new Formers field. Examples `G-linv`, `ℕ-linv`, `V-linv2`, `V-linv4`, `V-grpd₁`, `limGℕ-linv`, `limV-linv`.
  - `Gray/Biclosed/FunSetsLoc.agda`: `LxGraded` with the single field `loc`. `graded⇒row` derives the three earlier premises as the instances (1, 1), (∞, 1) and (1, ∞). `exp-graded` gives F8 at a linv_p source and a grpd_{p+1} target.
  - Both type-checked locally (Agda 2.6.3). Independent honesty review: PASS WITH FIXES (comment, notes and spec wording); the fixes are applied.

## 10. The inv mode at time slots, and (OBJ-k)/(T-fill) in every gap (S49(f), fourth item; S51(b)(2); 2026-12-15)

§4.2 listed chapter 8's inv mode ("an extra slot in the rightmost gap") as a possible second invertibility mechanism. The thread "Derive L-× by defining grpd_k as local" found (`grpd-locality.md` §5.3) that the right residual B/A has no h-level clause, stated or derived. Both are settled together.

- **The inv mode is a definition.** A cell (Z, ⟦Dᵐ⟧, Z′ ▸ C) is `inv` iff its full currying (⟦Dᵐ⟧ ▸ Z\(C/Z′)), through the left and right rows, has chapter 3's `inv`. Z\(C/Z′) ≅ (Z\C)/Z′, so the order of currying does not matter. In the rightmost gap (Z′ empty) this is the earlier reading. So there is one invertibility mechanism, chapter 3's `inv`, read through the rows. The mirror of chapter 8 sends the definition to itself.
- **(OBJ-k) and (T-fill) read slots in every gap.** This widens the scope of two existing rules and adds no new rule. It is sound because Cat_{k−1} and the n-truncated objects are closed under C ↦ C/Z′. For `grpd_k`, τ_{k−1}(X ⊗ Z′) ≃ τX ⊗ τZ′ (Campion Thm 3.14). For `trunc n`, Map(X, C/Z′) ≃ Map(τ_n(X ⊗ Z′), C). The soundness argument was independently checked by the grpd-locality thread on 2026-12-15.
- **What it derives.** Every use of `grpd_k` and `trunc n` at B/A, given the mark at B. A cell into B/A is, by the right row, a cell into B with the slot in the same gap, and the widened rule applies there. The conclusion moves back to B/A by the inv-mode definition (for `inv`) or, for fillers, because the right row is a bijection on cells and their boundaries. The left residual was already derived in the same sense. With the widening, the two residuals are mirror images, as the rest of chapter 8 is.
- **What it does not derive (correction, 2026-12-15, from the grpd-locality thread; cf. PR 842 on T-hom).** The mark judgment `B/A grpd_k` itself. `grpd_k` and `trunc n` are ∀-clause marks with no intro (spec §3.9, (S-∀)), so a use rule cannot conclude them. Where a rule takes the mark as a premise (the L-× row, (T-lim), substitution into a marked variable), (T-exp) for both residuals stays as a closure certificate in spec §9.6. Its soundness is the closure argument above. So the widening makes left and right symmetric and derives all uses, but removes no listed rule.
- **The graded L-× row** does not depend on this. Its time-slot case is a primitive row whose soundness is semantic (B/Dᵏ ∈ Cat_{p+q−1}).
- **Agda** `Gray/Biclosed/ExpRight.agda`: over an abstract slot-cell typing, with the inv mode read through the right row and the widened use rule as hypotheses, `exp-right` derives the use rule at C // A at every gap (not the mark). Type-checked locally; independent honesty review 2026-12-15: pass with wording fixes, applied. The gap index is uninterpreted in the Agda (the widened rule quantifies over all gaps), so the file checks the currying step, not the role of the widening. That the rightmost-gap rule alone does not derive it is not shown (no countermodel is encoded).
- **S49(f) after this.** The fourth item is closed. Open: GB-pt, the unit row at ⟦D⁰⟧ and GB-probe, which need the equivalence-precomposition lemma and the INIT construction (§4.2).

