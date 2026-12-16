# Independent check of `chapter8-brep.md` §2–§4 (ledger S40(d), S49(f))

*Thread "Check chapter 8 as BREP instances", 2026-12-16. This reviewer did not write the note. Read against spec ch. 8, §9.2, §9.3, ch. 7 §7.2, and `unified-engine.md` Lemmas U4.5 and U4.6. The Agda fragment's honesty review was done by the author thread and is not repeated here. Version checked: `notes/chapter8-brep.md` as merged in PR #933.*

## Verdict

| Claim | Verdict |
|---|---|
| Theorem N (§2) | **The proof fails at step 1. The statement is probably true, and a repair is proposed (§1 below).** Set is not a model of the kernel, because DESC fails in Set. Spec §9.2 says so itself: "In Set, gluing along a non-identity automorphism fails (ΩS¹ ≄ ℤ there)". The size argument should be run in ∞-groupoids S, with "countable homotopy type" as the bound. Until that is done, the status is argument level, not proved. A scope amendment is also needed. |
| S1′ and Lemma R (§3) | **Passes at argument level, with four amendments (§2 below).** One amendment is needed for correctness: the variance condition on multimap entries of a cone target. The derivability status of the higher cuts drops to BREP's own higher-level status (S52(b)). |
| Lemma EP (§4.1) | **Passes with one amendment.** The boundary of ε needs the triangle coherence of (θ, θ′). |
| Prop. U (§4.2) | **Passes**, given Lemma EP. |
| Prop. P (§4.3) | **Does not pass as a derivation of GB-probe.** Step 3 is the probe-pair row at disk pairs in another form. Lemma U4.5 supplies that identification only in the strict Gray model. Prop. P reduces GB-probe for all (Δ, Θ) to GB-probe at disk pairs (Dᵐ, Dⁿ), which is still a real simplification. Step 4 depends on the choice of L. |

So the S49(f) change can go into the spec in part: tt and the unit row at ⊤ replace GB-pt and the unit row at ⟦D⁰⟧. GB-probe stays, at disk pairs only, unless the base case is repaired. S1′ can be adopted once the amendments of §2 are in. Under S1′ the claim "no corollas left" becomes "one coincidence axiom per disk pair left, unless the base case is repaired" (§3 below).

---

## 1. Theorem N

### 1.1 Step 1 is false: Set is not a model of DESC

Step 1 says "DESC holds in Set, a topos". It does not. A 1-topos does not have descent along all colimits. The note itself depends on the fact that kills this step: spec §9.2, *Status*: "INIT holds in every locally presentable cartesian closed category with discrete homs. In Set, gluing along a non-identity automorphism fails (ΩS¹ ≄ ℤ there)". `CaTTExp.Descent.InitNotDesc` is the Agda shadow of that fact.

Explicitly: take S¹ as the pseudo colimit of ⊤ ⇉ ⊤ (μ = all). Every map in Set is cocartesian (Lemma G0). A descent datum is a set F with an automorphism φ. DESC₀ asks for a set G over S¹ = ⊤ with an isomorphism of descent data (G, id) ≅ (F, φ). For F = Bool and φ = swap, no such G exists. So no model of DESC is 0-truncated, and the same argument with a nontrivial natural automorphism of the identity rules out groupoids. Theorem N's "in some model of the kernel" needs a model with DESC, hence a non-truncated one.

### 1.2 Repair: run the argument in ∞-groupoids

Take the model 𝒮 of ∞-groupoids, an (∞,1)-category read as an ω-category whose cells above dimension 1 are invertible. Chapter 8 is read in 𝒮 in the same way as in Set: ⊗ is ×, both residuals are the mapping space, ⟦Θ⟧ is contractible (its cells are invertible, so the free object is the free ∞-groupoid on a contractible computad), and a multimap (B, ⟦Dᵏ⟧ ▸ C) with fixed ends is a path between them. Then:
- DESC holds: 𝒮 is an ∞-topos, every map into a groupoid is cocartesian, and DESC-tr is the classification of n-truncated families by an (n+1)-type.
- INIT holds: 𝒮 is presentable, and the positivity conditions give an accessible forgetful functor that creates limits.
- A1, C1′ and every gap mark hold, because every cell is invertible.
- L: 𝒮 is a weak model in which all directed cells are invertible. Under either form of L this needs only soundness in a weak model, and the E11 comparison covers that (`semantics-gaps.md`; Mod(𝕋_L)[W_L⁻¹] ≃ 𝒪 contains the (∞,1)-categories). The object-mark clauses need a line each: `trunc n`, `grpd_k`, `iord` hold as read, and `ord` is only derived from `trunc n` with n ≤ 1, where it holds.

**Size bound in 𝒮.** Replace "size ≤ κ" with "countable homotopy type": countably many components and countable homotopy groups at every base point, that is, ℵ₁-compact in 𝒮 [recall: HTT §5.4.1]. This class is closed under finite limits (long exact sequences), countable colimits, truncation, and the initial models of finitary positive contexts (an ω-indexed colimit of finite limits and colimits). DESC's glue is a family with countable fibres over a countable base, so its total space is countable. ⟦Θ⟧ is contractible. ℕ and Bool are discrete and countable. Map(ℕ, Bool) has 2^ℵ₀ components, so step 3 goes through as before.

The Agda fragment `NoUnaryResidual` stays a correct shadow: it treats the 0-truncated objects built from 0, 1, +, × and polynomial initial algebras, and those are the same in Set and in 𝒮. Its comment should say that the model is 𝒮 and that the fragment is the 0-truncated part.

**Status after the repair:** argument level. The rule-by-rule soundness of 𝒮 is one line per rule, as in the note's step 1, but those lines should be written out, because this is a model outside Cat_ω, and chapter 9's soundness claims cover only Cat_ω (spec §9.0, *Model scope*; ledger S59(b)).

### 1.3 Scope of "no unary representability statement"

Theorem N excludes BREP instances, whose cone target is a cone with apex W. It does not exclude a unary representability statement with W in a source next to a fixed object. One example is the old exponential rule (exp), "maps W → [A, C] ≃ maps A × W → C". That rule is a unary representability primitive for A\ᵐC, and it was a kernel rule before F8 was derived (spec §9.6). For the lax residual, the analogue needs ⊗ in the unary judgment, whose own universal property is again two-argument. So:
- §0 item 1 must keep its parenthetical: the impossibility is for cone-shaped representability. The sentence "no unary representability statement … can define one" is too strong without it.
- §5's list of options should include **S2″**: unary rules with W under × or a primitive ⊗ beside a fixed object. For A\ᵐC this is (exp), which is known to work. For A\C it needs a primitive ⊗ whose universal property is stated through \, which is S2′'s question in another form.

The conclusion "some primitive with a two-argument universal property is necessary" is correct as stated.

---

## 2. S1′ and Lemma R

The idea is sound. A tensor is a universal multimap out of a list, and a residual is an object representing multimaps with one fixed input (Hermida). The semantic reading is right: a family of cone-target data natural over all models is its value at the initial model, because the category of models has an initial object. That argument works for any covariant cone target, not only for cones. Four amendments are needed.

**(M1) Variance of cone-target multimap entries (needed for correctness).** (E2) states the positivity conditions for multimap entries of the *bound* context, but not for multimap entries of a *cone target*. If X occurs in a source of a cone-target entry, e.g. ∀Δ.(e : (X, Φ ▸ C)), the functor on models is contravariant. Its limit over models is the value at a terminal model, not at the initial one, so BREP's reading "evaluated at the initial model" is wrong there, and Λ/β/η are unsound in general. The rule must say:
- in a cone-target entry, X (each Xᵢ) occurs only in the output, under the target condition, and the sources are X-free apart from the apex block;
- the apex block Φ occurs exactly once in each entry, as one consecutive block of inputs, and never in an output;
- Φ may be empty. Lemma R needs Φ = () for the unit row at nonempty L, R: ( ▸ L\(Z/R)) ≃ (L, R ▸ Z).

**(M2) Gap marks in Δ.** (×-out) in Lemma R step 1 uses μ(X, m : (A, W ▸ X) with mix(A|W)). §9.3's positivity admits only `⋆^{≤n}` and `inv` as marks in Δ. (E2) should also admit gap marks on multimap entries of Δ, with BREP-mark carrying them to the generic model. Soundness is direct: by C1′ the models are the models of μ(X, m : A × W → X), an ordinary context.

**(M3) Lemma R step 3 skips the relative factorization.** The note says that "(E1) allows apex lists with time slots, so a time slot stays in its gap". That holds when the slot sits after the row's input. A slot in a gap to the left of the input, or between L and the input, is curried into the *target* (as D\(…)), not into the apex. The (GB-dcut) goal then becomes a level-0 factorization through INIT into a residual with **prescribed faces** u^±. To get it, factor to d₀ = rec(b), connect d₀'s faces to u^± by the n = 1 cut (uniqueness), and correct the boundary with the `glue` collars of §8.3. That is likely fine, and it is the same `glue` composite S1 already uses (stated typing rule, not derived in Agda), but it should be written. Step 2's commutation of r with currying at other slots is BREP's naturality in W, (C1), since the row's vertex is a 0-cell. It is not an interchange, so it does not depend on the form of L.

**(M4) Status and wording.**
- Lemma R at n ≥ 1 is derived from BREP's higher clause and (C1)–(C4). Spec §9.3: Proposition B.1 is proved at level 0, the higher levels are a sketch, and (C1)–(C4) at a general diagram are open (S52(b)). Under S1, the cuts at every n are **proved** sound and exact (Response 2). Under S1′ they are *derived syntax* only to the extent BREP's higher clauses are. Soundness is unchanged. So adopting S1′ ties the derivability of chapter 8's cuts to S52(b). §6 should say this.
- (E1) is not only "a scope restriction lifted" from a limit rule. Residuals are not limits, and their semantic content is Gray closedness, the same fact that the S1 rows assert. The note's soundness paragraph (§3.4) says this correctly, but §3.1's "BREP keeps its rules" undersells it. The unification is at the level of the schema, as in Hermida's representable multicategories.
- A1 changes kind. In the spec it is the identification "the unit is ⊤" (one sort). Under S1′ it is an `inv` clause on the derived map I → lim_ε. §3.5 should list it as a new mark-judgment clause, beside C1′.
- Positivity of (E2) sources: §9.3's source list has "⊗ with fixed objects". An entry (X, X ▸ X), such as a Gray monoid, has X ⊗ X, which is not covered by that wording. It is accessible (⊗ preserves filtered colimits in each variable, so the diagonal preserves sifted colimits), so it can be admitted, but the clause should say so.

With (M1)–(M4), §3.2's instances and Lemma R pass at argument level. Decidability carries over once (M1) is stated, since the cone-target check is then syntactic.

---

## 3. S49(f): Lemma EP, Prop. U, Prop. P

### 3.1 Lemma EP: passes with one amendment

Steps 1 and 2 are right: r′ = r ∘ e′* by associativity of planar substitution, up to a coherence cell, and e* is a pseudo-inverse of e′*, with whiskering preserving inverse data.

Step 3 constructs c′ from e*(c) with the collars u′ ∘ᵢ θ, and then claims a comparison r′(c′) ⊨ b relative to a′. Compute the boundary of the obvious comparison. r′(c′) = r(e′* c′), and e′* c′ is e′* e* c glued with e′*(u′ ∘ᵢ θ). The cell e′* e* c ≅ c is c ∘ᵢ θ′. On the boundary these give two cells u′ ∘ e′ ∘ e ∘ e′ ⇒ u′ ∘ e′, namely u′θe′ and u′e′θ′. The comparison restricts to a′ on the boundary only if θe′ ≅ e′θ′, the triangle identity. Otherwise its boundary is a′ composed with an invertible triangulator loop. There are two ways to fix this:
- first replace θ′ by the adjusted cell built from θ, θ′ and their (DES) inverses (the standard adjointification, available in the kernel), and run step 3 with adjoint data, at each level n using the level-(n−1) coherence; or
- prove once that a restriction with a pseudo-inverse has the relative lifting property at every n (the template form of "a weak equivalence of ω-categories with a weak inverse is an ω-equivalence"), and cite it.

Either way the statement holds. The note's last sentence names the right fact, but the proof as written skips the coherence.

### 3.2 Prop. U: passes

e = ! : ⟦D⁰⟧ → ⊤, e′ = η_x : ⊤ → ⟦D⁰⟧. ! ∘ η_x ≅ 1_⊤ by lim_ε's `uni`. η_x ∘ ! is a model morphism from η to η (its comparison is the `uni` cell at ⊤), so INIT-J2 gives η_x ∘ ! ≅ 1. Both cells are `inv` by the head-mark clause, so S26e (that the Agda signature does not check invertibility) is a formalization gap, not a kernel gap. With v := tt, v′ = η_x ∘ tt = pt, and Lemma EP applies. Time-slot faces at ⟦D⁰⟧ were related to unary maps by a row before and are now related by the derived row, so nothing that used pt is affected.

### 3.3 Prop. P: the base case is the probe-pair row at disks

**The gap.** Step 3 says that a lax j-cell between maps out of ⟦Dᵏ⟧, a multimap (⟦Dᵏ⟧, ⟦Dʲ⟧ ▸ T), is a substitution of the relative cylinder context Dᵏ ⊗ Dʲ, "by INIT's higher clause read through Lemma U4.5". In the kernel this is exactly the probe-pair row at (Dᵏ, Dʲ) composed with INIT on ⟦Dᵏ ⊗ Dʲ⟧. Here is why INIT and the rows do not give it:
- Unroll INIT's higher clause and the rows. A map ⟦Dᵏ⟧ → T/⟦Dʲ⟧ is a Dᵏ-model in T/⟦Dʲ⟧. Its m-dimensional entry is an m-cell between points of T/⟦Dʲ⟧, which by the rows is (⟦Dᵐ⟧, ⟦Dʲ⟧ ▸ T), a multimap with two time slots again. INIT on ⟦Dʲ⟧ swaps the two indices back. The recursion alternates between (m, j) and (j, m) and never reaches a cell of 𝒦(⊤, T) of dimension m + j.
- L supplies one direction, from two-slot data to the cylinder cell (by whiskering with the generic cells and the Gray interchanger). The converse is not supplied.
- Lemma U4.5 step 1 provides the identification by citing AM §A.18 in the strict Gray model ("maps W → [⟦Dⁿ⟧, A] are … maps W ⊗ Dⁿ → A", then Hom_oplax). That is semantic. Read as kernel syntax, "W ⊗ ⟦Dᵐ⟧ ⊗ ⟦Dⁿ⟧ versus the cylinder ⟦Dᵐ ⊗ Dⁿ⟧" is the probe-pair row at (Dᵐ, Dⁿ).
- Elsewhere the kernel uses the probe-pair row for exactly this merge of adjacent slots: sq(t; a, b) in (MIX-intro), spec §8.1; (T-hom) in `grpd-locality.md`; (lhom-Λ) in spec §8.4. Spec §7.2 and §9.3 also read LIFT_n's cylinder premises through Lemma U4.5, so the same point applies to them once GB-probe is removed.

**What Prop. P does establish.** Given p and the probe-pair row at disk pairs (Dᵐ, Dⁿ), steps 1–2 and 4–6 derive them for all pasting shapes (Δ, Θ), at argument level. The note's side benefit survives: the kernel no longer needs the context Δ ⊗ Θ for every pair (D3). Cylinders Dᵐ ⊗ Dⁿ exist through T_n (spec §5.3.2). So the honest form is: **GB-probe at all shapes reduces to GB-probe at disk pairs.**

**Possible repairs** (for the author thread, rule 1):
- (i) Prove the base case syntactically. Show that (⟦Dᵐ⟧, ⟦Dⁿ⟧ ▸ T) ≃ substitutions of Dᵐ ⊗ Dⁿ relative to its boundary, from chapter 6's lax cotensor lim_{(Dⁿ)°} const T, whose transfors Tr_n are cylinder-shaped by construction. The difficulty is identifying chapter 6's cotensor with T/⟦Dⁿ⟧ at all levels, not only at level 0. At level 0 the identification goes through (Θ-diagrams in W\T are cones). At level ≥ 1 the cells of the multimap type (W, ⟦Dⁿ⟧ ▸ T) are again two-slot multimaps.
- (ii) Under S1′, state the disk-pair case as a third coincidence axiom beside A1 and C1′: the comparison ⟦Dᵐ ⊗ Dⁿ⟧ → ⟦Dᵐ⟧ ⊗ ⟦Dⁿ⟧ is `inv`. The comparison itself is given by INIT on ⟦Dᵐ ⊗ Dⁿ⟧ from the L direction above. That should be checked, since it needs L's Gray interchanger of the two generic cells to have the cylinder's boundary. Then p_{Dᵐ,Dⁿ} is derived and the corolla list is empty, as §4.4 wants.

**Step 4 depends on the choice of L.** Boundary correction compares the boundary templates of T_n (the context Δ ⊗ Θ) with those of the iterated cylinders, in the one hom 𝒦(⊤, T).
- Under **uniform L**, with T not `ord`, inner interchange in T is directed. If the two templates differ by an inner interchanger, the correction needs a non-invertible cell, and it fails. The fallback the note names, Conjecture U4.6-L, is stated for two-tier L, and spec §9.0/§9.3 record that relative coherence across objects fails in uniform L (S37(e′)).
- Under **two-tier L**, inner interchange is an equation, and the comparison is EL/FULL, i.e. U4.6-L (open, partially answered).

So if Anthony switches to two-tier L, step 4's fallback becomes an open conjecture rather than unavailable. Under uniform L, step 4 needs the templates to agree up to entry order exactly, which is the note's own open item (§6, last bullet), and it should be marked as required, not as a check.

---

## 4. Dependence on uniform versus two-tier L

- **Prop. P step 4:** sensitive, as in §3.3. Two-tier L helps.
- **Theorem N's repair model 𝒮:** not sensitive. 𝒮 inverts every directed cell, so it is a weak model of either form.
- **Lemma R and Lemma EP:** not sensitive. They use whiskering of invertible cells and BREP's naturality in W, not interchange.
- **§8.7 mirror:** under two-tier L the op mirror is a symmetry. The S1′ instance table is closed under it (\ ↔ /, apex blocks reversed), so nothing changes.

## 5. Open items from this check

All are owned by the author thread "Settle chapter 8's multimap judgment" (`cmsg_018pe2CvdFGDdsWgn8Tjn5gbSznBwBhPGiZ2m5DiMUiLx5`), which owns S40(d)–(f).
1. **S40(g)** Theorem N: rerun steps 1–2 in 𝒮 (or another model of DESC) and restate status as argument level. Add the scope amendment (§1.3) and the S2″ option to §5. Update the Agda module's header comment.
2. **S40(h)** S1′ amendments (M1)–(M4), to go into §3 and into S40(e)'s spec text.
3. **S49(f)′** Prop. P base case: GB-probe at disk pairs. Repair (i) or (ii) of §3.3. Until then, the spec change for S49(f) keeps p_{Dᵐ,Dⁿ} and the probe-pair row at disk pairs, and replaces the rest. Lemma EP's coherence amendment (§3.1) goes into the note.
4. Prop. P step 4 under uniform L: template agreement up to entry order is required, not optional. It is the note's existing last bullet, raised from a check to a dependency.

---

## Addendum: re-check of the repairs (`chapter8-brep.md` §7, PR 943; kernel now two-tier L)

*Same reviewer, 2026-12-16. Scope: §7.1, §7.3 and §7.4, as requested. §7.2 is checked against §2 above only for agreement.*

| Item | Verdict |
|---|---|
| §7.1 Theorem N in 𝒮 | **Passes at argument level**, relative to soundness of two-tier L in weak models with all cells invertible (E11), which the note now states. |
| §7.2 (M1)–(M4) | Agree with §2 above. |
| §7.3 Lemma EP adjointified | **Passes.** |
| §7.4 Prop. P′ | **Level 0 passes. Higher levels do not yet pass: step 2 is circular.** A repair route is given below. GB-probe at disk pairs stays in the kernel until it is written. |

### A.1 Theorem N (§7.1)

The model 𝒮 fixes step 1: DESC holds in an ∞-topos, and INIT holds by presentability. The class of countable homotopy types is closed under the constructions listed. That includes initial models of finitary positive contexts with recursive cell constructors and `⋆^{≤n}` marks, which are still ω-indexed colimits of finite limits and colimits followed by truncation. Several sorts over bases are covered the same way, in a slice over a countable base. The scope statement (cone-shaped representability only) and S2″ are as asked. The Agda header change is right: the codes denote discrete objects, the same in Set and in 𝒮.

### A.2 Lemma EP (§7.3)

Adjointifying first is the standard repair, and every ingredient is available ((DES) inverses, L's coherences in one hom, no interchange across objects). One precision for the text: at level n the triangle is an invertible cell, not an identity. So it enters step 3 as one more collar, adjoined one dimension up, which is what "the same is done one dimension up" should say. With that reading it passes. Prop. U is unaffected.

### A.3 Prop. P′ (§7.4)

**Level 0 passes.** Step 1 reads a single-slot multimap (W, ⟦Dⁿ⟧ ▸ T) as an n-cell of 𝒦(W, T), hence as a cone over const T of shape (Dⁿ)°, hence as a map W → L_n. This uses only spec §8.1's reading of one time slot and L_n's level-0 property. Take **W := ⟦Dᵐ⟧ directly**. Then (⟦Dᵐ⟧, ⟦Dⁿ⟧ ▸ T) ≃ maps ⟦Dᵐ⟧ → L_n at level 0, and steps 3–5 (INIT on ⟦Dᵐ⟧, cells of L_n read by chapter 6's horn form, assembly) turn these into (Dᵐ ⊗ Dⁿ)-diagrams in T, modulo the template step. This avoids the alternation of the original Prop. P, and it is a real advance.

**Step 2 is circular for n ≥ 1.** It builds T/⟦Dⁿ⟧ ≃ L_n from the level-0 maps and "uniqueness (the n = 1 cut of the right row)". The invertible cell θ : (T/⟦Dⁿ⟧ → L_n → T/⟦Dⁿ⟧) ≅ 1 is a cell between maps into T/⟦Dⁿ⟧, i.e. by the right row a two-slot multimap (T/⟦Dⁿ⟧, ⟦D¹⟧, ⟦Dⁿ⟧ ▸ T). Equivalently, the n = 1 cut needs a ball b of type (T/⟦Dⁿ⟧, ⟦Dⁿ⟧ ▸ T), which is (T/⟦Dⁿ⟧, ⟦Dⁿ⟧, ⟦D¹⟧ ▸ T). What is available is L_n's β, an invertible Tr₁ transfor: cylinder-shaped L data in 𝒦(T/⟦Dⁿ⟧, T). Turning cylinder data into a two-slot multimap is the disk-pair claim itself, at (n, 1) or (1, n). So step 2, and with it step 6's higher cut instances and step 3's use of step 2, assume what is being proved. (L_n's own side of the equivalence is fine. The T/⟦Dⁿ⟧ side is the problem.)

**Repair route (suggested).** Drop step 2.
- Level 0 is above, via W := ⟦Dᵐ⟧.
- For a level-k instance, move the trailing time slot into the target with the right row (list apex): (⟦Dᵐ⟧, ⟦Dⁿ⟧, ⟦Dᵏ⟧ ▸ T) ≃ (⟦Dᵐ⟧, ⟦Dⁿ⟧ ▸ T/⟦Dᵏ⟧), and likewise (⟦Dᵐ⊗Dⁿ⟧, ⟦Dᵏ⟧ ▸ T) ≃ (⟦Dᵐ⊗Dⁿ⟧ ▸ T/⟦Dᵏ⟧). Each level-k lifting problem of the disk-pair row then becomes a level-0 problem at target T/⟦Dᵏ⟧, relative to its boundary.
- What has to be written: (a) the **relative** (fixed-boundary) form of the level-0 correspondence, for every target; (b) its compatibility with the face maps T/⟦Dᵏ⟧ → T/⟦Dᵏ⁻¹⟧, so that boundaries match; (c) the ε comparison cells. These come from (a) at the target T/⟦Dᵏ⁺¹⟧, so the argument is coinductive, in the shape of LIFT. Step 1 is then used only for single-slot multimaps, as it should be.

I expect this route to work, but it is not in the note. Until it is, GB-probe at disk pairs stays a kernel rule, or the coincidence scheme of §3.3 (ii) is adopted.

**Step 5 (template agreement / U4.6-L), under two-tier L.** Both contexts live in the one hom 𝒦(⊤, T), and inner interchange is strict there. So the comparison is EL/FULL at Dᵐ ⊗ Dⁿ relative to its boundary, as the note says. The known answers prove EL and FULL on pasting contexts, on finite globular contexts and one-cut strong-Steiner computads (R1), and on the cocone cylinders over single-suspension bases (r2 Part XV). Dᵐ ⊗ Dⁿ is strong Steiner but not globular. Whether it is "one-cut" in R1's sense should be checked first: if it is, the fallback is already proved. Otherwise it is a specific, small instance for the U4.6-L line.

### A.4 Open items after the re-check

All are owned by the author thread "Settle chapter 8's multimap judgment".
- **S49(f)″** Prop. P′ higher levels: write the repair route of A.3 (relative level-0 correspondence, face compatibility, coinductive ε), or adopt the coincidence scheme.
- Prop. P′ step 5: check whether Dᵐ ⊗ Dⁿ is covered by R1's one-cut strong-Steiner class. If not, add it as an instance to the U4.6-L line.
- §7.3 wording: the level-n triangle cell enters as a collar.

---

## Addendum 2: re-check of Prop. P″ (`chapter8-brep.md` §7.7, PR 947)

*Same reviewer, 2026-12-16.*

| Item | Verdict |
|---|---|
| Steps 1–2: the level-0 correspondence of objects, natural in T | **Passes** as a correspondence of objects, in both directions. |
| The claim "Φ_T Ψ_T ≅ 1 at level 0" (step 1) | **Does not pass.** The cell is the same two-slot cell as before. |
| Steps 3–5: higher levels by currying into T/⟦Dᵏ⟧ or ⟦Dᵏ⟧\T, with ε obtained coinductively | **Does not pass.** The regress never constructs ε. |
| One-cut check | **Passes.** Dᵐ ⊗ Dⁿ is one-cut iff min(m, n) ≤ 1. |

**Where the circularity went.** Moving the time slots into the target removes the object equivalence of §7.4 step 2. It does not remove the cell that was circular there. The level-0 lift of the probe-pair row needs, for each b of B = (⟦Dᵐ⟧, ⟦Dⁿ⟧ ▸ T), an **invertible cell Φ Ψ b ≅ b in B**, the ε at n = 0 of (GB-cut). A cell between multimaps of type B is a multimap with one more time slot, (⟦Dᵐ⟧, ⟦Dⁿ⟧, ⟦D¹⟧ ▸ T) or the same with the slot at gap 0. That is how spec §8.1 and the Agda cell types (a gap and a mode) define cells of an operation type. Here is what the chain of step 1 supplies:
- Read both b and Φ Ψ b = Ψb ∘ p as cones with apex ⟦Dᵐ⟧. For Ψb ∘ p this works because postcomposition is whiskering. The chain's β cells then connect the two cones by an invertible Tr₁ transfor, which is L data in 𝒦(⟦Dᵐ⟧, T).
- The time-slot reading turns a single-slot multimap into an L cell. It says nothing about cells *between* single-slot multimaps, which are two-slot multimaps. Turning the Tr₁ transfor into a cell of type (⟦Dᵐ⟧, ⟦Dⁿ⟧, ⟦D¹⟧ ▸ T) is the disk-pair claim at (n, 1).

So "Φ_T Ψ_T ≅ 1 and Ψ_T Φ_T ≅ 1 at level 0" holds as a statement about cones, not as cells in B. The Ψ Φ side, in H, is fine: cells of (⟦Dᵐ⊗Dⁿ⟧ ▸ T) are single-slot multimaps, read by INIT. The Φ Ψ side is not.

**Why step 5 does not supply it.** Step 5 makes the level-k comparison a level-(k+1) goal, curried to level 0 at T/⟦Dᵏ⁺¹⟧. At level 0 the only way to produce an element of B′ = (⟦Dᵐ⟧, ⟦Dⁿ⟧ ▸ T/⟦D¹⟧) with prescribed faces (Φ Ψ b, b) is Φ applied to an element of H′, followed by an ε of exactly the kind being sought. Φ of anything has faces in the image of Φ, and b is not given as such. So step 4 at level k uses the comparison at level k + 1 as a *cell*, which is the opposite of "no level depending on a higher one". A coinductive construction must output each level's cell, deferring only its further coherence or inverse data. This one defers the cell itself at every level, so it constructs nothing.

**What is established.** Together with Prop. P steps 1–2 and 4–6, the probe-pair restriction at all shapes is surjective on objects up to the comparison, at every target. All that is missing is one family of comparison cells, the **level-1 time-slot reading**: cells between single-slot multimaps (W, ⟦Dⁿ⟧ ▸ T) with fixed boundary correspond to Tr₁ data between the corresponding cones. That is exactly what GB-probe at the disk pairs (n, k) provides, and what the coincidence scheme of §3.3 (ii) would state.

**Recommendation (rule 3: the evidence, not a preference).** The line has now advanced one repair at a time three times, and each time the same cell came back in a new place. Two moves would close it rather than move it again:
- **(a) Adopt the coincidence scheme** "⟦Dᵐ ⊗ Dⁿ⟧ → ⟦Dᵐ⟧ ⊗ ⟦Dⁿ⟧ is `inv`" (equivalently, the time-slot reading at every level) as one mark clause beside A1 and C1′. The kernel then has no chapter 8 corollas under S1′, and one syntax-directed clause per disk pair under either S1 or S1′. GB-pt is already gone (Prop. U).
- **(b) Try to prove the cell is underivable.** Look for a model of the kernel without GB-probe in which the level-0 time-slot reading holds but (W, ⟦Dⁿ⟧, ⟦D¹⟧ ▸ T) is not Tr₁ data. For example, read multimap types with two or more time slots through a tensor that agrees with Gray's on W ⊗ ⟦Dⁿ⟧ at level 0 but not on cells. If such a model exists, (a) is forced. If the attempt stalls, it is a well-posed question for the outbox (rules 2, 12), with the general form "the operation ω-category of a type with a time slot is not determined by the single-slot reading".

**One-cut check.** Correct. For m = 1, n ≥ 2 the cells of dimension ≥ 2 outside the 1-skeleton are i ⊗ b, from (i, x) to (i, y), and a ⊗ b, from (0, x) to (1, y). With U = {(0, x), (1, x)} and V = {(0, y), (1, y)}, no 1-cell goes from V to U (a ⊗ x stays in U, a ⊗ y stays in V, i ⊗ e goes from U to V). For m, n ≥ 2, the cell c ⊗ x′ with dim c ≥ 2 has 0-target (y, x′), and y ⊗ d with dim d ≥ 2 has 0-source (y, x′). So (y, x′) would have to be in both U and V. (The note's wording "a ⊗ (0,1)-type cells" should be replaced by this pair.) So the step-5 fallback is proved for min(m, n) ≤ 1 by Theorem 6.6 of the R1 answer, which the verification of that answer read for structure but did not re-derive (its verification notes, Part VII). For m, n ≥ 2 it is an instance for U4.6-L. That only matters if step 5 is still needed, which under (a) it is not.

**Open items** (owner: author thread "Settle chapter 8's multimap judgment"):
- **S49(f)‴** the level-1 time-slot reading. Either adopt (a), or attempt (b) and send it to the outbox if it stalls. Until then GB-probe at disk pairs stays.
