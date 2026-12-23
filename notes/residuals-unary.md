# The residuals as unary primitives: option S2′ (ledger S40(i))

*Update 2026-12-16 after the independent check (`archive/reviews/residuals-unary-2026-12-16.md`): §9 gives the repairs. Main correction: §6 does not derive (a′). It relocates (a′) into ccoh's checker as the probe-pair templates (GB-probe), so S78(e) is not moot (§9.1). Prop. T covers the one-slot fragment (§9.2). Items 1, 4 and the §7 table are restated accordingly.*

*Thread "Absorb the multimap judgment into single-input rules", 2026-12-16. Anthony asked: "'the separate multimap judgment': what avenues have been explored for absorbing this?" Task from the coordinator: attempt S2′ of `chapter8-brep.md` §5. Remove chapter 8's multimap judgment by making A\C and C/A unary constructions, each with an evaluation map and its full tower of compatibility cells. Decide whether this can work. Also develop S2″ if it helps. Inputs: `chapter8-brep.md` §2, §5, §7.1.3, §7.8–7.9; `primitive-audit.md` §4.1; `one-sort-closed-structure.md` §3; spec ch. 8; `archive/agda/src/CaTTExp/Binder/Multimap*.agda`.*

Markers: **[proved here]**, **[argument level]**, **[cited]**, **[recall]** as in `chapter8-brep.md`.

---

## 0. Answer

1. **S2′ is possible for the one-slot fragment, and it does not need S43(b) [argument level; scope restated in §9.2].** The evaluation tower does not have to come from a lax-functor classifier. It can come from one coherence-style head family, in the way CaTT's `coh` supplies the whole tower of associativity cells. The family is **ccoh** (§3). Its instances are unary maps and cells of the ordinary judgment. Its side condition decides admissibility by reading the head's own data as a term of the biclosed calculus and running chapter 8's checker (Lemma GB-dec). There is no second judgment form and no planar substitution as a kernel operation. Every multimap type is replaced by its curried unary form. Every row, corolla and cut instance is a ccoh instance. Proposition T (§4) says that S1 and this presentation, **S2^cl**, derive the same things up to invertible cells.
2. **The 1-categorical precedent is a theorem [cited].** Manzyuk, "Closed categories vs. closed multicategories" (TAC 26 (2012); arXiv:0904.3137), Thm 5.1: the 2-category of closed multicategories with a unit object is equivalent to the 2-category of Eilenberg–Kelly closed categories. A closed category is a purely unary structure: an internal hom functor, a unit, and maps i, j, L with axioms CC1–CC5. So "multimap judgment ⇄ unary closed structure" is classical. What the ω-setting adds is the tower of coherences for i, j and L. ccoh supplies that tower, which is exactly what S2′ asked for.
3. **Two naive unary routes fail, for reasons worth recording (§2) [proved here].** (a) The **swap pair**: maps W → A\C ≃ maps A → C/W, together with the unit rule C/⊤ ≃ C. It does not determine the Gray residual. The cartesian closed structure satisfies it too (Prop. 2.1). It also cannot derive functoriality of A\– in C (Prop. 2.2). (b) **Finitely many named heads** (i, j, L and functoriality, with CC1–CC4 as invertible cells) give no higher coherences. Some infinite scheme is needed, and ccoh is that scheme.
4. **~~(a′) stops being a separate rule~~ (withdrawn after the check, §9.1): (a′) moves into ccoh's checker as GB-probe.** The original text follows for the record. **(a′) stops being a separate rule (§6) [argument level].** In S2^cl a kernel k-cell is passed directly to the checker as a time-slot entry, and output cells are read back the same way. That reading is the time-slot reading at every level, so it is built into the meaning of the heads. (a′) is then a ccoh instance, composed with lim's universal property. This is the "rephrasing, not a reduction" of `primitive-audit.md` §4.1, applied as a design choice. The content of (a′) is kept. What goes away is the second cell notion that made it a bridge. S78(e) becomes moot if S2^cl is adopted.
5. **What Theorem N still says.** The two-argument content cannot be removed, only moved. In S1 it is a judgment form. In S1′ it is a judgment form with BREP rules. In S2^cl it is the decision procedure inside one side condition, as pasting contexts are inside `coh`'s side condition. §7 compares the three.
6. **S2″ (§5) [argument level].** Under S2^cl, ⊗ is the INIT instance A ⊗ W := μ(X, m : W → A\X), once A\– is admitted as a positive BREP target. The old (exp) rule for A\ᵐC is unchanged. S2″ needs nothing beyond S2^cl, and it is how ⊗ leaves the head table.

---

## 1. What S2′ has to provide

S1 (spec ch. 8 as adopted) has the multimap judgment (X₁, …, Xₙ ▸ Z) with planar substitution and time slots, the formers ⊗, \, / and \ᵐ, the corollas, the rows and the cut schemes, plus A1, C1′, (a′) and the gap marks. The goal of S2′ is a presentation with:
- only the kernel's four judgment forms (§1.2), with no multimap judgment;
- \ and / as formers whose maps and cells are those of the unary judgment;
- an evaluation structure for each, with all its compatibility cells at every level;
- the same derivable content as S1, up to invertible cells;
- decidability, soundness in Cat_ω, and conservativity over L, all unchanged. Conservativity is in the corrected form of Prop. S40.1 (2026-12-22): pure judgments are CaTT substitutions in the single hom 𝒦(⊤, ⟦Θ⟧), not L substitutions over Θ.

Theorem N (`chapter8-brep.md` §7.1) excludes cone-shaped unary representability. So the rule for A\C cannot be "maps W → A\C ≃ W-data of a finite cone context over A, C".

## 2. Two naive unary routes and why they fail

### 2.1 The swap pair

Rules: formers A\C and C/W, and
- (SW) maps W → A\C ≃ maps A → C/W, with Λ, β, η and higher clauses;
- (U) C/⊤ ≃ C, i.e. maps A → C/⊤ ≃ maps A → C.

These escape Theorem N's bound: the points of A\C are maps A → C by (SW) at W = ⊤ and (U).

**Prop. 2.1 [proved here].** (SW) and (U) hold in Cat_ω for the Gray residuals, and also for the cartesian ones, A\C := C/A := [A, C]_ps (the pseudo hom, with A × W → C ≃ W → [A, C]_ps ≃ A → [W, C]_ps). So (SW) + (U) do not determine the Gray residual.
*Proof.* Gray: maps W → A\C ≃ maps A ⊗ W → C ≃ maps A → C/W, and C/⊤ ≃ C since ⊤ is the unit (A1). Cartesian: maps W → [A, C] ≃ maps A × W → C ≃ maps W × A → C ≃ maps A → [W, C] by the symmetry of ×, and [⊤, C] ≃ C. ∎

Without (U) they do not even fix points: A\C := C/W := ⊤ satisfies (SW). To separate Gray from cartesian, one must add a rule saying that the cells of 𝒦(⊤, A\C) are the lax cells of 𝒦(A, C). That rule is the apex-⊤ part of the evaluation tower.

**Prop. 2.2 [proved here, for the rule set (SW), (U), apex-⊤ cells].** These rules derive no map A\C → A\C′ from a map g : C → C′ unless A\C′'s introduction rule is applied to a map out of A\C. That needs, by (SW) at W := A\C, a map A → C′/(A\C). Getting one from g needs C/(A\C) → C′/(A\C), which is functoriality of / in its numerator. That has the same form, by (SW) again. So functoriality in the numerator is circular in this rule set.
*Proof.* The only rules with A\C′ in a conclusion are (SW)-Λ and the apex-⊤ naming, whose apex is ⊤. A map with source A\C is not an apex-⊤ map unless A\C is ⊤, which fails in Cat_ω. So the map must come from (SW)-Λ, whose premise is the map into C′/(A\C) above. The same argument applied to /, with (SW) read right to left, returns to A\C′. No other rule has a residual in its conclusion. ∎

In a representability rule the data side is functorial in C by existing operations: cones are whiskered by g. (SW) puts a second new former on the data side, so this does not happen. This is why S2′ was thought to need functors acting on cells of arbitrary objects (S43(b)). The fix in §3 is not a functor former. It is a scheme whose instances include A\g and all its coherences.

### 2.2 Finitely many named heads

Eilenberg–Kelly's closed-category data are the internal hom functor, the unit, i : X ≅ ⊤\X, j : ⊤ → X\X, L : Y\Z → (X\Y)\(X\Z), and the axioms CC1–CC5. In the 1-category this is enough (Manzyuk Thm 5.1). In the kernel, each axiom becomes an invertible cell, and the cells need coherence cells between composites of themselves, in every dimension. No finite list closes this off, for the same reason that finitely many associators do not give CaTT. The coherence problem for closed categories has no simple Mac Lane-style answer. Even the 1-categorical case is decided through normal forms of a planar, non-commutative linear λ-calculus (Uustalu–Veltri–Zeilberger, arXiv:2101.03809, §3.4–3.5, for skew prounital closed categories) [cited]. So the tower must come from a scheme that decides parallel composites, which is what §3 does.

## 3. S2^cl: the closed-coherence head family

### 3.1 Formulas and curried forms

Formulas are built from object atoms with \ and / (and ⊗ while it is still a former; §5 removes it). For a multimap type (X₁, …, Xₙ ▸ Z) with at most one time slot ⟦Dᵏ⟧, its **curried form** κ is the unary type obtained as follows.
- Curry every data input to the right of the slot into the target with /, and every data input to the left of it except the nearest one with \. If there is no slot, curry all inputs but the last with \.
- If one data input B remains left of the slot, the result is a kernel k-cell of 𝒦(B, Z′). If none remains, use the unit row: a k-cell of 𝒦(⊤, Z′).
- Without a slot the result is a map B → Z′, or a point ⊤ → Z′.

This is spec §8.1's "full currying" (which defines `inv` at any gap), made canonical. It never moves a slot past an input, because the slot stays in its gap relative to the remaining input. Lemma R step 2 and (M3) of `chapter8-brep.md` §7.2 show that the curried form is equivalent to the original at every level in S1.

### 3.2 The head family

A **ccoh instance** has:
- an arity Φ: object atoms, and entries that are kernel variables of curried type: maps B → Z′, points, and k-cells of 𝒦(B, Z′) or 𝒦(⊤, Z′), for any k, with boundaries among earlier entries, and `inv` marks allowed;
- a type: a unary map or a kernel k-cell between formulas, whose boundaries are kernel terms over Φ;
- a biclosed term t.

**Side condition.** Read Φ back into a multimap context Φ♮ by uncurrying each entry: an entry of type κ(H) becomes an entry of type H. Read the type's boundaries back to biclosed terms by **readback** (§3.3). Then require that `infer Φ♮ t` returns the uncurried type, with the read-back boundaries, under GB-dec. The side condition sees only the head's own data, as `coh`'s does.

**Readback.** It is defined on kernel terms built from:
- Φ's variables;
- ccoh instances applied to arguments that can themselves be read back;
- L's coherences inside one hom, applied to cell variables of that hom. These read back as the checker's own composition at a time slot, which spec §8.1 already defines as L's coherence ("composition inside a one-hole hom is L's coherence", computed in 𝔉).

A ccoh instance applied to arguments reads back as its term with the read-back arguments substituted, with uncurrying inserted where needed. Readback is structural and terminating, so the side condition is decidable.

### 3.3 Why readback is needed

The current Agda heads mm/mmc (`Binder/Multimap`, `Binder/MultimapCells`, ledger S26j) are the n = 1 and unary-entry fragment of ccoh. They type boundaries as canonical heads applied to variables (`MultimapCellsCanon`), which is enough for one level of heads. A flattening cell, from mmc_{x.c(x)} applied to mmc_e to mmc_{c(e)}, has a nested head in one boundary. A comparison between a kernel `coh` composite of two cell entries and the checker's composite of them has a `coh` term in one boundary. Readback admits both as instances: both boundaries read back to the same biclosed term up to the checker's equations, so the comparison is an instance of the identity or of a cut. This is the CaTT pattern: nested `coh` terms are compared by `coh` instances whose types contain nested terms.

### 3.4 Evaluation and the tower

- **Evaluation.** e^ℓ_{A,C} : (A, A\C ▸ C) has curried form 1 : A\C → A\C. The unary evaluation structure is: the naming Λ : 𝒦(A, C)_k → 𝒦(⊤, A\C)_k, which is the left row at apex (⟦Dᵏ⟧); evaluation at points; the functorial actions A\g and f\C (precomposition); and Eilenberg–Kelly's i, j and L. Each is a ccoh instance over the obvious Φ. For example, A\g has Φ = (g : C → C′), type A\C → A\C′, and term the curry of g ∘ e^ℓ.
- **The tower.** Every compatibility cell between composites of these maps, at every level, is a ccoh instance, because both sides read back to biclosed terms with an admissible cut between them. Examples: naturality of Λ in C; CC1–CC4 as invertible cells; the cells relating ev on a composite to the composite of ev's; and the cells between those cells.
- **Orientation.** The only directed instances are (GB-dcut)'s, read through currying. So no reverse cell appears, for the same reason as in S1 (spec §8.3).

## 4. Proposition T: S1 and S2^cl are equivalent [argument level]

**Statement.** There are translations (–)^♭ : S1 → S2^cl and (–)^♮ : S2^cl → S1 such that:
- (i) every S1 derivation Φ ⊢ t : H goes to an S2^cl derivation Φ^♭ ⊢ t^♭ : κ(H), and every S2^cl derivation goes to an S1 derivation of the uncurried type;
- (ii) both translations commute with substitution, up to invertible cells: planar substitution in S1 corresponds to kernel substitution followed by ccoh flattening;
- (iii) t^♭♮ ≅ t and s^♮♭ ≅ s by invertible cells, at every level;
- (iv) marks agree: a cell is `inv` in S1 iff its curried form is `inv` in S2^cl. This is spec §8.1's definition of `inv` at a slot.

*Argument.*
1. **(–)^♮.** A ccoh instance is, by its side condition, an `infer`-derivable biclosed term over Φ♮. Composed with the S1 rows that uncurry each entry and curry the result, it is an S1 term. Kernel `coh` terms inside one hom are S1 terms by spec §8.1 (composition at a time slot is L's coherence).
2. **(–)^♭.** Send an S1 context Φ to its curried entries, and an S1 term t : H to the ccoh instance with arity Φ^♭, type κ(H) and term "uncurry the entries, t, curry the result". Its side condition holds because `infer` derives that term in S1, from the derivation of t and the row instances. The curry/uncurry rows are in `infer`.
3. **Substitution.** Planar substitution of s into an entry x of t goes, on the S2^cl side, to kernel substitution of s^♭ into x^♭ in t^♭, which is a ccoh instance applied to a ccoh instance. Its readback is t with s substituted, up to the β cells of the rows that uncurry x and curry s. So a flattening ccoh instance connects it to (t[s/x])^♭, and that instance is invertible because its term is the rows' β/η at n = 1 (GB-cut with an `inv` ball).
4. **Round trips.** t^♭♮ is t pre- and post-composed with matched curry/uncurry rows. The rows' β and η, and their higher instances (GB-cut at n ≥ 1), give invertible cells at every level. s^♮♭ is a ccoh instance whose term reads back to s's own term, so the identity cell, a ccoh instance, connects them.
5. **Marks.** Spec §8.1 defines `inv` at a slot through the full currying. κ is a full currying with a fixed order, and the definition says the result does not depend on the order. ∎

**Status of the steps.** Steps 1–5 use only `infer`'s rules and their S1 reading. Step 3's "invertible at every level" uses GB-cut at n ≥ 1, which is primitive in S1 and in S2^cl alike (under S1′ it is BREP's higher clauses; S52(b). *2026-12-23:* under the sheet's rules it is the level-0 goal at a longer list, `reviews/cut-goals-higher-levels-2026-12-23.md`, read in `reviews/cut-goals-higher-levels-reading-2026-12-23.md`). Nothing here depends on S43(b).

**Soundness, decidability, conservativity.** All are unchanged from S1: the same model class (Cat_ω with Campion's Gray tensor and its closures), the same checker inside the side condition, and conservativity over L relative to C5⁺, stated for the whole kernel.

## 5. S2″: ⊗ as an INIT instance

`one-sort-closed-structure.md` §3 observed that A ⊗ W := μ(X, m : W → A\X) defines ⊗ from \. Under S2^cl:
- A\X is covariant in X by ccoh (§3.4, A\g with all its cells), and it preserves limits in X (in Cat_ω it is a right adjoint). So admitting **A\– as a positive target of BREP** (spec §9.3) is sound by the existing soundness argument for targets that preserve limits.
- INIT then gives maps A ⊗ W → C ≃ maps W → A\C at every level (J1/J2 and the higher clause). That is currying for every W, with no ⊗ in the checker's formulas.
- The checker's pair row and corolla m are recovered as INIT's universal property composed with ccoh's left row.

So ⊗ leaves the former table and \, / remain. \ᵐ is the marked variant of the ccoh evaluation, as in S1′. *(Re-check 2026-12-16: the alternative "(exp) over C1′'s product" is dropped, because §9.3 phrases C1′ with \ᵐ, and the two together would be circular.)*

This is S2″ as recorded in `chapter8-brep.md` §7.1.3, now without a primitive ⊗.

## 6. (a′) under S2^cl [superseded by §9.1: step 4 needs GB-probe]

(a′): κ_n : T/⟦Dⁿ⟧ → L_n(T) := lim_{(Dⁿ)°}(const T) is `inv`. `primitive-audit.md` §4.1 located its content: the composite T/⟦Dⁿ⟧ → L_n → T/⟦Dⁿ⟧ ≅ 1 needs a cell saying that the time-slot reading is faithful at level 1. In S1 no rule supplies it, because time-slot multimaps and ambient cells are two notions related only at level 0.

In S2^cl there is one notion. Let ê be the curried form of e^r : (T/⟦Dⁿ⟧, ⟦Dⁿ⟧ ▸ T), a kernel n-cell of 𝒦(T/⟦Dⁿ⟧, T) (ccoh over Φ = ()). Let π be L_n's universal cone, a kernel n-cell of 𝒦(L_n, T).
1. κ_n := Λ_{L_n}(ê), with β : π ∘ κ_n ≅ ê (lim's universal property, horn form).
2. k := ccoh_{x.c(x)}(π) : L_n → T/⟦Dⁿ⟧, the right row's c applied to the cell entry x := π.
3. k ∘ κ_n ≅ ccoh_{x.c(x)}(π ∘ κ_n): a ccoh instance over Φ = (y : W′ → W, x : n-cell of 𝒦(W, T)) relating c(x) ∘ y and c(x ∘ y). It is the row's naturality in the apex (GB-cut at n = 1), instantiated at y := κ_n, x := π.
4. ccoh_{x.c(x)}(π ∘ κ_n) ≅ ccoh_{x.c(x)}(ê): ccoh applied to the invertible (n+1)-cell β as a cell entry (GB-cut at level n + 1 with an `inv` ball; the mark carries by §8.1's definition).
5. ccoh_{x.c(x)}(ê) ≅ ccoh_{c(e^r)} ≅ 1: flattening by readback (§3.3), then the right row's η.

So k ∘ κ_n ≅ 1. The other composite κ_n ∘ k ≅ 1 is derivable already in S1 (`primitive-audit.md` §4.1), and it carries over. So κ_n is an equivalence and `inv` by (DES)/(INV-fac) (spec §3.6) **[argument level]**.

The step that was missing in S1 is step 3 with x := π: a cell entry that is an ambient cell of 𝒦(L_n, T). In S1, π is not a time-slot multimap, so the checker cannot take it. In S2^cl every kernel cell can be an entry. That is the time-slot reading at every level, taken as the typing of ccoh's entries and outputs. It holds in every model in which multimaps are maps out of a tensor (`chapter8-brep.md` §7.8's Yoneda remark), so it costs nothing semantically. Syntactically it is (a′)'s content, now carried by the head family instead of a separate clause. Spec §8.0 item 3 and GB-probe's derivation (§7.9) then run from ccoh, without (a′).

## 7. Comparison

| | S1 (current) | S1′ (pending check) | S2^cl (this note) |
|---|---|---|---|
| Judgment forms beyond §1.2 | multimap | multimap (maps are arity 1) | **none** |
| Where the two-argument content lives | judgment + rows + cuts | judgment + BREP with list apex | side condition of ccoh |
| Chapter 8 entries in §1.6 | ⊗, \, /, \ᵐ, 5 corollas, cut goals | ⊗, \, /, \ᵐ as BREP instances | \, / formers + one head family ccoh (⊗ by INIT, §5) |
| Separate `inv` clauses | A1, C1′, (a′) | A1, C1′, (a′) | A1, C1′ (form under S2^cl open, §9.3); (a′)'s content is GB-probe templates in ccoh's checker (§9.1) |
| Planar substitution in the kernel | yes | yes | no (kernel substitution + ccoh flattening) |
| Cell notions between maps W → T | two (ambient, time-slot) | two | one at the kernel level; the checker inside ccoh still has slot-inserted cut balls (§9.1) |
| Decidable | GB-dec | BREP matching | GB-dec inside the side condition, plus structural readback |
| Sound in Cat_ω | yes | yes | yes (same model class) |
| Depends on | — | S52(b) for derived cuts (now `reviews/cut-goals-higher-levels-2026-12-23.md`, read in `reviews/cut-goals-higher-levels-reading-2026-12-23.md`) | Prop. T check; readback in Agda |
| Matches published CaTT rule classes | no (no published variant has a multimap judgment) | no | closer: one `coh`-style head family, but its side condition inspects nested heads in its type, which `coh`'s support check does not (§9.4) |

**Worked examples.**
1. *Currying a binary map.* S1: f : (A, B ▸ C) and c(f) : (B ▸ A\C). S2^cl: f is only ever the curried B → A\C. The uncurry is A ⊗ B → C via INIT (§5), or, if ⊗ is kept, a ccoh instance over (f).
2. *A lax transformation.* All three: a kernel 1-cell of 𝒦(B, C). In S1 it is also the multimap (B, ⟦D¹⟧ ▸ C), identified at level 0. In S2^cl there is only the kernel cell.
3. *Internal composition.* L : Y\Z → (X\Y)\(X\Z) is a ccoh instance over atoms X, Y, Z. In S1 it is c applied twice to a composite of two evaluations.
4. *Functoriality coherence.* A\(g ∘ h) ≅ A\g ∘ A\h is a ccoh instance over (h, g). Its readback compares c(g ∘ h ∘ e^ℓ) with the composite of the two curries. In S1 it is a GB-cut instance at n = 1.
5. *(a′)*: a rule in S1 and S1′; in S2^cl a consequence of ccoh whose checker includes the probe-pair templates (§9.1), so a relocation.
6. *A mixed cell* (two slots meeting): S1 reads it through GB-probe/(a′). S2^cl: by the canonical κ of §9.2 (rightmost representable is the slot), the cell of (⟦Dᵐ⟧, ⟦Dⁿ⟧ ▸ T) is an n-cell of 𝒦(⟦Dᵐ⟧, T). The other reading (an m-cell of 𝒦(⊤, T/⟦Dⁿ⟧)) has a different type and is related to it only through INIT, Λ and GB-probe (§9.2). *(Corrected after the check: the first version claimed a direct ccoh comparison between the two, which is ill-typed.)*

**What would overturn S2^cl.** (1) Prop. T step 3 failing: a planar substitution whose flattening is not an admissible `infer` instance after readback, for example because readback of a `coh` term within one hom does not match the checker's slot composition at some level. (2) Readback not being well defined on all kernel terms built from the listed pieces, for example terms mixing `coh` across two different homs. These would need to be read through currying first.

## 8. Open items (owner: this thread unless stated)

- **S40(i)** Independent check of §2 (Props 2.1, 2.2), §3 (ccoh and readback), §4 (Prop. T) and §6 ((a′) from ccoh). Requested through the coordinator.
- **S40(j)** Agda (rule 9): extend `Binder/Multimap` and `Binder/MultimapCells` to ccoh. That means entries of every level (kernel k-cells as time-slot entries), arbitrary arity via currying (this closes S26j's remaining part: "n ≥ 2 multimaps are reachable only inside biclosed terms"), and readback in the side condition. Then check examples 3, 4 and the §6 derivation as instances with a probe template in the checker (§9.1). Owner: this thread. Coordinate with KERN, which owns S26j. *Progress 2026-12-16:* step 0, `Binder/ClosedExamples` (L and A\g as mm instances); step 1, `Binder/MultimapReadback` with `MultimapReadbackExamples` (readback of entry and result boundaries through heads and kernel composites of 1-cells; a 2-cell with source curry(q ∘ p), q ∘ p the kernel composite). Open: composites of higher cells inside one hom, mmr's presupposition law, §6 as instances.
- **S78(e)** (a′) underivability stays open in S1 and, in the form "does ccoh without probe templates derive them?", in S2^cl (§9.1). Not moot. Owner: "Derive groupoid marks from the core" (since 2026-12-22).
- **S43(b)** is not a dependency of S2′ (§0 item 1, agreed with UFREE 2026-12-16). It stays a side question owned by UFREE.
- **No outbox prompt.** S2^cl does not hinge on an open conjecture: Prop. T is a syntactic translation, and soundness is S1's. The ω-version of Manzyuk's theorem (closed ω-categories without tensor ≃ closed ω-multicategories with unit) would be a general statement of the same fact, but S2^cl does not need it. If Prop. T's check fails at step 3, that statement is the general question to pose (rules 2, 11).


---

## 9. Repairs after the independent check (2026-12-16)

The check (`archive/reviews/residuals-unary-2026-12-16.md`, thread "Check the multimap-free residuals") failed §6, restricted Prop. T, and asked for nine repairs (R1–R9). All are accepted. Owner: this thread.

### 9.1 R1: §6 relocates (a′), it does not derive it

Step 4 applies c (the right row with A := ⟦Dⁿ⟧) to the globular (n+1)-cell β : π ∘ κ_n ⇒ ê. In that row, x is a level-0 multimap (W, ⟦Dⁿ⟧ ▸ T) with ⟦Dⁿ⟧ as *data*. A level-1 cut ball is a cell at a fresh slot, (W, ⟦D¹⟧, ⟦Dⁿ⟧ ▸ T), and β is the one-slot cell (W, ⟦Dⁿ⁺¹⟧ ▸ T). To pass from one to the other, restrict along the collapse D¹ ⊗ Dⁿ → Dⁿ⁺¹ and split the slot with the probe-pair row. That is GB-probe, which the spec now derives from (a′) (`chapter8-brep.md` §7.9). I found no `infer` derivation of step 4 without a probe template, so the reviewer's reading stands.

**Restated result [argument level].** If ccoh's checker includes the probe-pair templates at (D¹, Dⁿ), then §6's steps 1–5 derive (a′). Since GB-probe follows from (a′) (§7.9), the two presentations are interderivable:
- S2^cl with (a′) as a separate `inv` clause and no probe templates;
- S2^cl with the probe templates in ccoh's checker and no (a′) clause.

The second has one rule class fewer, an `inv` clause on a canonical comparison, and its content sits in a `coh`-style side condition. That is a modest improvement in rule shape. It is not a reduction in content.

**S78(e) in S2^cl.** The question becomes: does ccoh without probe templates derive them, with INIT, lim and the horn form? It is the same question as in S1. The audit thread keeps it. §6 also uses composites across homs (c(x) ∘ y, π ∘ κ_n), which are outside §3.2's readback domain. Readback must be extended to composition of maps and whiskering of a cell by a map, both read as planar substitution. Horizontal composites of two positive-dimensional cells across objects read back to two-slot multimaps and fall under §9.2. The Agda readback (`Binder/MultimapReadback`) covers composites of 1-cells only.

### 9.2 R2, R9: what Prop. T covers

**Canonical κ for every type.** The rightmost representable input is the slot, and every other input, representable or not, is data, curried as in §3.1. This defines κ on every S1 type. Two different slot choices for one S1 type give kernel types related only through INIT, Λ and, for cells between them, the probe-pair content of §9.1.

**Prop. T, restated.** Clauses (i)–(iv) hold, at argument level, for the fragment of S1 whose types have at most one representable input and carry no gap marks. Under the hypothesis that ccoh's checker includes the probe-pair templates, they extend to every S1 type through the canonical κ, because each choice comparison is then a probe-row instance. Without that hypothesis, the multi-slot fragment (mixed cells, sq(t; a, b), probe instances, higher cut balls of slotted rows) is not covered. S1′'s BREP instances with list apices or multimap entries (E1/E2) are covered only together with §5's positivity extension (residual targets in BREP), which is now an explicit hypothesis (R9).

### 9.3 R3: marks

- *ccoh outputs.* An instance is `inv` iff its checker goal is invertible (an ε goal, or the c goal of a template whose mode is inv) **and the goal's slot is the instance's kernel slot**; a goal at another slot is marked on its κ_g form (§10.7, which shows the restriction is needed). This is spec §8.1's definition of `inv` at a slot through currying, applied to the canonical κ. Prop. T (iv) is then immediate for the one-slot fragment.
- *Gap marks* mix(P|Q) are defined through a two-input full currying and mixed cells. Under S2^cl they need the multi-slot fragment, so they fall under the §9.2 hypothesis. **Open.**
- *C1′, (×-out), \ᵐ.* (\ᵐ is the marked ccoh evaluation, §5, so phrasing C1′ with it is not circular.) With ⊗ as μ(X, m : W → A\X) (§5), C1′ reads as an `inv` clause on the INIT map out of the mixed-cell-marked variant μ(X, m : W → A\ᵐX) into A × W. Its soundness is C1′'s verified argument, unchanged. The marked evaluation row becomes the ccoh evaluation with the mix mark on the entry, which is again a gap mark. **Open together with gap marks.**

### 9.4 R4, R5: syntactic readback and soundness

- *Syntactic comparison (R4).* The side condition compares read-back terms up to renaming only, with no β/η (standard 5). Wherever an uncurry is inserted, the instance carries the row's ε cell as an explicit sub-instance. The Agda `MultimapReadback` already does this: it uses `GB.eqTm` on the read-back terms. The side condition also inspects the structure of nested heads in the instance's type, which `coh`'s support check does not. §7's rule-class row now says so.
- *Soundness (R5).* A model must choose fillers whose boundaries are the interpretations of the kernel boundary terms, not the checker's own boundary cells. These agree up to invertible cells, so the choice is relative lifting with `glue` collars, done in dependency order: Proposition C′ condition (b) of `limits-free-soundness.md` §10.1. **[argument level; not written out.]**

### 9.5 R6–R8: corrections in §0 and §2

- **R6.** Prop. 2.1 is stated for (SW) on maps and invertible cells, the underlying ∞-groupoids. With directed higher clauses neither the Gray nor the cartesian hom satisfies (SW). The gaps differ, which is spec §8.3's counterexample to the naive bijection. The conclusion is unchanged.
- **R7.** Prop. 2.2 is a **[sketch]**: it does not exclude maps A\C → A\C′ that factor through other objects. It is not load-bearing.
- **R8.** Manzyuk's Thm 5.1 is for one-sided closedness. The biclosed compatibility (A\C)/B ≅ A\(C/B) is not covered. It remains a precedent for one residual.

### 9.6 Net status

What stands: S2^cl removes the multimap judgment as a kernel judgment form for the one-slot fragment. Its structure maps and their coherences are instances of one `coh`-style family, and it does not need S43(b). Agda support: L, A\g and readback over kernel composites of 1-cells (composite annotations are checked against the factors' types, after the re-check). What does not stand: "(a′) derived" and "one cell notion" in the strong sense. The multi-slot fragment, gap marks and \ᵐ need the probe templates inside ccoh, and the comparison with S1′ is now on rule shape only. Neither presentation reduces the content.

**No outbox prompt yet (rules 2, 11, 12).** The open mathematical question is the general one already behind S78(e): whether a closed-multicategory presentation of the Gray residuals without a mixed-cell primitive is complete. It is stated in terms of this kernel's syntax, so it cannot yet be posed self-containedly. If an in-house attempt at ccoh-without-probe stalls, the general statement to pose is the ω-version of Manzyuk's theorem, biclosed: closed ω-categories with unit, without tensor, correspond to biclosed ω-multicategories, with the mixed-cell comparison derived.

## 10. Proposition C′ (a) and (b) for ccoh, written out (2026-12-22, thread "Settle chapter 8's multimap judgment") [argument level; independent check 2026-12-22: pass with amendments, applied below]

R5 (§9.4) reduced ccoh's soundness to Proposition C′ of `limits-free-soundness.md` §10.1, and left it unwritten. This section writes it out. ccoh is a head family, so C′ applies to it as to any head. Its two conditions are (a), the existence of fillers with their declared marks, and (b), the soundness of ccoh's mark clause.

**Setting.**
- **Model.** The model is the reference model X = S_L(Y) with 𝒱 = ∞Cat^coind (`marks-soundness.md` §1.1). Marks are read as in §1.2 there.
- **Why the reference model.** A general oriented 𝒱 has no Gray tensor of objects and no closures, so "a multimap is a map out of X₁ ⊗ … ⊗ Xₙ" does not make sense there.
- **Facts used.** F1–F4 and Lemma 2.1 are from `marks-soundness.md` §2.
- **Relative to S1's checker semantics** (spec §8.3, *Semantics*, stated in the ambient Gray model and relative to E11):
  - a multimap (X₁, …, Xₙ ▸ Z) is a map X₁ ⊗ … ⊗ Xₙ → Z;
  - a time slot ⟦Dᵏ⟧ is a Gray factor Dᵏ;
  - every row is an equivalence of multimap spaces;
  - so every template goal has a filler, and its ε is invertible (Response 2's extension lemma).

**Two presentations.** §9.1 gives two presentations of S2^cl:
- **(P1):** ccoh's checker has no probe templates, and (a′) is a separate `inv` clause.
- **(P2):** the checker has the probe-pair templates, and there is no (a′) clause.

The argument covers (P1) and (P2). For the multi-slot outputs of (P2) it uses the output clause as repaired in §10.7.

**1. The reading of an instance.**
- *Setup.* Let h = ccoh_{Φ,B,t}, and let a be a point of Φ in X whose marked entries satisfy their readings.
- *Uncurrying.* At the level of each entry and of h's own type, uncurrying is an equivalence of mapping spaces in 𝒱. It takes κ(H) to H, with the slot kept in its gap (§3.1). This uses only the adjunctions of \ and / and the unit ⊤ ≃ D⁰ (A1, relative to INIT's row).
- *Fresh-slot cells.* The checker's own higher cells between slotted multimaps sit at a **fresh** slot, (W, ⟦D¹⟧, ⟦Dᵏ⟧ ▸ T) (§9.1). Examples are R4's inserted ε's and cut balls at n ≥ 1. They are not kernel (k+1)-cells, and passing between the two is GB-probe content.
- *Only invertible ones are used.* Steps 2–4 use only *invertible* fresh-slot cells. By completeness (F1), these are paths in the total space of k-cells over moving boundaries. That is the argument of Lemma R1's proof, `marks-soundness.md` §10.5. So they compare with kernel data without any probe content.
- *The checker's cell.* Point a gives a point a♮ of Φ♮ in the semantic multimap reading. `infer Φ♮ t` succeeds with the read-back boundaries, so t denotes a cell t(a♮) of the uncurried type. Its boundaries are the checker's boundary cells ∂^±_chk(a♮).

**2. The kernel boundaries are equivalent to the checker's.**

*Claim.* h's declared boundaries are kernel terms ∂^± over Φ, already interpreted by C′'s head order. There are invertible cells ⟦∂^±⟧(a) ≅ κ(∂^±_chk(a♮)), compatible with the lower boundaries.

*Proof,* by induction on the readback derivation of §3.2.
- **A variable of Φ.** The comparison is the unit of the uncurrying equivalence, which is invertible.
- **A nested ccoh instance h′ at arguments p.**
  - Step 3 for h′ gives filler_{h′}(p) ≅ κ(t′(p♮)).
  - The induction hypothesis for the arguments, together with functoriality of t′ on multimap spaces (t′ denotes a map of those spaces under the checker semantics), gives t′(p♮) ≅ t′(readback of p).
- **An L-coherence inside one hom, applied to cells of that hom.**
  - The kernel side is ⟦coh⟧ ≃ γ(⟦h⟧), by the contractible fibres of ε_Δ (`marks-soundness.md` §1.1, *points as functors*).
  - The checker side is composition at a time slot, which spec §8.1 computes in 𝔉. Under B ⊗ – ⊣ Fun^lax(B, –), composition in the hom is restriction along ⟦σ⟧.
  - Both sides are images of the same cell of 𝔉 under γ, so they agree up to an invertible cell.

Where readback inserts an uncurry, the instance carries the row's ε as an explicit sub-instance (R4). That ε is invertible by the template semantics.

**3. Condition (a): fillers with their marks.**
- *Transport.* Transport t(a♮) along the comparisons of step 2 in dimension order, as path lifting in the fibration Map(Dᵏ, C) → Map(∂Dᵏ, C). The paths come from completeness (F1), and moving lower boundaries are handled level by level. These are spec §8.3's `glue` collars, read in 𝒱.
- *Marks.* If t(a♮) is invertible, so is the transported cell (F2).
- *Choice.* Each ccoh filler is chosen **together with its transport data**, as a package section in the sense of `marks-soundness.md` §10.5. This keeps terms simplicial maps, which Lemma R1 and so FULL need. For directed instances the space of plain fillers is not contractible, so the choice is made once per head and point, as C′ allows. It depends only on earlier heads.

**4. Condition (b): ccoh's mark clause.** ccoh's only mark clause is its output clause (§9.3): an instance is `inv` when its checker goal is invertible.
- **An ε goal.** It is invertible because the row is an equivalence.
- **The c goal of a template in inv mode** (n ≥ 1 only).
  - Its ball b is invertible.
  - c corresponds to b under an equivalence of multimap spaces, up to ε and the collar.
  - Equivalences reflect invertible cells (F2), and invertibility is replete under invertible collars. So c is invertible.
- **Conclusion.** By step 3 the filler is invertible, which is the reading of `inv`.
- **Input marks.** These need nothing new. An `inv` mark on an entry κ(H) means its full currying is invertible, which is the definition of `inv` at a slot (spec §8.1).
- **(P1).** (a′) is `marks-soundness.md` §4.5, relative to lim's row (B17).
- **(P2).** With §10.7's clause, an `inv` output's kernel slot is its goal's slot. The probe-pair row is an equivalence in 𝒱 because ⟦Δ⟧ ⊗ ⟦Θ⟧ ≃ ⟦Δ ⊗ Θ⟧, which needs three inputs:
  - ⟦Δ⟧ is the shape itself (INIT/⟦Γ⟧'s row, UFREE; B20, (H1)–(H2));
  - chapter 5's Gray tensor of contexts agrees with the Steiner product (spec: D3 for factors beyond D⁰ and D¹);
  - the strict Steiner product is the Gray tensor of strongly loop-free Steiner shapes (F3).

**5. Assembling.**
- *One induction.* The comparisons of step 2 use the fillers of earlier heads and the soundness of earlier marks. So steps 2–4 are one induction along C′'s head order, together with the rest of the kernel, as in `marks-soundness.md` §7.
- *Well-foundedness.* This is `limits-free-soundness.md` §12.3's rank: the heads nested in an instance occur in its finite type. A nested instance's biclosed term need not be smaller than t, so "smaller term" would not do.
- **Result.** C′ (a) and (b) hold for ccoh [argument level], in (P1) and in (P2), with §10.7's output clause.
- *Relative to:*
  - spec §8.3's checker semantics (proved, ambient Gray model; relative to E11);
  - Theorem M;
  - F1 and §10.5's section choice;
  - INIT/⟦Γ⟧'s rows (A1, free shapes);
  - lim's row (B17), for (P1);
  - D3, for (P2);
  - the reference model 𝒱 = ∞Cat^coind.

**6. What this does not cover.**
- **Multi-slot ccoh outputs in (P2).** Settled in §10.7: the two directions do not agree. With the output clause repaired as stated there, step 4 covers every output.
- **Gap marks and \ᵐ** [conditional on the encoding]. Under S2^cl they need the multi-slot fragment, so they need (P2) (§9.3), and, by §10.7, the slot-direction question does not affect them. Once they are encoded as marks on ccoh entries and instances, read through full currying, their clauses are those of `marks-soundness.md` §4.6, since the model reading of an instance (step 1) is a map out of a Gray tensor. The encoding belongs to thread "Get the groupoid core by comprehension". The soundness transfer belongs to this thread.
- **Cross-hom readback** (§6, §9.1). Composites of maps, and whiskering of a cell by a map, read back as planar substitution. The comparison with the kernel composite is an invertible cell (§1.1), not an identity. Horizontal composites of two positive-dimensional cells across objects are multi-slot (§9.2), so they fall under the first item. This is listed with S40(j)'s readback item.

### 10.7 Multi-slot outputs: the directions differ, and the repaired output clause (2026-12-22) [argument level; independent check 2026-12-22: pass with amendments, applied]

**The question (§10.6).** Take a checker goal whose invertible ball or ε sits at a fresh slot ⟦Dʲ⟧, to the left of an existing slot ⟦Dᵏ⟧. Under the canonical κ (§9.2), ⟦Dᵏ⟧ is the kernel time slot, and ⟦Dʲ⟧ is curried into the target as data. So the instance is a kernel k-cell, and an `inv` mark on it asserts invertibility in the Dᵏ direction. The checker, though, certified invertibility in the Dʲ direction.

**The directions differ.** Take the map q₁ ⊗ 1 : D¹ ⊗ D¹ → D⁰ ⊗ D¹ = D¹ in 𝒱, where q₁ is the collapse. Read as a multimap (⟦D¹⟧, ⟦D¹⟧ ▸ D¹) with two slots:
- in the first direction its cells are identities, so it is invertible there (F1: it factors through the collapse);
- in the second direction its cell is the generating arrow of D¹, which is not invertible.

So invertibility in one slot direction does not give it in the other. Reading the checker's `inv` at the canonical slot would be **unsound**. The output clause of §9.3, "an instance is `inv` iff its checker goal is invertible", is sound only when the goal's slot is the canonical one.

**Repaired output clause.**
- **At the canonical slot.** If an invertible goal sits at the canonical slot, the instance is `inv`, as in §9.3.
- **At another slot ⟦Dʲ⟧.** If the invertible goal sits at a fresh slot ⟦Dʲ⟧, ccoh produces the instance at the curried form κ_g that takes ⟦Dʲ⟧ as the kernel time slot. Every other input, ⟦Dᵏ⟧ included, is then data, curried as in §3.1. That instance is `inv`, and step 4 applies verbatim, since its kernel direction is the goal's direction.
- **No mark at the canonical form.** The instance at the canonical κ gets no `inv` mark from this goal.
- **As a syntactic check.** Uncurrying the instance type fixes the position of its kernel slot. The instance is marked `inv` iff that position is the slot of its invertible goal.
- **Marked entries.** A marked entry of Φ at a non-canonical slot likewise takes its κ_g form. Prop. T (iv) (§9.2) is read the same way: a mark translates at its own slot's κ_g, not through the canonical κ.
- **Comparing the two forms.** The two curried forms are compared through INIT, Λ and the probe-pair templates (§9.2). These are available in (P2), which is the only presentation with multi-slot outputs.

**What is lost.** Nothing. In S1, `inv` is slot-relative by definition (spec §8.1: `inv` at a slot is read through full currying at that slot), so its translation is the κ_g form, which keeps the mark. The only marks dropped are those read at the canonical slot for goals at another slot, and the counterexample shows that those are unsound.

**Consequence for §10.**
- Step 4 now covers every ccoh output, in both presentations. So **C′ (a) and (b) hold for ccoh in (P1) and (P2)** [argument level].
- The gap marks do not involve this question. A mark mix(P|Q) is read on the uncurried multimap at its own blocks (spec §8.1), so no choice of κ enters. By §8.1's *cells* clause the kernel slot lies in L or R, so a gap mark only sits on a curried form whose slot is outside P ∪ Q.
- §9.3's output clause is amended in place to this form.

