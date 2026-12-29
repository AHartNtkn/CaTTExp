# What could still go from the kernel

*2026-12-23, ledger S109. By "Find what was smuggled into the kernel", at the coordinator's request. An audit of `spec/kernel-summary.md` after the first-or-last rule, (img) and (cells), and descent as two operations were in. It starts again from `wanted-results.md`, and does not take the choices of the same day as settled. Argument level, **unchecked** except §1.1, which holds (`reviews/a1-from-shape-check-2026-12-23.md`; it asks for one sentence in (shape)). I = ⟦D¹⟧. This thread proposed several of the present rules, so a reader should look hardest at §3. **§3a is a second audit, on the sheet of the evening.***

Three questions for each rule: which wanted result fails without it; is it a case of another rule; is there a clause that exists only so that another clause can be stated?

## 0. The list

| | What could go | Why | Confidence |
|---|---|---|---|
| 1 | **(A1)** | it is (shape) at the diagram with one point | proof in §1.1, short |
| 2 | **the nested grammar of linear expressions**: μ(Y; Δ′) as a source, inversions at a cell of any pasting context, A ⊗ –, – ⊗ A and A × – | Core(Y) is *the last groupoid over Y*, so \|W\| need not be a source. Then a linear expression is X or N ×_P X | §1.2. The rewriting of nested sources is a sketch |
| 3 | **one of the two groupoid data**, and the separate notion "relative datum" | "every k-cell of C is invertible" is Inv of the universal k-cell. No second form is needed | §1.3 |
| 4 | **the `grpd_1` datum of G in (img)** | it follows from the premise that G → Core(L) is monic | proof in §1.4 |
| 5 | **general Θ in (shape)** | disks are enough | §1.5, sketch |
| 6 | **glue as a new object, and the map objects of (DESC-maps)** | the glued total is a colimit the kernel already has, and descent is two comparisons about it | §2: proved for T = ≡ (checked). For T = → proved with a corrected statement, `descent-comparison-form.md` (checked) |

Items 1 to 5 remove one rule and several clauses, and lose no result. Item 6 is a restatement of the same strength. It gives descent the same form as the other comparison rules, and removes the notions Map_Y(G, G′), Fib(G, G′), P and ζ from the text of the rule. Nothing on the sheet was found that no wanted result needs, apart from these.

## 1. What can go now

### 1.1 (A1) is (shape) at a point

*For the older (shape), where a point is a map ⊤ → X. On the present sheet points are multimaps ( ▸ X), and (A1) is an assumption of its own, see the correction in §3a.*

Let Θ be the diagram with one point p. A Θ-diagram in (A, –, B ▸ T) is a multimap (A, B ▸ T), so (shape) says that an input ⟦Θ⟧ can be added and removed. And ⟦Θ⟧ = μ(X, p : ⊤ → X) is ⊤.

> **Proposition.** I₀ := μ(X, x : ( ▸ X)) → ⊤ is invertible.

*Proof.*
1. *⟦p⟧ ≃ ⊤.* Let p : ⊤ → ⟦p⟧ be the generator and ! : ⟦p⟧ → ⊤. Then ! ∘ p ≡ 1, since ⊤ is last. And p ∘ ! ∘ p ≡ p, so p ∘ ! is an endomorphism of the first structure, and it is ≡ 1.
2. *The point.* Put ∗ := !_{I₀} ∘ x : ( ▸ ⊤). The restriction f|_Θ of f : (A, ⟦p⟧, B ▸ T) is f with p ∘ ∗ in the middle slot. Any two multimaps ( ▸ ⊤) are joined, so the choice of ∗ does not matter.
3. (shape) with A and B empty, T := I₀ and ϑ := x gives r : ⟦p⟧ → I₀ with r ∘ p ∘ ∗ ≡ x. Let u := r ∘ p : ⊤ → I₀.
4. u ∘ !_{I₀} ∘ x ≡ u ∘ ∗ ≡ x, so u ∘ !_{I₀} is an endomorphism of the first structure I₀, and it is ≡ 1. Also !_{I₀} ∘ u ≡ 1, since ⊤ is last. ∎

*Cross-check.* `ordinary-math.md` Theorem 6.4 has a model 𝒢 that refutes (A1). There I₀ is (⊤, ∅, ∅, …) and ⟦p⟧ is the constant family ⊤, so there is no map ⟦p⟧ → I₀, and (shape) at a point fails too. So "(A1) is a real assumption" was right, and the assumption is made twice: 𝒢 is no model of the present kernel without (A1) either.

*It is not only a coincidence.* (shape) says: a k-cell between multimaps is a multimap with one more input ⟦Dᵏ⟧. (A1) is this sentence at k = 0. The coordinator's question was whether (A1) belongs with the coherence rule. It does not. It belongs with (shape), so neither the operation nor a unit case of the coherence rule is needed. (C1′) is then the only rule about products, and "one statement for all n" is not needed to explain a second one.

### 1.2 The core without linear expressions in μ-form

**The present reason for the grammar.** A last structure may have a source S(X) that is linear, and S may be μ(Y; Δ′) with Δ′ made of operations and inversions. The only wanted source of this kind is |W|, for the core and the (∞,k)-core.

**Another description of the core.** Core(Y) is the last groupoid with a map to Y:
```
Core(Y) := ∀( e : X → Y;  c : src ≡ tgt,  |c| ≡ ev  over the universal arrow of X )
```
The two entries are the datum "X is a groupoid" on the carrier. A first signature may already have this datum on a sort, which is how |W| is written. So both |W| and Core(Y) are the same entries, once first and once last.
- *What it gives.* That Core(Y) is a groupoid is part of (form). That every map from a groupoid to Y factors through it is (lift), and uniqueness is that of (lift). Now both are derived from |W|. That ι is monic is derived as before, from (eqv).
- *Is it the same object?* Yes. A map |W| → Y is a map from W into the last groupoid over Y, since W → |W| is first among maps to groupoids.
- *Soundness.* The last structure exists when structures are closed under colimits computed on the carrier. Groupoids are closed under colimits in Cat_ω. This is the same fact that the inversion clause uses now (`core-and-points-operations.md` §2C: "the clause and the closure are the same statement").
- *Superseded 2026-12-23: no grade is allowed on a last carrier any more; Core(Y) is the last structure with entries k, k′ (`signature-places.md` §3, `rocq/Core/CoreCan.v`).* *Condition to state.* In a last signature, the datum `grpd_k` is allowed on the carrier. For k ≥ 2 this gives the (∞,k)-cores.

**What is then left of "linear".** A source list (S₁, …, Sₙ) has one linear entry and objects over Γ beside it. So A ⊗ X and X ⊗ A are the lists (A, X) and (X, A), and need no mention. A × X is N ×_P X at P = ⊤ and N = A, and every A → ⊤ is a fibration. So:

> a linear expression is X, or N ×_P X for a fibration N → P and an earlier entry X → P.

*What is lost.* Sources that nest these, such as |A ⊗ X| or A × |X|. Take a source L₁(L₂(X)). Maps L₁(–) → T are maps into the last structure R := ∀(L₁(W) ▸ T). So the entry can be replaced by one with source L₂(X) and target R. This is a sketch: a cell entry between two operations with different nestings has to be moved along too. No row of `wanted-results.md` uses a nested source. The function objects, the map objects of (DESC-maps), [D, X] and the loci use X or N ×_P X only.

*Inversions at a cell of a general pasting context* have no use that I could find. Only the k-disk occurs.

### 1.3 One groupoid datum

The sheet has two forms:
- (i) s : [⟦Dᵏ⟧, C] → [⟦Dᵏ⁻¹⟧, C] and ε : d ∘ s ≡ 1, for `grpd_k` in general;
- (ii) c : src ≡ tgt and |c| ≡ ev over the universal arrow, for k = 1 and as an inversion.

(ii) is an element of **Inv(ev_k)**, where ev_k is the universal k-cell of C. This notation is on the sheet already, in §4. So:

> C is `grpd_k` if its universal k-cell is invertible: Inv(ev_k).

- *Equivalent.* From (ii), put s := src, and c with |c| ≡ ev joins ev to an identity, by contraction. From (i), ev ≡ d(s) is an identity, so it is some |c|.
- *What goes:* the table row with s_C and ε_C, the entries s_X and ε_X on a sort, and the remark that the two forms agree.
- *Relative data.* For p : X → B the sheet says that a cell u of X is invertible as soon as p u is, and calls it a relative datum (s, ε) with its own closure rules. Contract the inverse of p u. Then u is a vertical cell. So the relative datum is Inv of the universal **vertical** k-cell of X over B. It is a pair of plain entries again. The closure facts are lemmas and need no place in the text of the rule.
- `trunc n` stays as it is: Inv(δ_n), with one equation. It is a definition and not a rule.
- The sentence "X itself, and μΔ, carry an object datum only when X is unbased or its base carries it" is a remark, and can go.

### 1.4 (img) without the datum of G

(img) asks for g : G → L, the `grpd_1` datum of G, and Inv(G → G ×_{Core(L)} G). The kernel already needs the datum to form ⟨g⟩ : G → Core(L). State it with g₀ : G → Core(L) in place of g:
```
(img)   L, G : ⋆,   g₀ : G → Core(L),   i : Inv(G → G ×_{Core L} G)      ⟹   Inv(G → Core(Img(ι ∘ g₀)))
```
> **Lemma.** If g₀ : G → K is monic and K is a groupoid, then G is a groupoid.

*Proof.* Let a : x → y be the universal arrow of G, with parameter V := [I, G]. K is a groupoid, so there is c : g₀ x ≡ g₀ y with |c| ≡ g₀ a. As g₀ is monic, c lifts to c′ : x ≡ y with g₀ c′ ≡ c. Contract c′. Then a is an arrow x → x with g₀ a ≡ 1. So a and the constant arrow at x are two maps V ⊗ I → G that agree after g₀. Hence they are joined. ∎

The map G → Core(Img) needs the datum, which the lemma supplies.

### 1.5 (shape) at disks

The wanted reading of (shape) is about cells: a k-cell between multimaps (A, B ▸ T) is a multimap (A, ⟦Dᵏ⟧, B ▸ T). With this for every k ≥ 0, currying carries cells to cells. A Θ-diagram in (A, –, B ▸ T) then becomes one in the maps ⊤ → A\T/B, and ⟦Θ⟧ is the first structure for those. So (shape) for a general Θ follows. *Boundaries that are composites or refl,* as in Sⁿ: uncurrying is composition with the evaluation multimap, so it carries composites, refl and cells of type ≡ to the same up to coherence, and the next cell is moved along these cells. The disks are numerals here, so this is one rule for each numeral k, as (coh) is for each context.

Item 1 uses k = 0.

## 2. Descent in the form of the other comparison rules

> **Reading path:** the present form of descent is [`descent-is-effectivity.md`](descent-is-effectivity.md). This section is kept because the sheet cites its Theorem at T = ≡ for (DESC-maps).

(C1′), (img) and (cells) all say that a canonical map is invertible. (DESC) instead produces a new object, glue, with three cells that tie it to its data. The object is not new. For T = ≡ universality gives E ≃ E_B ⊔_{E_A} E_C, a colimit that the kernel has.

**The form.** For T = ≡ let S := B ⊔_A C. For T = → it is enough to take the cylinder S = A ⊗ I (see the end of this section).
- **(universal)** For F : Fib(S), the comparison from the colimit of its restrictions to E is invertible: Inv(E|_B ⊔_{E|_A} E|_C → E). At T = → the colimit is the collage ((A ⊗ I) ×_A E₀) ⊔_{E₀} E₁ along the transport.
- **(effective)** For data F_B, F_C, e as in (DESC), let E be that colimit of the totals. Then E → S has a fibration structure, and the canonical maps E_B → ι_B*E and E_C → ι_C*E are invertible.

This is descent as it is usually stated for ∞-topoi. It is also Rule 4 of `rules-from-wanted-results.md` §1, written before I had read the sheet. Both are taken for cocartesian and for cartesian fibrations, as now.

*From the present rules.* (universal) is Lemma U (`descent-and-what-it-gives.md` §5), and the collage lemma of `universality-new-kernel.md` §5.1 at →, which is unread. (effective) follows from it at F := glue.

> **Theorem.** At T = ≡, (universal) and (effective) give (DESC) and (DESC-maps).

*Proof.* (DESC) is (effective), with ζ the cell of the pushout. For (DESC-maps) let E, E′ be fibrations over S, with a parameter W, which stands beside E and goes through as (W, E ▸ E′).
1. *Maps over S.* By (universal), a map m : E → E′ over S is a pair of maps m_B, m_C over B and C with a cell over A, uniquely.
2. *Transport is preserved by m if it is by m_B and m_C.* This is the only step that is not formal, because an arrow of S need not be known to be a composite of arrows of B and C.
   - For a map m over a base X put Cyl(m) := (E × I) ⊔_{E × 1} E′, over X × I. If m preserves transport, this is a fibration, with ends E and E′ and with transport m along I. Along X it is Proposition B of `lost-results-still-wanted.md`. Along I it is (effective) at → over ⊤. The two transports commute since m preserves the first, and [I, X × I] = [I, X] × [I, I], so they compose to one over X × I.
   - So Cyl(m_B) and Cyl(m_C) are fibrations over B × I and C × I, and they agree over A × I. By (effective), their pushout K is a fibration over S × I with these restrictions.
   - Colimits commute, and by (universal) for E and E′ the pushout K is Cyl(m).
   - Over S × 0, K is E, and over S × 1 it is E′, by (universal) for the restrictions of K to the ends.
   - Let n : E → E′ be the transport of K along I. It preserves transport over S, because the squares of S × I are of type ≡.
   - The arrows E × I → K compare n with m by a vertical cell n ⇒ m. It is invertible over B and over C, since there it compares m_B with the transport of Cyl(m_B). By (universal) for E it is invertible. So n ≡ m, and m preserves transport.
3. So Fib(F, F′) is the pullback that (DESC-maps) names. ∎

*At T = →* the sketch that stood here was wrong. The proof is in `descent-comparison-form.md`. It changes the statement: the total object is E₀ ⊗ I with its vertical squares inverted, glued to E₁; (effective) also says that the transport is the given map.

*What it changes.* The kernel would have only comparisons besides the coherence rule, (eqv) and the rule for universal objects: (C1′), (img), (cells), (universal), (effective). Each says that a map which the kernel can already write down is invertible. The last also gives a fibration structure, which is a property. The canonicity proof is written for the present form, so the change is worth making only if the proofs of Theorem R and canonicity carry over. 

**Two smaller facts about descent.**
- *The span at T = → is a convenience.* B ⊔^→_A C is the pseudo pushout of B ⊔ C ← A ⊔ A → A ⊗ I. So (DESC) at → is needed only for the cylinder, A = B = C, and the rest is (DESC) at ≡. The general form has fewer cases to read, so I would keep it.
- *The cartesian images* are used in (COLL′), in the localisation of families and in the Kan extension. Whether they follow from the others is not known. They are the one place where the kernel states something twice.

## 3. Every rule, with the result that fails without it

| Rule | Fails without it | A case of another? |
|---|---|---|
| (coh) over globular and planar contexts, with contraction | composition, identities and units. The other laws follow from these with the other rules (`associativity-from-connection.md` §0, 2026-12-29) and are kept for uniformity | no. One rule |
| the general case of (coh′), types with other formers | moving a structure along A ≡ B when its type mentions an opaque object o[A] | partly. For a *map* o[a], (nat) at a signature without carriers gives o[a] ≡ o[b] from a ≡ b. For an object o[A] it does not. So it stays, and the overlap is a theorem |
| (coh-β) | computing after a move along refl | no |
| (eqv) | moving a monoid along an equivalence that a user proved; that Core(Y) → Y is monic | **no**, see below |
| (form), (lift), (unit) | every limit, function object, ℕ, free object | no |
| (nat) | two constructions that agree in the free model agree in every model, through opaque definitions | no |
| (nat-β) | canonicity with an opaque definition (`rules-from-wanted-results.md` §6.2) | no |
| the base t of a first signature | the full image, images, truncation of a family | no. Without it the rule is false |
| a carrier in the target of a last signature | streams | no |
| several carriers | mutual induction; the quotient of §4.10 of `descent-and-what-it-gives.md` | no |
| μΔ′ inside covariant expressions | (nat) for a term such as X → List(X) | in a *source* of an entry it can be replaced by further carriers. That would need two grammars in place of one, so it stays |
| (shape) | lax squares are classified by commas; weakening (§1.1) | no |
| (A1) | weakening | **yes**, (shape) at a point |
| (C1′) | a functor of two variables is a functor on the product | no, by the model 𝒬 of `product-comparison.md` |
| (img) | an object of a full subcategory has the property | no, by the model of `img-is-independent.md` (read) |
| (cells) | a map that is an equivalence on cells of every dimension is one; fully faithful and essentially surjective | not known. No proof found, and a model without ⊗ refutes it |
| (DESC) | ΩS¹ ≃ ℤ, disjoint coproducts, quotients | no |
| (DESC-maps) | the same, since encode–decode needs maps | not a case, but it can be stated as (universal), §2 |
| opaque definitions | no result. They serve replacing a body without checking its uses again | no strength |

**(eqv) in more detail.** The rule covers a, b objects, arrows, and multimaps, in every gap.
- *It is an assumption.* Take ω-categories in which the space of cells of each dimension is given separately and need not match the invertible cells (flagged, or not complete). *In every dimension:* if only the objects are treated so, (img) fails with the present core (`reviews/what-could-still-go-3a-present-rules-check-2026-12-23.md` V-3). The limits and first structures exist, a map is an equivalence iff it is one on cells, and (eqv) fails. So (cells) does not give it.
- *Its cases.* A k-cell with k ≥ 2 is an arrow between maps into an object of cells with fixed ends, and an inner gap curries to the last one. So two cases carry the rule: a and b objects, and a and b maps. Neither gives the other as far as I can see. One statement for every type of cells is shorter than two cases, so no clause goes.
- *Another form,* for maps only: the free arrow with inverse data is contractible, Inv(μ(X; a, b, t, s, s′, l, r) → ⊤). It is a comparison like the others, and (shape) gives (eqv) between maps from it. The case of objects would still need its own rule, so nothing is gained.
- *Two inverses s, s′* are needed so that the premise is a property.

**Clauses that serve only other clauses.** The nested grammar serves |W| (§1.2). The relative datum serves the sorts over a base (§1.3). The datum of G serves the statement of (img) (§1.4). The displays of contraction lists and orders serve decidability, and stay. I found no others.

## 3a. Second audit, on the sheet of the evening

*2026-12-23, at the coordinator's request, after (lift) covers arrows into a limit, Fib(X) is given by lifts, and descent is (universal) and (effective). **Read and holds** (`reviews/what-could-still-go-3a-check-2026-12-23.md`). Its three write-ins are made below, and the proof under M3 that it asked for is new and unread. Left out, as others work on them: (universal) at ≡ (`universality-from-last-structures.md`) and the second sign of descent.*

### Result

*For the present eleven assumptions the table of verdicts is in `reviews/what-could-still-go-3a-present-rules-check-2026-12-23.md`. It agrees with the one here except at (nat), and it adds (unit), (unit-β) and (eqv).*

| Rule or clause | Verdict | By |
|---|---|---|
| **(prod) at n ≥ 3** | **goes.** It follows from n = 2 | proof 1 |
| (prod) at n = 0 | stays (corrected) | model 𝒢, below |
| (prod) at n = 2 | stays | model 𝒬 |
| **(nat) at cells** | **goes as a rule.** It is (nat) at maps, read through (shape). It stays as the definition of h_c | proof 2 |
| (nat) at maps | stays. With an unknown term, a model separates it from the other rules, as far as they can be stated without it. For terms whose body is visible each instance is derivable (`naturality-from-bodies.md`, read). Uniqueness now comes from (unit). (nat) is needed to write the type of a morphism, and for opaque terms | M1 refutes (unit) as well (`reviews/what-could-still-go-3a-present-rules-check-2026-12-23.md` V-1) |
| (nat-β), (coh-β), and (unit-β) | stay, and give no equation between maps or objects that a user sees | model M2, and V-2 of the same review |
| (arrow) (before: (tensor), which is equivalent) | stays. No case j ≥ 1 follows from the other rules and cases | the models 𝒦ₙ, `tensor-rule-independence.md` §1a, `reviews/free-arrow-check-2026-12-23.md` §4 |
| (cells) | stays | the model 𝒩 of `cells-and-ghost-disks.md` §2.7, ω-categories with marked cells (read). *Since S137 the rule is (fill), which gives (cubes), so 𝒩 still separates it. On (cubes), the rule of S131:* the cubes I^{⊗k} have the least marks, so f : I → I^t is an equivalence on cubes and not invertible. (Also by the equivalence of (cubes) and (cells) over the other rules, which hold in 𝒩.) 𝒩 is closed under the mirror, since its marks on ⊗ are symmetric (x or y marked), so the two-sided rules hold in it by S.6 of `kernel-soundness.md` |
| (img) | stays. In the ω-categories where idempotents split, every other rule holds and a full image gains the retracts of its objects | `img-is-independent.md` (read) |
| (effective) at ≡ | stays | model M3, gaunt ω-categories |
| (effective) at → | stays | model M5, spaces. (M4 refutes (img) as well, since the core is written on X ⊗ I) |
| its clause on the ends | stays. **It is the only place where the kernel says that ⟦D¹⟧ is not ⊤** | model M5, spaces |
| its clause "m is a lift" | **stays, and (universal) at → goes.** Each follows from the other | `cells-and-ghost-disks.md` §3, `descent-is-effectivity.md` §3 |
| (universal) at → | **goes.** Derived from (effective) with its last clause | `descent-is-effectivity.md` §3 |
| (eqv), (shape), the base t, coinductive objects, the datum on a carrier | stay, as in §3 | §3 |

So the audit removes two pieces of text and no strength. The operation symbols are then: (prod) at no object and at two, (img), (cells), (effective).

*Correction, 2026-12-23 ("Make the kernel uniform in CaTT style"): **n = 0 stays.** §1.1 reads a point of ⟦Θ⟧ as a map p : ⊤ → X. The sheet of the evening places the points as multimaps x : ( ▸ X). Then ⟦p⟧ is I itself, (shape) at a point says only that an input I can be added and removed, and it says nothing about ⊤. The model 𝒢 of `ordinary-math.md` Theorem 6.4 (families indexed by ℕ, with ⊗ adding degrees) satisfies the present sheet without (prod): ⟦Θ⟧ sits in degree 0, so A ⊗ ⟦Dʲ⟧, the arrow clause, Fib(X), descent, ℕ, the family of all disks D and (cells) are computed in each degree. There I = (pt, ∅, …) is not ⊤. So the assumption about products is (prod) at n = 0 and n = 2. Proof 1 below holds for n ≥ 3, and the rest of the audit is not affected.*

*For the rules that are new since, (tensor) and (nat) by contraction,* see [`tensor-rule-independence.md`](tensor-rule-independence.md): (tensor) is independent of the other rules, and no finite set of pairs of dimensions is enough (read, descent at ≡ included). Every rule has a wanted result (read).

*Settled since:* (universal) at → is a theorem, and so are "m is a lift" and the second variance. Descent is one rule with two clauses (`descent-is-effectivity.md`, `descent-one-rule.md`).

### Proof 1. (prod) at two objects is enough

> **Proposition.** (prod) at n = 2 gives (prod) at every n ≥ 1.

*Proof.* n = 1 is formal. Let n ≥ 3, and let m : (A₁, …, Aₙ ▸ Z) have mix(P|Q) at every cut. Put B := Aₙ, and let Z^B := ∀(e : W × B → Z).
1. *The last cut.* By (prod) at (A₁ ⊗ … ⊗ Aₙ₋₁, B), the condition at the cut before B makes m a map (A₁ ⊗ … ⊗ Aₙ₋₁) × B → Z. That is a multimap g : (A₁, …, Aₙ₋₁ ▸ Z^B).
2. *The other cuts.* Let P|Q be a cut of A₁, …, Aₙ₋₁. The mixed cell of g there is a 2-cell into Z^B, that is a map (V ⊗ ⟦D²⟧) × B → Z. By (prod) at (V ⊗ ⟦D²⟧, B) it is a cell into Z with B beside it, whose mixed cells against B are invertible. As a cell into Z it is part of the mixed cell of m at P | Q, B, so it has an inverse there. The inverse has the same property against B, since a square with two inverted sides is invertible if the first one is. So the inverse is a 2-cell into Z^B, and g has mix(P|Q). *This uses that the map from Z^B to the multimaps (U, B ▸ Z) is full on cells of type ≡:* in U ⊗ B with the mixed cells inverted, x ⊗ j is invertible when j is. It is not full on directed cells, and the step does not need that. Also, mix(P|Q) contains Inv of the naturality cells in the parameter, so the higher mixed cells against B are inverted too.
3. By induction g is a map A₁ × … × Aₙ₋₁ → Z^B, so m is a map A₁ × … × Aₙ → Z. Each step is an equivalence, also on cells of type ≡. ∎

*(prod) at n = 2 does not follow,* also from the present rules. The model 𝒬 of `product-comparison.md` §1 (sequences of ω-categories, with ⊗ adding degrees) computes [⟦D¹⟧, X], commas, last structures and A ⊗ ⟦Dʲ⟧ in each degree. So the clause for arrows into a limit, Fib(X) by lifts, (universal) and (effective) hold there because they hold in each degree. And y(1) ⊗ y(1) = y(2) is not y(1) × y(1).

*What the source A × X gives (a heuristic; the result itself is proved by 𝒬).* That it is allowed in a last structure says that A × – preserves colimits. P(A, –) does too. If every W were a colimit of objects K ×_ℕ D for groupoids K, the comparison P(A, W) → A × W would only have to be tested at those. That density is not on the sheet, and (cells) does not give it, since it tests a map on the cells of its target. The disks are no problem (`one-comparison-principle.md` §3). What is left is a statement about A and a groupoid, and 𝒬 refutes it already for two sets. So the new clause, which speaks about disks, cannot help.

### Proof 2. (nat) at cells

Let c : a → b be a k-cell between multimaps (S₁, …, Sₙ ▸ T) over Γ, Δ. By (shape) it is a multimap ĉ with one more input ⟦Dᵏ⟧, and ĉ is a term over Γ, Δ. (nat) at ĉ gives ĉ[σ] ; T(h) ≡ (S(h), 1) ; ĉ[τ]. Restrict this to the generators of ⟦Dᵏ⟧. At the ends it is a cell between a[σ] ; T(h) and S(h) ; a[τ], and the same for b. At the top cell it is the second line of (nat), with these cells in place of h_a and h_b. For c : a ≡ b use the free invertible cell. ∎

*One point.* The second line is stated with h_a and h_b as the sheet computes them, by composites at composites and by nat only "in every other case". The cells from ĉ and these are joined, by (nat) at the restriction maps and (unit), and the join is one more move along ≡. So the line is a definition: h_c := the cell from ĉ, moved. The sheet says already that it has no strength. It can say that it is not a rule.

*(nat) and (lift) at arrows do not overlap.* (nat) moves a fixed term along a morphism h between two structures, whose cells have type ≡. (lift) at an arrow makes a directed cell between two maps into one object. Neither has a conclusion of the other's form.

### The models

**M1, without (nat), for the older (unit).** *With the present (unit) this is no model of the other rules: (unit) gives [τ] ≡ h for every morphism h : υ → τ, and here h is free on the second copy. Without the exception for υ below, it is a model of all rules but (unit) (`reviews/what-could-still-go-3a-present-rules-check-2026-12-23.md` V-1).* Take Cat_ω, and interpret the first structure of (X, z, s) as U := ℕ ⊔ ℕ, with z in the first copy and s the successor on both. Let [σ] : U → A send the first copy to the iterates of σ_z, and the second copy also, except that [σ] is the identity if σ is joined to υ. This is a function on the space of structures, since (U, υ) has no automorphisms. So (form), (lift) and (unit), which at this signature is [υ] ≡ 1, hold. (nat) fails at c := [–], and U is not ℕ. All other formers are as usual. So **uniqueness of maps out of a first structure comes from (nat).** (unit) alone gives only one instance of it.

**M2, without (nat-β) or (coh-β).** *For the rules as they are now, with (unit-β), the readings are in `reviews/what-could-still-go-3a-present-rules-check-2026-12-23.md` V-2 (read).* Both rules state one more cell about a term whose type is all that the other rules know of it.
- Let Δ := (X, x : ⊤ → X, l : x ≡ x) and c := x. Interpret nat_c(h) as l followed by the usual cell. This has the right type and is natural, so every other rule holds, and nat_c(1) is l, not the unit.
- *It does not follow from the functoriality of nat.* (nat) at the term nat_c gives nat_c(g) · nat_c(v) ≡ nat_c(1) · nat_c(g ; v), and no more. The model satisfies this.
- For (coh-β), take the instance of (coh′) that moves d : a ≡ a along c : a ≡ b, and interpret its value as refl_b.
So they are needed to compute, and that is their reason (`rules-from-wanted-results.md` §6.2).

**M3, without (effective) at ≡: gaunt ω-categories,** those in which every invertible cell is an identity. The space of cells of each dimension is then a set. Let ⊗, first structures and ⟦Θ⟧ be those of Cat_ω, reflected.
- *Closed structure.* Maps into a gaunt object form a set. So the residuals, function objects and Π_Z of `universality-from-last-structures.md` with a gaunt target are gaunt, and the reflection is compatible with ⊗, × and pullback along a fibration. Hence (shape), last structures with every linear source, and (prod) hold.
- *Descent at → holds.* If A is gaunt, so is A ⊗ I. Its ends are A, and by Lemma 5 of `descent-comparison-form.md` its crossing arrows from x to y are pairs x → m → y, so a pullback of gaunt objects. A fibration with gaunt base and gaunt fibres has a gaunt total object. So L(h) is the one of Cat_ω, and (universal) and (effective) at → hold because they hold there.
- (eqv), (lift) at arrows (the objects ⟦D¹ ⊗ Dʲ⟧ are gaunt), (img) and (cells) hold.
- *(universal) at ≡ holds, the same argument in lemma form.* [Added by "Prove the whole kernel sound"; G-1 of `reviews/what-could-still-go-3a-check-2026-12-23.md`. The bullet above is the same proof (`reviews/cells-and-ghost-disks-check-2026-12-23.md`, GD-3).] Let S′ be the Cat_ω pushout and η : S′ → S := L(S′) the unit, and let p : E → S be a fibration in M3. By descent in Cat_ω, E′ := E ×_S S′ is the Cat_ω pushout of the restrictions of E, and those restrictions are the same as for E. So L_≡(t) = L(E′), and it suffices that E′ → E is an L-equivalence.
  > **Lemma G.** Let S be gaunt, p : E → S a fibration, and η : S′ → S an L-equivalence. Then E ×_S S′ → E is an L-equivalence.

  *Proof.*
  1. p is exponentiable, since pullback along a fibration has a right adjoint (Loubaton arXiv:2406.05425 Thm 3.2.3.15, read in PR 3243).
  2. For Z gaunt, let R := Π_p(E × Z → E) → S. So maps X → R over S are the maps E ×_S X → Z.
  3. *R is gaunt.* Map(Dⁿ, R) → Map(Dⁿ, S) has a discrete base, and its fibre over σ is Map(E ×_S Dⁿ, Z). That fibre is discrete, since an invertible cell between maps into a gaunt object has identity components and identity naturality cells.
  4. So Map(E ×_S S′, Z) = Map_S(S′, R) = Map(S′, R) ×_{Map(S′, S)} {η}. Since R and S are gaunt and η is an L-equivalence, this is Map(S, R) ×_{Map(S, S)} {1} = Map(E, Z). ∎

  Only exponentiability of p and gauntness of S and Z are used.
- *(effective) at ≡ fails.* The pushout of ⊤ ← ⊤ ⊔ ⊤ → ⊤ is S¹, and here it is ⊤. Glue the set {0, 1} with itself by the identity and the swap. The pushout L of the totals is ⊤, over ⊤. It is a fibration, but its fibre is not {0, 1}. ∎

This is the expected place: it is the rule that gives ΩS¹ ≃ ℤ. The model shows that nothing at → gives it, although A ⊔^≡ is a localisation of A ⊔^→.

**M4, without (effective) at →: (∞,1)-categories with ⊗ := ×.** It is checked for the older text in `reviews/cells-of-structures-design-check-2026-12-23.md` §2. (universal) at → holds in it, since the transport of a fibration over A × I is a map of fibrations.

*With the core of the present sheet, M4 is no model of the other rules.* There Core(Y) is the last X over Y with X ⊗ I → X × I invertible, so in M4 Core(Y) = Y. Then (img) fails: the inclusion of the two points in I is monic, and its full image is I. This costs nothing, since M5 below shows the same independence.

*The other models with the present core* (2026-12-23, "Find what was smuggled into the kernel", argument level, read in `reviews/what-could-still-go-3a-present-rules-check-2026-12-23.md`, and holds):
- **M5:** every object is a groupoid and ⊗ is ×, so Core(Y) = Y, as it should be. Nothing changes.
- **M3, and the model where idempotents split:** (effective) at → holds, so (core-grpd) gives that the new core is the old one.
- **𝒦ₙ** (`tensor-rule-independence.md` §1a): the core is written with I, ⊗, × and maps, which are those of Cat_ω. So it is the core of Cat_ω, also at n = 1, where the proof of (core-grpd) through (tensor) is not available.
- **𝒩** (`cells-and-ghost-disks.md` §2.7): if X ⊗ I → X × I is invertible, the underlying X is a groupoid, and then all its cells are marked. So the core is the space it was.
- **𝒬:** I is constant, so X ⊗ I, X × I and the core are computed in each degree.
- **𝒢:** (prod) at n = 0 fails, and the map X ⊗ I → X × I is made with it. So the core, and with it the types of (img) and (cells), cannot be written before (prod) at n = 0. The model shows that this case does not follow from the rules that can be stated without it.

**M5, spaces: every object a groupoid, ⊗ := ×, ⟦D¹⟧ := ⊤.** This satisfies every rule except one clause.
- A lax cell is a cell of type ≡, and every map is a fibration. (coh), (eqv), (shape), (lift) at arrows, (prod), (img) and (cells) hold, and so do (universal) and (effective) at ≡, by descent for spaces.
- At →, A ⊗ I = A and L(h) = E₁. So (universal) holds. In (effective), L(h) → A is a fibration, and m is a lift. **But E₀ → ι₀*L(h) is h, and it is invertible only if h is.** ∎

So the clause on the ends is what says that there are arrows with two different ends. No other rule excludes that all objects are groupoids. That is one more reason to keep (effective) in this form: the assumption that arrows exist can be read off.

### What is open

**(cells).** The question was whether it follows now that all tensors of disks are known.
- *What changed.* The disks in (cells) are the disks ⟦Dᵏ⟧. So its premise now says what a user reads: every cell of Y comes from one of X, in every dimension, in families over groupoids.
- *Why that does not prove it.* To build Y → X one needs a way to map out of Y by giving values on its cells. The clause for arrows says how to map *into* a limit, and how to map out of a free object on finitely many cells. For a general Y the claim "a map out of Y is given by its cells" is (cells) itself. The induction over ℕ still runs in the wrong direction (`one-comparison-principle.md` §4.1).
- *The world without (cells)* there has an object G ≃ ΣG, a disk without a bottom dimension, and no ⊗. The clause says nothing about such a G, since it speaks of the finite disks only. To make it a model of the kernel one has to build G ⊗ I. The formula for the cylinder of a suspension gives an equation for it, G ⊗ I in terms of Σ(G ⊗ I), and one would add a solution as G was added. That this gives a closed tensor with descent is not shown.
- So the status is as before: an assumption, with a wanted result, and I expect a model without it. *Since then:* what (cells) excludes is made precise, and there is a model with a closed Gray tensor in which (cells) fails, and a model where descent at → holds, (cells) fails, and descent at ≡ fails (`cells-and-ghost-disks.md` §§2.5, 2.6, read). **Then a model of all the other rules** (§2.7 there, read). So (cells) does not follow, and it stays for its result.

**(universal) at →, from the other rules.** *(Settled since: it is derived in `descent-is-effectivity.md` §3. What stands here is the first attempt.)* Let F → A ⊗ I be a fibration with transport t. By (effective), L(t) is a fibration with the same ends, and can : L(t) → E is an equivalence on the ends. A map of fibrations that is an equivalence on fibres is an equivalence, by (img) and (cells). So what is missing is that can preserves transport along crossing arrows. For the free fibration (x, 0) ↓ S this says that every crossing arrow w is joined to the arrow j(w) that L(t) assigns to it. The rules give a directed cell w → j(w), and j(j(w)) ≅ j(w), but I see no inverse. At A = ⊤ the question is whether Hom_I(0, 1) is ⊤, where one gets that c is both first and last in it.

**"m is a lift", from the other clauses of (effective).** *(Settled since: it follows, with (universal) at →, `cells-and-ghost-disks.md` §3. What stands here is the first attempt.)* Let v : t(e) → h(e) be the comparison, so m ≅ ℓ ; v. The map ρ : L(h) → E₁ that is h on E₀, 1 on E₁ and an identity on m gives w := ρ(ℓ) : h(e) → t(e) with w ; v ≅ 1. For the other composite, the cell 1 → i₁ ∘ ρ on L(h) gives a *directed* 2-cell between 1 and v ; w. So if 2-cells are invertible, v is invertible and the clause follows. In general a directed 2-cell is left over.

**The clause for arrows into a limit, with descent at →:** ledger S113.

## 4. Items

| Item | Owner |
|---|---|
| A reading of §1.1 and §1.4, then the change of the sheet, chapter 8 and chapter 6 | reading: requested from the coordinator. Text: "Make the kernel uniform in CaTT style" |
| §1.2 and §1.3: soundness, naturality and canonicity of last signatures with `grpd_k` on the carrier, in place of the inversion clause | requested from the coordinator, with the owners of those proofs |
| §2 at T = →: a reading of `descent-comparison-form.md` | done, "Extend classifiers and fibration colimits" |
| §3a: a reading | done |
| §3a: (prod) stated for two objects, (nat) at cells as a definition, on the sheet and in chapters 6, 8 and 9 | "Make the kernel uniform in CaTT style", after the reading |
| §3a: (cells) with ⊗ and descent | this thread (`cells-and-ghost-disks.md`) |
