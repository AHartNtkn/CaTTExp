# What could still go from the kernel

*2026-12-23, ledger S109. By "Find what was smuggled into the kernel", at the coordinator's request. An audit of `spec/kernel-summary.md` after the first-or-last rule, (img) and (cells), and descent as two operations were in. It starts again from `wanted-results.md`, and does not take the choices of the same day as settled. Argument level, **unchecked** except §1.1, which holds (`reviews/a1-from-shape-check-2026-12-23.md`; it asks for one sentence in (shape)). I = ⟦D¹⟧. This thread proposed several of the present rules, so a reader should look hardest at §3.*

Three questions for each rule: which wanted result fails without it; is it a case of another rule; is there a clause that exists only so that another clause can be stated?

## 0. The list

| | What could go | Why | Confidence |
|---|---|---|---|
| 1 | **(A1)** | it is (shape) at the diagram with one point | proof in §1.1, short |
| 2 | **the nested grammar of linear expressions**: μ(Y; Δ′) as a source, inversions at a cell of any pasting context, A ⊗ –, – ⊗ A and A × – | Core(Y) is *the last groupoid over Y*, so \|W\| need not be a source. Then a linear expression is X or N ×_P X | §1.2. The rewriting of nested sources is a sketch |
| 3 | **one of the two groupoid data**, and the separate notion "relative datum" | "every k-cell of C is invertible" is Inv of the universal k-cell. No second form is needed | §1.3 |
| 4 | **the `grpd_1` datum of G in (img)** | it follows from the premise that G → Core(L) is monic | proof in §1.4 |
| 5 | **general Θ in (shape)** | disks are enough | §1.5, sketch |
| 6 | **glue as a new object, and the map objects of (DESC-maps)** | the glued total is a colimit the kernel already has, and descent is two comparisons about it | §2: proved for T = ≡ (checked). For T = → proved from one more closed fact and the lax square (S113), `descent-comparison-form.md` (unread) |

Items 1 to 5 remove one rule and several clauses, and lose no result. Item 6 is a restatement, of the same strength if one closed fact about ⟦D¹⟧ and the lax square (S113) are added or derived. It gives descent the same form as the other comparison rules, and removes the notions Map_Y(G, G′), Fib(G, G′), P and ζ from the text of the rule. Nothing on the sheet was found that no wanted result needs, apart from these.

## 1. What can go now

### 1.1 (A1) is (shape) at a point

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
- *Condition to state.* In a last signature, the datum `grpd_k` is allowed on the carrier. For k ≥ 2 this gives the (∞,k)-cores.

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

*At T = →* the sketch that stood here was wrong. The proof is in `descent-comparison-form.md`. It changes the statement: the total object is E₀ ⊗ I with its vertical squares inverted, glued to E₁; (effective) also says that the transport is the given map; one closed fact is used, that ⟦D¹⟧ has one arrow from 0 to 1; and the lax square of ledger S113 is used, which is open for the present rules too.

*What it changes.* The kernel would have only comparisons besides the coherence rule, (eqv) and the rule for universal objects: (C1′), (img), (cells), (universal), (effective). Each says that a map which the kernel can already write down is invertible. The last also gives a fibration structure, which is a property. The canonicity proof is written for the present form, so the change is worth making only if the proofs of Theorem R and canonicity carry over. 

**Two smaller facts about descent.**
- *The span at T = → is a convenience.* B ⊔^→_A C is the pseudo pushout of B ⊔ C ← A ⊔ A → A ⊗ I. So (DESC) at → is needed only for the cylinder, A = B = C, and the rest is (DESC) at ≡. The general form has fewer cases to read, so I would keep it.
- *The cartesian images* are used in (COLL′), in the localisation of families and in the Kan extension. Whether they follow from the others is not known. They are the one place where the kernel states something twice.

## 3. Every rule, with the result that fails without it

| Rule | Fails without it | A case of another? |
|---|---|---|
| (coh) over globular and planar contexts, with contraction | composition and all its laws | no. One rule |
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
| (img) | an object of a full subcategory has the property | open (`reviews/img-derivability-2026-12-23.md`) |
| (cells) | a map that is an equivalence on cells of every dimension is one; fully faithful and essentially surjective | not known. No proof found, and a model without ⊗ refutes it |
| (DESC) | ΩS¹ ≃ ℤ, disjoint coproducts, quotients | no |
| (DESC-maps) | the same, since encode–decode needs maps | not a case, but it can be stated as (universal), §2 |
| opaque definitions | no result. They serve replacing a body without checking its uses again | no strength |

**(eqv) in more detail.** The rule covers a, b objects, arrows, and multimaps, in every gap.
- *It is an assumption.* Take ω-categories in which the space of objects is given separately and need not match the invertible arrows (flagged, or not complete). The limits and first structures exist, a map is an equivalence iff it is one on cells, and (eqv) fails. So (cells) does not give it.
- *Its cases.* A k-cell with k ≥ 2 is an arrow between maps into an object of cells with fixed ends, and an inner gap curries to the last one. So two cases carry the rule: a and b objects, and a and b maps. Neither gives the other as far as I can see. One statement for every type of cells is shorter than two cases, so no clause goes.
- *Another form,* for maps only: the free arrow with inverse data is contractible, Inv(μ(X; a, b, t, s, s′, l, r) → ⊤). It is a comparison like the others, and (shape) gives (eqv) between maps from it. The case of objects would still need its own rule, so nothing is gained.
- *Two inverses s, s′* are needed so that the premise is a property.

**Clauses that serve only other clauses.** The nested grammar serves |W| (§1.2). The relative datum serves the sorts over a base (§1.3). The datum of G serves the statement of (img) (§1.4). The displays of contraction lists and orders serve decidability, and stay. I found no others.

## 4. Items

| Item | Owner |
|---|---|
| A reading of §1.1 and §1.4, then the change of the sheet, chapter 8 and chapter 6 | reading: requested from the coordinator. Text: "Make the kernel uniform in CaTT style" |
| §1.2 and §1.3: soundness, naturality and canonicity of last signatures with `grpd_k` on the carrier, in place of the inversion clause | requested from the coordinator, with the owners of those proofs |
| §2 at T = →: a reading of `descent-comparison-form.md` | "Extend classifiers and fibration colimits" |
