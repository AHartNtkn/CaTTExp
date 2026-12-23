# The sheet read as one design

*2026-12-23, ledger S105. **§§2–4 are read, hold, and are in the spec** (`reviews/sheet-as-one-design-s2-check-2026-12-23.md`). By "Make the kernel uniform in CaTT style", at the coordinator's request. Argument level, unread. Written without looking at the parallel audit of "Find what was smuggled into the kernel". The question for each rule: is it a case of a rule that is there already, and if not, what is the excuse.*

## 1. The kernel has three kinds of rule

| Kind | Rules | What it says |
|---|---|---|
| **1. Contraction** | (coh′) with (coh-β), and its case (coh) | a statement over a context that contracts to a pasting context has a term, and at the contraction it is the one expected |
| **2. Universal structures** | (form), (lift), (unit), and (nat) with (nat-β) | a signature has a first or a last structure, and every term over a signature is natural |
| **3. Comparisons** | (A1), (C1′), (img), (cells), (DESC), (DESC-maps) | a closed list of canonical maps that are equivalences. Each is an operation symbol, or a pair of them for a dual, and binds nothing |

- **(nat) with (nat-β) has the form of (coh′) with (coh-β).** Both extend a value that is given at an identity: at refl along c : a ≡ b, and at 1_σ along a morphism h : σ → τ. The difference is that for ≡ every type is allowed, and for morphisms only the naturality square. A rule for every type over a morphism would be false, since a morphism is not invertible.
- **(DESC) belongs to the third kind.** (DESC) and (DESC-maps) together say that restriction from Fib(S_T) to compatible families over the pieces is an equivalence. Two operations are needed because Fib(S_T) is a context and not an object, so there is no map to put into Inv. (DESC) is "essentially surjective" and (DESC-maps) is "fully faithful".

Two rules fit none of the three as they are stated: (shape) and (eqv). (shape) is a case of the second kind (§2). (eqv) is an exception with an excuse (§4).

## 2. (shape) is (lift) and (unit) with side inputs

**What is irregular now.**
- (shape) is a rule of its own, with three formers (rec, recβ, recη). But ⟦Θ⟧ is already the first structure of Θ, with its own [σ].
- (lift) allows a list of objects as the carrier for a cone, with no counterpart for first structures. (shape) is the missing counterpart, for free objects only.
- For a carrier that is a list the sheet doesn't say what gives uniqueness. (nat) at c := [–] speaks of a morphism with one carrier. So the statement [π ∘ f] ≡ f for f : (W₁, …, Wₙ ▸ ∀Φ) has no source in the text.

**The repair: structures in multimaps.** *(On the sheet it is now stated for disks and for cones of operations only, and the rest is derived: `morphisms-by-contraction.md` §7.)*
```
Δ first, one carrier X, unbased, each operation (S₁, …, Sₙ ▸ X) with the Sᵢ over Γ:
          a structure may be taken in the multimaps (L, –, R ▸ A).    [σ] : (L, U, R ▸ A)
Δ last, all targets over Γ (a cone):
          the carrier may be a list W₁, …, Wₙ.                         [σ] : (W₁, …, Wₙ ▸ U)

(unit)    f : (L, U, R ▸ A)          ⟹   [υ ; f] ≡ f
          f : (W₁, …, Wₙ ▸ U)        ⟹   [f ; υ] ≡ f
```
- *Structure with side inputs:* an operation d gives a multimap (L, S₁, …, Sₙ, R ▸ A), and a cell gives a cell between such multimaps, with the boundary that its ends u and v take on the earlier values. For this, u and v have to be built from the earlier entries by composites and coherences. This is the condition that (shape) has now.
- Since the sources do not mention X, X stands in these terms as a target only, once in each. So they are composites of cells of 𝒦(S₁, …, Sₙ; X), and L and R are carried along by the coherence rule over planar trees.
- (unit) with f := 1 and no side inputs is the present [υ] ≡ 1_υ. For the other signatures only that case is formed. So (unit) stays one clause.

**What it covers.**

| Now | With side inputs |
|---|---|
| (shape), first line: rec ϑ with (rec ϑ)\|_Θ ≡ ϑ | (lift) at Δ_Θ. The cells recβ are the components of the morphism [σ] |
| (shape), second line: rec(f\|_Θ) ≡ f | (unit) |
| "Λ out of a list" | (lift) at a cone |
| uniqueness for a list, not stated | (unit) |
| the rule for ⊗ with inputs beside it, derived by currying | (lift) at (X, m : (U, V ▸ X)), directly |

*One change of definition.* In Δ_Θ a point has to be an operation without inputs, x : ( ▸ X), and not x : ⊤ → X. Then a point with side inputs is a multimap (L, R ▸ A), as (shape) has it. With ⊤ → X it would be (L, ⊤, R ▸ A). The two objects ⟦Θ⟧ are equivalent by (A1).

**It adds no strength [argued].**
- *(shape) from the new form:* it is the instance Δ_Θ.
- *The new form from the present rules.* Curry σ to a structure on L\A/R. Operations curry by Λ out of a list. Cells curry by (higher), which is derived from (shape). Apply (lift) without side inputs and evaluate. (unit) is the uniqueness of maps out of U into L\A/R, and for cones of maps out of the tensor of the list.

So soundness and canonicity need no new argument about strength. What canonicity needs is that the new cells are ≡ to the derived ones, as the present cells of (shape) are to those of the unsided rule. In the model both are the statement that L ⊗ – ⊗ R preserves colimits and that ⊗ is closed.

*Why both halves are needed.* The list for cones gives the residuals, and with them side inputs for the operations of a first structure. It does not give them for its directed cells: that a cell between multimaps is a multimap with an input ⟦D¹⟧ is what (higher) is proved from.

**Raw syntax.** rec, recβ and recη go. [σ]_e(κ) displays L and R, and unit_e displays f. The binding formers are then those of §6 only.

## 3. (A1) and (C1′) are one rule

This is decided (`product-comparison.md` §2, S109) and the sheet does not have it yet.
```
(prod)    A₁, …, Aₙ : ⋆,  n ≥ 0      ⟹    Inv( μ(X, m : (A₁, …, Aₙ ▸ X), m has mix(P|Q) at every cut) → A₁ × … × Aₙ )
```
*A product is the tensor with its mixed cells inverted, for lists of every length.* (A1) is n = 0, where there is no cut and the product is ⊤. (C1′) is n = 2. n = 1 is derivable. The map uses the projections (A₁, …, Aₙ ▸ Aᵢ), which discard inputs by the case n = 0. So the cases are read in order of n.

## 4. What is still different, and the excuse

| Rule | How it differs | Excuse | Verdict |
|---|---|---|---|
| (eqv) | the one rule that concludes ≡ from arrows. It is no contraction, no universal structure and no comparison of objects | It is the comparison between ≡ and maps with inverse data. It can't be an element of Inv of a map: Inv is defined with ≡, and that a map with inverse data has one is (eqv) itself. In dimension 0 there is moreover no object of objects. Without it no arrow is ever shown to be invertible | keep |
| (cells) | "Inv(Cell f) implies Inv(f)" and not "this canonical map is invertible" | The other form is that X is the colimit of its cells with their operations, which is not one finite signature. The rule itself is finite | keep |
| the base t of a first signature | last signatures have none | A first structure needs limits of structures, and an object over Γ in a target breaks them. In a last signature such objects are harmless, as constant targets. The mirror condition is on sources, and there it is "exactly one linear source" | keep |
| "linear" with its two forms (changed by §7, items 3 and 4) | a list of allowed sources | The property is that S preserves colimits. The first form is one operation, used once. The inversion is there for \|W\| only, and through it Core needs no rule | keep. The one place on the sheet that lists cases for a property which is not a syntactic one |
| (img) | about one signature | It says what the objects of a full image are. It does not follow from the other rules (`img-is-independent.md`, unread) | keep |
| T ∈ {→, ≡} in descent | one rule at two types of cell | It is the general pattern: every other rule about cells has both types too | keep |
| (DESC)ᶜᵒ, (DESC-maps)ᶜᵒ | rules given as "images under a duality" | The kernel has no term for the duality, so they are needed. As text they should be the same two operations with a sign v ∈ {cocartesian, cartesian} beside T, as (lift) has a direction | restate, no change of content |
| descent with A on the left of ⟦D¹⟧ only | (coh′), (eqv) and (lift) are for every gap | With an input on the right, the gluing datum cannot be written down | keep, §5 |
| `grpd_k`, `trunc n`, `ps`, `mix`, `inv` on an operation | — | notation for entries, no rules | — |

## 5. Descent along a cell in any gap

**Settled: the present rule stays** (`descent-in-any-gap.md`). I had asked for a reason for the restriction to A ⊗ ⟦D¹⟧, and there is one.
- As a statement about families over L ⊗ ⟦D¹⟧ ⊗ R it is sound. But for R ≠ ⊤ the gluing datum would be a map that is lax in L and oplax in R. A map of total objects over L ⊗ R is lax in both, so the kernel cannot write the datum down.
- For a cellular R and any L it is derived from the present rule. Only a variable R is missing, and no wanted result uses one.

## 6. The kernel after §§2–4 (for the final list see §7)

```
contraction    (coh′)  (coh-β)            and (eqv), which turns inverse data into ≡
structures     (form)  (lift)  (unit)     and (nat)  (nat-β)
comparisons    (prod)  (img)  (cells)  (DESC)  (DESC-maps)
```
Thirteen rules, where descent has a type T and a sign. On the sheet now there are also (shape), (A1), (C1′) in place of (prod), and two dual images.

## 7. One list, from this note and `what-could-still-go.md`

*2026-12-23, after both notes were written. I read §§1.1 and 1.4 there, and both proofs hold.*

| | Change | From | State |
|---|---|---|---|
| 1 | (shape) becomes (lift) and (unit) with side inputs | §2 here | read, **in the spec** |
| 2 | the unit law is assumed once, as n = 0 of (prod) | §3 here, §1.1 there | below. **In the spec** |
| 3 | \|W\| is no source any more: Core(Y) is the last groupoid over Y. A linear expression is X or N ×_P X | §1.2 there | sound (`reviews/core-as-last-groupoid-soundness-2026-12-23.md`) and natural (`theorem-r-proof.md` S.6′), and it makes canonicity simpler (`canonicity-new-kernel-assembled.md` §16). **In the spec** |
| 4 | one groupoid datum, Inv of the universal k-cell. Over a base, of the universal vertical k-cell | §1.3 there | **in the spec**, with 3 |
| 5 | (img) takes g₀ : G → Core(L), and no datum of G | §1.4 there | read twice, **in the spec** (`reviews/img-without-datum-check-2026-12-23.md`) |
| 6 | descent as the comparisons (universal) and (effective) | §2 there | read, **in the spec**. Soundness, Theorem R and canonicity carry over (`descent-forms-translation.md`) |
| 6′ | (universal) at → only; the case ≡ follows from last structures with source N ×_P X | `universality-from-last-structures.md` | read, **in the spec** |
| 6″ | descent is (effective) alone, for cocartesian families, with a plain pushout as the glued object. Two clauses at both types: a fibration, with the given restrictions. (universal), the transport and the cartesian sign are derived | `descent-is-effectivity.md`, `descent-one-rule.md` | read three times (the form of the glued object once), **in the spec** |
| 7 | cartesian descent as a sign, whatever its form | §4 here | text only. **In the spec** for the present form |
| 8 | descent in every gap | §5 here | **not adopted**, §5 |
| 9 | the tensor of free objects is free on the pairs of their cells: (tensor), one Inv of a canonical map, in the form of (prod). What an arrow between maps into a limit is follows. Before, that was a clause of (lift) and (unit) with three exclusions | `arrows-into-limits-as-shapes.md` | **in the spec.** Equivalence and computation read; Theorem R and canonicity went through these maps already |
| 10 | Fib(X) by its lifts: ℓ, c and Inv(P), with no connection and no unit | `fibrations-by-lifts.md` | read, **in the spec**. It agrees with the older form (`fib-two-forms-agree.md`, read), so the descent proofs stay |
| 11 | (nat) and (nat-β) in the form of the coherence rule: a generic morphism out of σ is contracted to 1_σ. The program for the type of a morphism goes | `morphisms-by-contraction.md` | read, decidable, **in the spec** |
| 12 | (unit) with (unit-β) in the same form: a generic morphism between τ and υ is contracted to [τ]. The cell [υ] ≡ 1_υ between morphisms, which had no type at some entries, is a case | `morphisms-by-contraction.md` §9 | read twice, decidable, **in the spec** |
| 13 | (coh′) at cells of type ≡, (nat) and (unit) as one rule (con), beside CaTT's (coh) | `one-contraction-rule.md` | **not adopted**: it would replace coherences over contractible contexts by path induction, one cell at a time (§7 there). For (nat) and (unit) alone it saves little (§8 there) |
| – | (shape) at disks only (§1.5 there) | | not needed with 1, which has no diagram Θ in its statement |

**On (A1).** The two notes agree on the mathematics and differ in where the assumption stands.
- The proof in §1.1 there is right: (A1) follows from the present (shape). The reason is in the first line of (shape). It reads a point of Θ as a multimap (A, B ▸ T), while the point of ⟦Θ⟧ is a map ⊤ → X. So it says that an input ⊤ can be added and removed, and that is (A1).
- The unit law is a real assumption: the model 𝒢 satisfies the rest and refutes it (`ordinary-math.md` Theorem 6.4). 𝒢 does satisfy (lift) with side inputs when the points are operations ( ▸ X). So the law has to be stated once, and at present it is stated twice.
- There are two ways to state it once. *(i)* Keep (shape), and drop (A1). Then there are two rules, (shape) and (C1′). *(ii)* Fold (shape) into (lift), and keep the law as the case n = 0 of (prod). Then there is one rule, (prod), and its sentence "a product is the tensor with its mixed cells inverted, for lists of every length" covers both cases.
- I take (ii): one rule fewer, and the assumption is visible as a statement about products and not hidden in the reading of a point. If the reading of §2 fails, (i) is the fallback, and (A1) goes.

**On 3 and 4.** With them the row "linear" in §4 loses its excuse, and it should: the inversion form was there for \|W\| only. What replaces it is one condition, that the carrier of a last signature may have the groupoid datum. Its reason is the same fact, that groupoids are closed under colimits, but it is stated about entries that first signatures use already, and the nested sources go.

**On 6.** It answers the irregularity of (DESC) noted in §1. All rules of the third kind then say that a map the kernel can write down is invertible, except that (effective) also gives a fibration structure, which is a property.

**The kernel if all of it holds.**
```
contraction    (coh′)  (coh-β)  (eqv)
structures     (form)  (lift)  (unit)  (unit-β)  (nat)  (nat-β)
comparisons    (prod)  (img)  (cells)
descent        (effective)
```
Each change goes into the sheet when its reading holds. Order: 1 with 2, then 5, then 3 with 4, then 6 with 7. Text: "Rewrite the kernel summary sheet" for 1, 2 and 7, this thread for 3 to 6.
