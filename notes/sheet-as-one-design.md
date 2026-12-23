# The sheet read as one design

*2026-12-23, ledger S105. By "Make the kernel uniform in CaTT style", at the coordinator's request. Argument level, unread. Written without looking at the parallel audit of "Find what was smuggled into the kernel". The question for each rule: is it a case of a rule that is there already, and if not, what is the excuse.*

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

**The repair: structures in multimaps.**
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
| "linear" with its two forms | a list of allowed sources | The property is that S preserves colimits. The first form is one operation, used once. The inversion is there for \|W\| only, and through it Core needs no rule | keep. The one place on the sheet that lists cases for a property which is not a syntactic one |
| (img) | about one signature | It says what the objects of a full image are. No derivation is known (`reviews/img-derivability-2026-12-23.md`) | keep, open whether derived |
| T ∈ {→, ≡} in descent | one rule at two types of cell | It is the general pattern: every other rule about cells has both types too | keep |
| (DESC)ᶜᵒ, (DESC-maps)ᶜᵒ | rules given as "images under a duality" | The kernel has no term for the duality, so they are needed. As text they should be the same two operations with a sign v ∈ {cocartesian, cartesian} beside T, as (lift) has a direction | restate, no change of content |
| descent with A on the left of ⟦D¹⟧ only | (coh′), (eqv) and (lift) are for every gap | None that I know. The default is the most general version, so the restriction needs a reason and not the extension | §5 |
| `grpd_k`, `trunc n`, `ps`, `mix`, `inv` on an operation | — | notation for entries, no rules | — |

## 5. Descent along a cell in any gap

The candidate is L ⊗ ⟦D¹⟧ ⊗ R in place of A ⊗ ⟦D¹⟧ (`kernel-soundness.md` §S.3).
- *For it:* it removes the one place where the position of an input matters without a stated reason, and it is one more parameter and no further rule.
- *What it does not do:* it does not replace the cartesian versions. The duality that relates those keeps the order of the inputs, so side and sign are independent.
- *What has to be settled first is whether it is true.* With R on the right, the restriction of a cocartesian family to an arrow of ⟦D¹⟧ ⊗ R is not along the arrows that the comma T E uses, since that has ⟦D¹⟧ on the right. So the entry e may have to change its direction or its laxness. If it is true, it should be the rule. "Prove the whole kernel sound" has the question.

## 6. The kernel after §§2–4

```
contraction    (coh′)  (coh-β)            and (eqv), which turns inverse data into ≡
structures     (form)  (lift)  (unit)     and (nat)  (nat-β)
comparisons    (prod)  (img)  (cells)  (DESC)  (DESC-maps)
```
Thirteen rules, where descent has a type T and a sign. On the sheet now there are also (shape), (A1), (C1′) in place of (prod), and two dual images.

**Owners.** A reading of §2, then the sheet and chapters 8 and 9: "Rewrite the kernel summary sheet". §5: "Prove the whole kernel sound". Comparison with the independent audit: this thread, when that audit is written.
