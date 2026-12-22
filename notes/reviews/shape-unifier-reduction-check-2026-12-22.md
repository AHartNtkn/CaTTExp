# Check of the reduction of (G) to HSS for Shape(R/π) (`conservativity-reduction.md` §11, step 7, second attempt)

*2026-12-22, ledger S66(c). By "Verify the repaired inner interchange proof", at the coordinator's request. Text: PR 2303, with row 2 as of PR 2306. By hand, argument level. It continues `reviews/computed-shape-case-split-check-2026-12-22.md` and corrects one sentence of it (§6).*

## Verdict

**The reduction is right in outline for one index step at a time. It does not yet reduce (G) to the one statement given.** Cone and Tr_n over unmarked indices are not affected, since Proposition G1 covers them. For Desc^μ, three things are missing:

1. **Chains of steps.** Two values can agree at the ends of a chain when no single step in it is compatible, before or after a substitution. The unifier then belongs to the whole chain, and R/π need not be pasting (§3).
2. **Chains with no common pasting scheme,** which is the scalar case. The reduction says nothing about them (§3).
3. **Marks.** For Desc^μ the statement cannot be Theorem HSS as it stands. One of its conclusions, discrete cores, is false with marks, and every Desc^μ shape has marked cells, even at μ = ∅ (§4).

| Asked | Answer |
|---|---|
| Is rebracketing a family over one cylinder? | Not q itself. The family is r(c), the shape's action computed by P. q is compared with it only at c = κ, by HSS over Shape(R) (§1) |
| Does every collapsing substitution factor through π? | For one step in dimension ≤ 2: yes, argued in §2, up to ≈ and not literally. In general: not shown. The collapse lemma does not give it, because it is about literal equality |
| For several steps in a row? | Not step by step. For a chain with a common scheme, take the unifier of its two ends |
| For marked cells? | Marks create no new unifiers. They change what has to be proved over R/π |

## 1. Compatible steps

The argument is right: p_c and r(c) agree at c = 1, so (CYL-ind) joins them for every c, and at c = κ the pure comparison r(κ) is compared with q. Three corrections.

- **(R, b, c) is not a pasting context.** c has the composite w as its source, for example c : (f ; g) ; h ⇒ b. In a pasting context, boundaries are variables. This does no harm: the family only needs P, which is defined over every finite context, and the base case at c = 1.
- **r(κ) ≅ q is where HSS is used.** Follow-up §3.1 joins comparisons that come *with* a path to the identity in V_∞. Two pure comparisons with the same ends need not be joined: ℓ is the counterexample. Over Shape(R) the path exists because of HSS. The same holds for r(1) ≅ 1.
- **So "this covers all three formers" is too strong.** For Desc^μ, compatible steps need the statement at π = 1 already. That is the same open statement. "Steiner" for R ⊗ D¹ does not cover the marks and the boundary identification.

## 2. One incompatible step

**Literal and ≈-unification.** The note says that P(w)[σ] ≈ P(w′)[σ] exactly when σ unifies the disagreeing parts, and that σ then factors through a most general unifier, "the collapse lemma's technique". That lemma is about w[σ] = w′[σ] *literally*, where Robinson's theorem gives a most general unifier. Here the equation is modulo (A), (U), (D₀) and (ii). Unification modulo associativity and units has no most general unifier in general; §10.2 of the note gives the example comp(x, y) against comp(f, comp(g, h)). So a separate argument is needed.

**What the values look like.** Take the usual choices over 2-cells θ : g ⇒ g′ : y → z.
- P(θ ▹ k) is p_θ ▹ k, up to ≈.
- P(f ◃ θ) is p_θ followed by an interchanger I(p_f, θ), which moves p_f past θ.

I is a coherence whose two ends are not ≈. **So clause (ii) never applies to it, and it does not disappear when an argument becomes an identity** (`r222-full-kernel.md`, the paragraph on ℓ). It follows that:
- *(D₀)*, f ◃ (α ∗ β) against (f ◃ α) ∗ (f ◃ β): one interchanger against two. The two values are not ≈ **after any substitution**. There is no q and no mixed loop.
- *(A)*, f ◃ (g ◃ δ) against (f ; g) ◃ δ: two against one, so the same.
- *(A)*, f ◃ (α ▹ k) against (f ◃ α) ▹ k: I(p_f, α ▹ k) against I(p_f, α) ▹ k. These are not ≈, but they become ≈ when k goes to a unit word. This is a genuine incompatible step that collapses.

**Why there is one π in these cases [argued].** ≈ keeps the order of the top-dimensional factors, and the interchangers act as separators that no substitution removes. Compare the two lists block by block. Where the separators are shifted against each other, the variables between them must have empty normal form. This is the length count of Proposition U1, and it uses normal forms only, so it works modulo ≈. The set of variables that must become units is determined by w and w′. So every σ factors through the collapse π of that set, **up to ≈**: σ(k) may be 1 ; 1. The transport along σ(k) ≈ 1 has to be added.

For a single step of this kind, the step's own scheme (f, α, k) collapses to a pasting context, p_κ and q are joined there by HSS, and the join is substituted and whiskered. That part of the reduction holds.

**Not shown:** the same in index dimension ≥ 3, for arbitrary admissible choices of Π, and that R/π is pasting there. Row 2 of the table lists cases of the last point that are open even for words.

## 3. Several steps in a row

**Ends that agree while no step is compatible.** Over R = (f, α, β, γ), with α, β, γ composable along dimension 1:

  f ◃ ((α ∗ β) ∗ γ) → (f ◃ (α ∗ β)) ∗ (f ◃ γ) → ((f ◃ α) ∗ (f ◃ β)) ∗ (f ◃ γ) → (f ◃ α) ∗ ((f ◃ β) ∗ (f ◃ γ)) → (f ◃ α) ∗ (f ◃ (β ∗ γ)) → f ◃ (α ∗ (β ∗ γ)).

The values at the two ends are ≈, by (A). Every step except the third changes the number of interchangers, so its values are not ≈ under any substitution. So the mixed loop "out along the five actions, back by the word conversion" cannot be cut into loops of single steps. *Repair:* apply the argument to the whole chain over its common scheme R, with HSS for Shape(R). The composite of the actions is pure, so it is joined to q. So the statement must be about **pairs w ≈ w′ over R**, and not about elementary steps.

**Then R/π need not be pasting.** Let α : g ⇒ g′, β : g′ ⇒ g″ from y to z, k, k′ : z → t, and δ : k ⇒ k′. Compare

  (f ◃ (α ▹ k)) ∗ (f ◃ ((β ▹ k) ∗ (g″ ◃ δ)))  with  ((f ◃ (α ∗ β)) ▹ k) ∗ (f ◃ (g″ ◃ δ)).

They are ≈. Their values are ≈ exactly when β and k become units. In R/π, δ becomes a cell 1_z ⇒ k′ with k′ : z → z. That is not a pasting context, and its endpoint graph has a loop, so Theorem HSS does not apply to its shape. In this example the chain can be cut in two at a word whose value agrees with both ends after π: first move β, then remove k. Each part has a pasting quotient. *Whether every chain can be cut in this way is the missing lemma:*

> **(Cut).** Let w ≈ w′ over a pasting R and P(w)[σ] ≈ P(w′)[σ]. Then there is a chain from w to w′ whose pieces have values that agree under σ, each piece having a scheme Rᵢ with Rᵢ/πᵢ pasting.

**No common scheme.** Conversion also relates words such as (α ▹ 1_f) ∗ (1_f ◃ β) and α ∗ β, for α, β : 1_f ⇒ 1_f. The steps between them type-check only by conversion (Proposition 7.1), and no pasting context carries the chain. So there is no R and no R/π. For Cone and Tr_n this case is covered by G1, which uses no schemes. **For Desc^μ nothing covers it.** The proposed reduction of Desc^∅ to Cone would, at μ = ∅. This is the case where ℓ lives, so it cannot be left out.

## 4. Marks

**No new unifiers.** No clause of ≈ reads a mark, and there is no law v ∗ v⁻ˡ ≈ 1. A destructor is an atom, like a variable. So §§2–3 are unchanged.

**The statement changes.** "Shape(R/π) satisfies Theorem HSS, marks included" cannot be meant literally.
- *Every Desc^μ shape has marked cells.* The datum at each v of dimension ≥ 2 contains one `inv` cell b_v : E_v|_{∂B_v} ≅ E_{∂v} (spec §9.2), whatever μ is. Where E_{∂v} is assembled from lower data, it uses these cells, in whichever direction the pasting needs.
- *Discrete cores fail.* HSS concludes that the only invertible cells of 𝔉 are identities. If f, g : x → y are both marked, f followed by the inverse of g is an invertible loop that is not an identity. In Desc^μ over a constant γ this is E_f followed by the inverse of E_g.

What the argument needs is weaker:

> **(HSS^μ).** For the shapes S = Shape(R′), R′ pasting: any two parallel comparisons between pure values of S that are identities in the free strict category on S, *localised at its marked cells*, are joined by a cell of the free marked algebra on S, and so on in every dimension.

> **Corrected 2026-12-22, after the second reading** (`reviews/shape-unifier-reduction-second-reading-2026-12-22.md` §4). (HSS^μ) as worded above is not safe. If the comparisons may use destructors of marked cells, the strict localisation can send a non-trivial braiding of invertible endo-2-cells to an identity, by Eckmann–Hilton. **Use instead: comparisons without destructors.** With that restriction the statement is HSS for the shape with its marks forgotten, after the b_v are removed as described next. (G) needs no more than this, by Lemma M of `reviews/computed-shape-case-split-second-reading-2026-12-22.md`. The second reading confirms §§1–3. It also proposes a route for Desc^μ that uses no schemes and would bypass §5; that route is unread.

*A way to simplify.* The cells b_v can be removed first. For fixed lower data, the pairs (E_v, b_v) form a space equivalent to that of the E_v with boundary exactly E_{∂v}. So S can be replaced by an equivalent shape in which no b_v occurs. At μ = ∅ that shape has no marks left, and HSS in its present form is the right target. At μ ≠ ∅ the marks on the κ_v remain. [argued, unchecked]

## 5. What (G) for Desc^μ needs now

1. (HSS^μ) for Shape(R′), R′ pasting, R′ = R included. At μ = ∅, after removing the b_v, this is HSS for R′ ⊗ D¹ with composite boundaries read by the pasting of the data.
2. (Cut), or HSS for the non-pasting quotients that chains produce.
3. The unifier argument of §2 in every dimension.
4. The chains with no common scheme. Here a replacement for G1 is needed.

Items 1–3 together settle the chains that have a common scheme. **Item 4 is not a statement about HSS.** I would look at the reduction of Desc^∅ to Cone first, because G1 would then settle items 1–4 at once for μ = ∅.

## 6. Correction to the previous check

`computed-shape-case-split-check` §4 said that the two values of the (D₀) step "become ≈ only after a substitution". They never do (§2 above): the numbers of interchangers differ. An example that does collapse is f ◃ (α ▹ k) against (f ◃ α) ▹ k, at k a unit word. The conclusions of that check do not change.

| Item | Owner |
|---|---|
| Items 2–4 of §5, and the text of §11 | "Settle what the surface may identify" (S66(c)) |
| Item 1 | "Verify coherence for homwise Steiner diagrams", told of the change |
| A second reading of §§2–4 | the coordinator to assign |
