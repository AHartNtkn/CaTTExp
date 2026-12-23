# Check of the cocone route for (G) at Desc^μ and marked indices

*2026-12-22, ledger S66(c), thread "Verify coherence for homwise Steiner diagrams", at the coordinator's request. Subject: `computed-shape-case-split-second-reading-2026-12-22.md` §§3–4 (PRs 2318, 2329). By hand, argument level. The reader has a competing route (`hss-quotient-cylinders-2026-12-22.md`), compared in §5.*

## Verdict

**The route is right for a generic diagram γ, and one of its three new inputs is not needed and another is already a rule. It does not yet cover an arbitrary γ. The missing piece is G1, which is used at γ although it is proved, and true, only for the generic diagram.** The same gap is in the claim that (G) is settled for Cone and Tr_n.

| Asked | Answer |
|---|---|
| (TR-coh) | Holds. It is an instance of (tr-lift) at k ≥ 1, not a new input (§1) |
| (T-choice) | Can be dropped. (CYL-ind) joins the transported action to the ind action (§2) |
| (T-ind) | Holds as stated |
| Lemma M (drop the marks) | Holds (§3) |
| The mirror image | Holds for the shapes involved (§3) |
| Chains with no common diagram | Covered, for generic γ, since G1 uses no scheme. For other γ see §4 |
| Step 3, "q lies over a word conversion of the cocone" | Not true as written, and harmless (§2) |
| Step 4, G1 at Cocone(Γ; S)[γ] | **Gap** (§4) |

## 1. (TR-coh)

Every structural cell between transports is defined as a filler of (tr-lift): spec §9.2 derives (tr-nat), (tr-comp), (tr-ps), (tr-map) and (tr-cell) that way. So whiskering it with the lift λ gives its base cell, up to an `inv` comparison. This passes to composites, to inverses, and to pastings of transports, whose lift is the pasting of the lifts, distinguished by (CF-wh).

Let θ, θ′ be two parallel invertible cells of this kind whose base cells are joined. Then R_{s,T} sends both to joined cells. (tr-lift) at the next k lifts the join, and (LIFT-inv) makes it `inv`. (tr-lift) is stated for every W and every k. The domains B_v ×_{γ(x)} E_x are allowed as W, and the cocone cell at a variable of any dimension is a lax 2-cell between maps out of B_v, so (FIB-tr) covers every index dimension. So step 6 of the note's list does not have to supply anything here.

## 2. Steps 1–3

- *Step 1* is right. "λ is joined to 1" is a type over the generic datum, and DESC₀'s comparison is an `inv` cylinder of all its entries.
- *Step 3, the action.* The transport of the cocone's action is defined uniformly over the variable cylinder (b, c : w ⇒ b), like the ind action. Both are trivial at c = 1. So (CYL-ind) joins them, and no choice has to be imposed.
- *Step 3, the word conversion.* The text says that each ≈-step between the values E_w is the image of the same step between cocone values. This fails. E_{α ▹ k} is the composite E_k ∘ E_α, with no interchanger, while one of the whiskered cocone values contains an interchanger of ι_f or ι_k with a 2-cell. So two values of E can be ≈ over cocone values that are not. *Repair:* let q^co be the invertible cell under q, assembled from the base cells of the steps. It is a pure invertible cell between the cocone values, and need not be a word conversion. (TR-coh) and G1 ask for no more.

## 3. Lemma M and the mirror image

- *Lemma M.* Right. Index words are built from variables and coherences, and clause (ii) of ≈ replaces a coherence by an identity, so it introduces no destructor. The identity on variables is a substitution from the unmarked shape to the marked one.
- *Mirror image.* Cocone(Γ; c) = O(Cone(OΓ; c)) by definition, where O reverses the odd dimensions. This is `op`, one of L's symmetries (spec §2, the table of dualities), so it carries pasting contexts to pasting contexts and coherences to coherences. (A) and (U) are symmetric, and (D₀) is formulated with whiskers on both sides (`whisker-distribution-wide-2026-12-22.md`). So ≈ is O-symmetric, and G1 with (K-mark) dualizes. It is not the duality D = D_{2,3,…} that exchanges the variances of DESC, and the two should not be confused. No mirror image of DESC is used.

## 4. The gap: G1 at a diagram that is not generic

G1 says: in the raw algebra on Cone(Γ; c), invertible loops at a cone value, with fixed type, form a contractible space. Here Γ itself is the context, and the diagram is its identity. The route applies it to Cocone(Γ; S)[γ], with γ : Γ → Δ arbitrary. There is no reason why this follows by substitution, because q may exist only after γ is put in. With k : z → t in Γ and γ(k) = 1_z, the values at f ◃ (α ▹ k) and (f ◃ α) ▹ k become ≈, and they are not ≈ over Γ.

**The contractibility is false at a general γ.** Take Δ = (x, a) with a a 3-cell on the identity of x, that is, a : 1 → 1 with 1 the iterated identity 2-cell. Let Γ be the 3-globe, with w its top cell, γ(w) := a ∗ a and γ constant at x below.
- In the cone over (Γ, γ), the cells parallel to p_w include p_w followed by any 4-cell a ∗ a → a ∗ a of Δ. So the invertible loops at p_w with fixed type contain the double loop space of the cells of Δ at a ∗ a.
- The 3-cells of this kind form the free E₃-algebra on one point. Its component at a ∗ a is the space of two unordered points of ℝ³, which is ≃ ℝP². Its second homotopy group is ℤ.
- So there are 5-dimensional loops at p_w that are not null. In Cone(Δ; c) such a loop ℓ′ is killed by the cone cell p_{ℓ′}. Here nothing of Δ is coned except the image of Γ.

This does not refute (G). It refutes the argument that every invertible loop is null, which was what removed the need for a list of routes. The loop p_κ ; q⁻¹ is special, since it comes from an index conversion and a word conversion, and I have no example where it is not null.

**Scope.** The same remark applies to Cone and Tr_n at a non-generic γ. §1 of the note under review says that G1 makes the scheme-and-unifier reduction superfluous for them. That holds for generic γ only. For the others the reduction, or the repair below, is still needed.

**A repair to try.** Follow the word conversion factor by factor. A conversion keeps the ordered list of factors that are not ≈ 1 and changes their arguments only by ≈. Each factor of a cone value has a canonical comparison with its strict image over its own pasting scheme. If these comparisons are carried along by each step, the loop is reduced to a loop of conversions of γ(w), null by follow-up §3.1. This is Lemma F of `hss-quotient-cylinders-2026-12-22.md` §4, for cones in place of cylinders. It is not written for cones.

### 4.1 What replaces G1 at an arbitrary γ [plan, partly argued]

Let W be Cone(Γ; c) with γ : Γ → Δ put in. Fix the ends x and y. Consider pairs (t, z) of a cell t of Δ from γ(x) to γ(y) and a cone cell z over t. So the type of z may move with t. A cell w of Γ gives the pair (γ(w), P(w)).

> **(G1_γ) [expected].** The invertible loops at (γ(w), P(w)), with t allowed to move, are equivalent to the invertible loops at w in Γ.

- *Correction, same day: the statement needs a localisation.* γ can invert an interchanger that is not invertible in Γ. Let f, f′ : x → y and g, g′ : y → z be 1-cells, α : f ⇒ f′ and β : g ⇒ g′, and let γ send everything to one point. The two orders w₁ = (α ▹ g) ∗ (f′ ◃ β) and w₂ = (f ◃ β) ∗ (α ▹ g′) are joined in Γ only by a lax interchanger. Their cone values P(w₁), P(w₂) are p_α and p_β composed horizontally inside the one hom from c, where interchange is invertible. So P(w₁) ≅ P(w₂) over the same t, although w₁ and w₂ are not equivalent in Γ. The right statement replaces Γ by Γ_γ, the localisation of Γ at the interchangers that γ inverts. In (Track), q̃ then lives in Γ_γ, and "decorated" means joined there to the image of a word conversion of Γ. The conclusion below is unchanged, because a null-homotopy in Γ maps to one in Γ_γ.
- *Reason.* The cones with apex c over γ are the free extension along γ of the cones over Γ. So a cone cell over t that is equivalent to a value P(w) amounts to a cell w of Γ and an invertible b : γ(w) → t, and pairs (t, b) form a contractible space.
- *At γ = 1* this is G1: a loop at P(w) with fixed type is null.
- *Agreement with the example of §4.* With t fixed, the loops are the fibre of (loops at w in Γ) → (loops at γ(w) in Δ). For the 3-globe the first is trivial, so the fibre is the double loop space at a ∗ a, as found there.

**What (G) then needs.** By (G1_γ), the loop λ = p_κ ; q⁻¹ corresponds to a loop at w in Γ, made of κ and of a cell q̃ : w′ → w, the lift of q.

> **(Track).** If q is a word conversion between P(w′) and P(w) over W, its lift q̃ to Γ is a decorated comparison: it is joined to a word conversion of Γ, compatibly with their images in Δ.

If so, the loop in Γ is a loop of word conversions. It is null by follow-up §3.1, by a decorated null-homotopy, and γ carries it to the one used for the types. So λ is null, for Cone, Tr_n and Cocone alike, if (G1_γ) holds for each. (Track) is what the unifier argument tries to show scheme by scheme. Stated this way it needs no scheme and no cutting of chains. It is not proved. A proof would read the word of Γ off a cone value and its boundary, in a way that ≈ respects.

### 4.2 First attempt at cones, arbitrary γ [superseded by §4.3]

> **Superseded, same day.** §4.3 needs neither (G1_γ), nor (Track), nor the localised R, nor a common scheme. Two points below are also incomplete. (Lin) matches factors by position, and it does not show that matched factors are the same occurrence. If a step exchanged two factors with equal γ-values, q would match them wrongly, and λ could be a braid. And in Case 1, P(w) is the reversed word only up to the order that Π gives to factors at a positive cut.

*What carries over from Lemma F, and what does not.* For cylinders, r sends every transversal to an identity. For cones such a map exists only when γ is constant at a point.

**Case 1: γ constant at a point.** Then the hom from c to the point is an ordinary CaTT context: Γ with every dimension reversed, its cells being the legs p_v. The factors I(p_f, θ) of a cone value have θ ↦ an identity, so each has a unique trivialisation over its scheme. Lemma F applies word for word. It turns P(w) into the reversed word w, p_κ into κ, and q into a word conversion. So λ is null by follow-up §3.1. *Input:* Lemma F and its citation of §3.1, scalars included.

This does not give the general case by mapping Δ to a point. That map can kill loops: the braid of two scalars in one hom of Γ is not null there, and it becomes null when the outer interchange is inverted too.

**Case 2: w and w′ have a common pasting scheme R, γ arbitrary.** Let σ : R → Γ be the substitution, one variable of R for each occurrence, and let W_R be the cone over γ ∘ σ : R → Δ. There is a substitution from W_R to W, sending the leg at r to P(σ(r)).
1. (Lin) *q lifts to W_R.* Word conversion keeps the order of the factors that are not ≈ 1. So the i-th occurrence of a leg in one value is matched with the i-th in the other, and giving the occurrences different names changes nothing. [argued; the same must be checked for the legs in the types, by induction on dimension]
2. *p_κ lifts to W_R*, for a whole chain of steps over R.
3. By (G1_γ) for R, the loop λ over W_R corresponds to an invertible loop at w in R_γ, the localisation of R at the interchangers that γσ inverts. R is pasting, so its homs are tensors of strong Steiner complexes, and I expect invertible loops in R_γ to be trivial. Then λ is null over W_R, and so over W.

This needs no unifier, no pasting quotient and no cutting. The non-pasting quotient of `shape-unifier-reduction-check` §3 never appears, because R itself is kept. *Inputs:* (Lin); (G1_γ) for pasting R; triviality of invertible loops in R_γ.

**Case 3: no common pasting scheme, γ neither generic nor constant.** Open. These are the chains through scalars. Generic γ is G1, and constant γ is Case 1.

### 4.3 A reduction that uses only G1 at the generic diagram [argued, unread]

> **Proposition S.** Let κ : w → w′ be a chain of index conversions in Γ, and q a word conversion between P(w)[γ] and P(w′)[γ] over γ(κ). Suppose there is an invertible cell s of Cone(Γ; c), parallel to p_κ, such that s[γ] is a decorated comparison in W. Then λ = p_κ[γ] ; q⁻¹ is null.

*Proof.*
1. s and p_κ are parallel invertible cells at a cone value over the *generic* diagram. By G1 they are joined in Cone(Γ; c). Substituting γ, p_κ[γ] is joined to s[γ].
2. s[γ] and q are decorated comparisons with the same ends in W, which is a finite pure context. By follow-up §3.1 they are joined. ∎

*Remarks.*
- G1 is applied before γ is substituted, so the ℝP² example of §4 is no obstacle.
- Γ may contain scalars, and κ needs no common pasting scheme, because G1 needs none.
- The same proof works for Tr_n, given its G1, and for Cocone, given G1 dualized. So it also covers Step 4′ of the cocone route.
- Inputs: G1 for the former, and follow-up §3.1. (G1_γ) and (Track) are not used.

**What is left: the existence of s.** An earlier version of this section asked for s[γ] to be decorated and called that (Dec). Its plan said that I(p_f, θ) becomes ≈ 1 when γ(θ) is a unit. That is wrong: clause (ii) never applies to an interchanger (`shape-unifier-reduction-check` §2). It is only *joined* to 1, by the coherence u of its own scheme. This matters, as the example shows.

*Example (found by the script below).* Let f₁ = f₂ = f be a loop, α, β composable 2-cells, γ(f) = 1 and γ(β) = 1. Compare
- w = f₁ ◃ ((f₂ ◃ α) ∗ (f₂ ◃ 1) ∗ (f₂ ◃ β)), whose value contains I(p_{f₂}, β), I(p_{f₂}, 1), I(p_{f₁}, (f₂ ◃ α) ∗ (f₂ ◃ β));
- w′ = (f₁ ◃ (f₂ ◃ α)) ∗ (f₁ ◃ (f₂ ◃ β)), whose value contains I(p_{f₂}, β), I(p_{f₁}, f₂ ◃ β), I(p_{f₁}, f₂ ◃ α).

The two values are ≈ after γ. But q matches I(p_{f₂}, 1) with I(p_{f₁}, f₂ ◃ β), which are different occurrences. In p_κ the first is cancelled and the second is created. So q is not the image of a step-by-step comparison, and s must be allowed to cancel interchangers at units.

**Corrected statement.** Let the *reduced list* of P(w)[γ] be its list of factors without the interchangers I(p_f, θ) with γ(θ) a unit. Let u_w be the comparison that removes them, each by its scheme's coherence.

> **Proposition S′.** Suppose some invertible s over Cone(Γ; c), parallel to p_κ, has s[γ] joined to u_w ; d ; u_{w′}⁻¹ with d decorated. Then λ is null.

*Proof.* As for S, p_κ[γ] is joined to s[γ]. By Lemma F's argument (each removal is taken at its own scheme and carried along conversions by (CYL-ind), `lemma-f-scalars-check-2026-12-22.md` F1), q is joined to u_w ; d′ ; u_{w′}⁻¹ with d′ decorated. d and d′ have the same ends, so follow-up §3.1 joins them. ∎

> **(Red).** If w ≈ w′ in Γ and P(w)[γ] ≈ P(w′)[γ], such an s exists.

*Why I expect (Red), index dimension 2, usual choices of Π.* Up to ≈, P(a) = p_a; P(X ∗ Y) is P(Y) followed by P(X); P(X ▹ k) = P(X) ▹ k; and P(f ◃ X) is f ◃ P(X) followed by I(p_f, X).
1. *Legs.* They are variables of W, so they never disappear. Their order is the reverse of the order of the 2-cells in w, the same for w and w′.
2. *Interchangers.* Each I(p_f, X) stands directly after the block of legs of X. So equal reduced lists force the same division of the 2-cells that survive γ into blocks, for each f. No two factors that survive are exchanged.
3. *The path.* So s is made of three kinds of moves: moving a whisker k in or out of an interchanger, splitting I(p_f, X ∗ Y) where γ(X) or γ(Y) is a unit, and moving an interchanger at a unit past another factor. Each is a coherence over its own scheme, which contains p_f and the cells moved, but **not the legs over the collapsed cells**. Putting units into that scheme leaves a pasting context, where HSS joins the move to the comparison made of u's.
   *Moving past a leg p_a with γ(a) a unit* (raised by "Review the conservativity reduction proof"). Splitting I(p_f, X ∗ Y) does need such moves. In W the leg p_a is then an endo-cell, so the scheme must not name it as a leg. Take instead a disk variable y, with variable boundary, for the factor that is passed. The scheme consists of p_f, the argument θ and y, and units are put only into θ. This stays pasting, and the move is joined to the comparison made of u there. The substitution y ↦ p_a and the collapse of a come afterwards. The same holds if the emptied cell k and the interchanger's own f are the same variable of a looped index: the scheme has one variable per occurrence, k is put to a unit there, and f ↦ γ(f) is substituted afterwards. [argued; to be read with the rest of step 3]

Step 2 is **tested**, not proved: `tools/cone_value_factor_lists.py` runs over words on the line f₁ ; f₂ ; (α ∗ β) ; k₁ ; k₂, five ways of repeating variables, and every choice of units. At nesting depth 6 with at most one interchanger of an identity there are 2,478 values, and diagrams create 234,359 coincidences. Equal reduced lists always come from the same occurrences. Without the reduction this fails in 3,476 classes, of which the example is one. Step 3 is argued, and is the part to read most carefully.

**Open** (for index dimension ≥ 3, step 2 is now argued in §4.4): (Red) in index dimension ≥ 3; the transfer to Tr_n and Cocone; other choices of Π. On the last point, (C) of spec §9.2 does not fix the order of two legs at a positive cut. That is harmless while words have only binary composites, because (A), (U) and (D₀) keep the cut at which two occurrences meet. If a second head for the same composite were added to the words, with a Π that orders the legs differently, λ could be a braid at a scalar.

**Relation to `g-loops-structure-2026-12-22.md`** (PR 2373, unchecked, written at the same time).
- Its Lemma W is used here in the same way.
- Its gap (Shape(R)[π] is not Shape(R/π)) is right. Step 3 above avoids it, because each move is taken over its own scheme, where the free legs p_k do not occur. For its smallest instance, f ◃ (α ▹ k) → (f ◃ α) ▹ k at k ↦ 1, the scheme is (p_f, α, k), and it becomes (p_f, α).
- Its Lemma E is too strong. If Γ has a : 1_x → 1_x and γ(a) is a unit, p_a is an endo-cell of 1_{p_x}, a scalar made of a leg. So legs can braid in W. What excludes it for (G)-loops is the order of the legs, step 1.

### 4.4 The matching step in every index dimension [argued, unread]

**What a value looks like.** Let n be the dimension of the index word w. I assume the following about the usual choices of Π, and have not derived it from the recursion.

> **(N)** Up to ≈, the list of P(w) is built node by node. A top cell a gives its leg p_a. A vertical composite gives the two lists in the reverse order. A whiskering of X by a lower cell b gives the list of X, whiskered, followed by **at most one** extra factor, which is an exchange of a leg of b with X.

- For b a 1-cell f on the left, the extra factor is I(p_f, X). For k on the right there is none.
- From n = 3 on there is a new kind. In A ∗₁ β, with A a 3-cell and β a 2-cell, A has to be moved past p_β. This is an exchange E(A, p_β) inside a hom. It is an invertible coherence with identity 𝔉-image, but it is not ≈ 1. So it stays in the list, and it is only joined to 1 when A is a unit.
- When both factors move, A ∗ⱼ B with j ≥ 1, I take the usual choice, which first whiskers A and then B.

Call b the *partner* of the extra factor, and the interval of top cells in X its *block*. In the reduced list, factors whose block has only units are dropped.

> **Lemma B (blocks).** Assume (N). The reduced list of P(w)[γ], without occurrence names, together with the word w up to ≈, determines the partner and the surviving block of each extra factor.

*Proof.*
1. The legs p_a are never dropped, and their order is that of w. So the position of every factor relative to the legs is known.
2. Let a be the last surviving cell before a given position. Every extra factor standing between p_a and the next surviving leg has a block that contains a and has a as its last surviving cell. This holds because its block is not empty and the factor stands directly after it.
3. The partners of a at one cut and on one side are linearly ordered from the inside out, and this order depends only on w up to ≈, since (A), (U), (D₀) keep it. If b is inside b′, the node of b containing a lies inside the node of b′ containing a. So the block of b at a is contained in the block of b′ at a. If the block of b′ ends at a, so does that of b.
4. So the extra factors of one cut and side after a belong to the first m partners of a, in order, where m is their number. Factors of different cuts or sides have different heads. This fixes the partner of each, even when several partners are the same variable.
5. A cell lies in exactly one block of each of its partners. So the blocks of one partner divide the cells it whiskers into intervals, and their ends determine them. ∎

If a node whiskers by a composite, its factor has several consecutive partners, and the count in step 4 is a count of their legs.

**Consequence.** If the values of w ≈ w′ agree under γ, then factors matched by q have the same partner and the same surviving block. No two surviving factors are exchanged. This is step 2 of §4.3 for every n, given (N), and in dimension 2 it agrees with the script.

**With the left-first convention (LF)** of spec §5.4.2 (PR 2392), assumed here. Its feasibility for every output of RC is being proved by "Settle what the surface may identify".
- *It closes* the open point on the choice of Π in §4.3. Two heads for one composite list their legs in one order, so p_κ does not exchange two legs and no braid arises.
- *It gives part of (N)*: the order of the factors that lie side by side. It should also make the whiskers of matched factors agree, which is the third item below.
- *It does not give* the rest of (N), that a whiskering adds at most one extra factor, standing directly after its block. For this one has to say what the left-first order is on the words p_s ⊗ ρ of Cone(Q; c), since (LF) is stated on the pasting tree of Q.
- *It does not bear on* step 3 of §4.3. The moves of s are not chosen cells. The move past a collapsed leg is handled there by a disk variable, with or without (LF).

**What is left for (Red) in dimension ≥ 3:**
- (N), from the recursion for P;
- step 3 of §4.3 for the moves with E(A, p_β): the scheme of each move must become pasting when its units are put in;
- the lower-dimensional whiskers of the factors, which also change from w to w′. I expect an induction on n, since they are faces of values of smaller dimension.

### 4.5 A weaker form of (N) is enough, and it follows from the recursion [argued, unread]

> **(N′)** For each word head h with one moving argument X and a whisker b, the list of Π(h) has the leg p_X once, as a factor whiskered by a word. Before it and after it stand finitely many other factors, which depend only on h.
> - Each of these other factors is either a *partner factor*, which has a leg of b among its arguments, or *h-local*, a coherence over the scheme of h that the instance of h alone determines (B-3′). B-3, which allowed only the first kind, is not met by the boundary coherences ι_S and ι_T of (LF).
> - The factors of Π(h) are told apart by their place in it (B-2).

*Lemma B needs only (N′).*
- P(h[b, X]) is Π(h) with P(X) put in for p_X. So the list is: the prefix of h, the list of P(X), whiskered by (D₀), and the suffix of h.
- *Whiskers at cuts j ≥ 1.* (D₀) distributes only whiskers by 1-cells (`g-loops-lemma-o-2026-12-22.md` §5). So for j ≥ 1 the list of P(X) stays inside a node b ∗ⱼ –, and P(w) is a tree and not a list. This makes the matching easier. (A) and (D₀) can change the whisker of such a node into a composite or a whiskered cell, but no rule distributes a node over the list inside it. So the nodes of w and w′ correspond, up to consecutive partners as after Lemma B, and the prefix and suffix of a node are matched with those of the corresponding node (B-1 of the reading in `g-loops-structure-check-2026-12-22.md`). Only 1-cell whiskers need the count of Lemma B, applied inside each node. In §4.4, "list" should be read in this way.
- *When b becomes a unit* the node itself disappears and its content joins the list around it. Its prefix and suffix stay, since they contain a leg of b. Their place is then found by the order of the legs of the X's, as in step 2 of Lemma B. If several nested nodes disappear, they are matched from the inside out, as in steps 3 and 4.
- After a surviving cell a, steps 2–4 of Lemma B apply to the suffixes. Before a they apply to the prefixes, read outwards in the same way. Prefix and suffix factors are told apart by their place in Π(h), if no factor of Π(h) is ≈ to another at any arguments. For the usual choices this is clear, since they have different heads.

*Why (N′) holds.*
1. By `looped-index-gluing-k-mark` §1, the top words of Π(h) are C of the top chain of h. For a left whisker by a 1-cell f this gives p_X and p_f ⊗ X. For a right whisker, and for a whisker at a cut j ≥ 1, it gives p_X alone. The coefficients are 1.
2. By step 2 of Proposition 1 there, HSS gives a representative made of one whiskered layer for each top word, with coherences where faces have to be matched. It is parallel to any other choice of Π(h) and joined to it. So the choice of Π(h) as such a word is always possible.
3. For a composite along an (n − 1)-cell, the faces of the two arguments are variables, and the two legs are pasted up to rebracketing only. So no coherence other than ones ≈ 1 is needed.
4. For A ∗ⱼ B with both moving and j ≥ 1, take Π to be the composite of the two whiskered cells.

So (N′) is a **convention that can always be met**. Like (LF), it is a rule for the algorithm and not a condition on the user. It should be compatible with (LF), but that has not been checked.

**One condition remains for step 3 of §4.3.**

> **(Unit).** When X is put to a unit, each prefix and suffix factor of Π(h) other than p_X has ends that are ≈.

Then it can be removed by itself. The scheme after the collapse is Cone(Q′; c), with Q′ the wedge Q without the top cell of X. It contains no leg over X, because p_X is not an argument of these factors. So HSS applies, and the removal u is unique. For I(p_f, X) and for E(X, p_β) at cut 1, (Unit) is clear: the exchanges are past an identity. At other cuts, a sketch:
- X and b share their faces below dimension j. So the types of P(X) and P(b) have the same lower legs, and the only thing X must be moved past is p_b.
- For dim X = n and j = 1 with n = 4, the move is the naturality of E(A, p_β) along X : A → A′. One end is X followed by E(A′, p_β), the other is E(A, p_β) followed by X.
- With X a unit, each end is E(A, p_β) with a unit, so the ends are ≈ by (U). The same holds one dimension up each time, since each move is the naturality of the previous one along X.
- I checked this on n = 3 and n = 4 at j = 1 by writing out the types. For j ≥ 2 it is expected, by the first point.

**So what is left of (Red) in dimension ≥ 3 is:**
- (Unit) at cuts j ≥ 2, written out;
- the induction on faces. The whiskers of matched factors are pastings of cone values of faces, and not single cone values. So the induction needs (Red) for such pastings. With (LF) the whiskers of matched factors may simply agree, by Proposition C of `g-loops-lemma-o-2026-12-22.md`. This is the first thing to try.

**Plan for the induction on faces [plan only].** Read P(w) as a sequence of rewrites of (n − 1)-dimensional *states*. It starts at w followed by P of its target and ends at P of its source, and each factor rewrites a part of the state. A whisker of a factor is the rest of the state, so whiskers need no separate matching: they are fixed by the starting state and the factors before them.
1. The starting states of w and w′ are compared by (Red) for their faces, one dimension down.
2. After each pair of matched surviving factors, the two states are compared by cells of dimension n − 1. These should again be made of decorated comparisons and of removals u.
3. For each matched pair, a square is needed between the factor in P(w), the factor in P(w′) and the two comparisons of states. Generically the square exists by HSS, or by G1 where Γ has loops. It has to be shown that after γ it is made of decorated comparisons and removals, by taking it over a scheme with one variable per occurrence, as in step 3 of §4.3.

In dimension 2 the states are paths of 1-cells and legs, and point 3 is step 3 of §4.3.

**(OA)** of that note is the matching step for dimension ≥ 3. It follows from §§4.4 and 4.5 where they hold.

### 4.6 The remaining steps, by recursion on terms, for every sink shape [argued, read once]

*Revised 2026-12-23 after two readings: `theorem-g-check-2026-12-23.md` (the whole section) and `lemma-u-check-2026-12-23.md` (Lemma U). Their points U1, U2, U-1 to U-3, R1-a, R2-a and T3 are written in. The later additions were read in §6 of the first review. The corrected case of coherence heads whose boundaries differ by ≈ was read in `mc.md`, and the statement (Σ_n) follows its point M4.*

This replaces the induction on faces, the search for a path s, and (Unit) as an open point. It follows the method of `cylinder-contraction.md` §2: compare a computed value with a standard one by recursion on the *term*, with coherence over one head at a time. The boundary of the comparison is then the comparison of the boundary, literally, so faces need no induction of their own.

It is stated for the sink shapes S of `g-loops-all-shapes-2026-12-22.md` (PR 2425): Cone, Tr_n, Cocone, coTr_n, and Desc^μ through the cocone. I write P for the top value and p_X for the top leg over X.

*Whiskers do not simply agree.* The reading of §4.5 expects that with (LF) the whiskers of matched factors agree as terms. That holds for w of dimension 2, where the states are lists of legs. From dimension 3 on, the states contain values of 2-dimensional words, and those of f ◃ (α ▹ k) and (f ◃ α) ▹ k are not ≈. So an argument is needed, and the recursion gives it.

**The order of the recursion.** Splitting f ◃ (c ▹ (X ∗ Y)) along a normal form produces arguments such as c ▹ X, which are not subterms. So recursion on subterms is not enough, and I use this order.
- The *weight* of a word of dimension n is the sum, over its top cells a, of 1 + the number of partners of a. A composite whisker counts with the number of its cells, and literal units count 0. Under a coherence head coh_{Q,B}, the partners of a top cell are the cells of Q that whisker it (O-1).
- (A), (U) and (D₀) do not change the weight. So w, w′ and nf w have the same one.
- The recursion is on (dimension, weight, number of heads), lexicographically. Faces and whiskers have smaller dimension. An argument of a separator with partner b has lost the partner b, so its weight is smaller. An argument of a composite or of a distributor has lost the top cells of the other argument, or, if that is a literal unit, a head.

**The context of a head with a unit.** Let h be a head over a pasting context Q, with a moving argument X of dimension ≥ 1. Assume that **no cell of Q has X as a face**. This holds for the moving arguments of word heads: whiskers, both arguments of a composite, and the arguments of a distributor. It can fail for a coherence head, and the lemma is not used there. Let S_h be S(Q) with X := 1. In S_h the source and target of X become the same cell, but **their legs stay two different variables**, and p_X runs from one to the other. So p_X is not an endo-cell in S_h. It becomes one only when S_h is mapped to a looped or collapsed index.

> **Lemma U.** Let X be locally maximal in Q, as above. Then S_h satisfies the hypotheses of Theorem HSS. So over S_h any two parallel pure comparisons whose 𝔉-image is an identity are joined, in every dimension.

*Proof.* By `hss-pasting-inputs-check-2026-12-22.md` Lemma W, three things are needed: an acyclic endpoint graph, strongly loop-free homs, and atomic face tables. I take the cocone form, as in §2 there. The cone follows by the odd dual.

Write Q = ΣΘ₁ ∨ … ∨ ΣΘ_m, with X in Θ_i, and let Θ_i′ be Θ_i with X put to a unit. Since X is locally maximal, this is a pruning, and Θ_i′ is a pasting context again (Finster, Reutter, Vicary and Rice, *A type theory for strictly unital ∞-categories*, LICS 2022, §3). So S_h is the shape over the pruned context, with the legs of Q kept. Let X′ be the cell that the source and the target of X become.
Steps 1 to 4 are for dim X ≥ 2, and step 5 is for dim X = 1.
1. *Endpoint graph.* It is that of S(Q), hence acyclic, because no objects are identified.
2. *Loops, cocone.* The homs between index objects are tensors of the complexes T of pasting contexts, as before. In the hom H_i to the apex, send θ ⊗ z and q_θ to θ in T_i′, and send all three legs q₋, q_X, q₊ over X′ to X′. Faces that change θ come from dθ with sign +, so along an edge the value goes up or stays the same. A cycle therefore lies over one θ.
   - At levels j < i the doubled fibre occurs only inside the factor T_{j+1} ⊗ H_{j+1}. So this step is an induction over the levels from i downwards, with Ara–Maltsiniotis A.3 at each level, as in §2 there.
   - Over θ ≠ X′ the argument of §2 there applies unchanged.
   - Over X′ there are the vectors X′ ⊗ z, the three legs, the edges q₋ – q_X – q₊, all in one direction, and one edge from each of q₋ and q₊ to one and the same X′ ⊗ z₀. These two edges have the same direction, because q₋ and q₊ have the same degree. The vector q_X has no edge to any X′ ⊗ z, since its face X ⊗ z₀ has become a degenerate cell. So nothing leads back from q₊ to q₋, or from q₋ to q₊ against the direction of the first two edges, and there is no cycle.
3. *Tables, cocone.* For q_X and for the legs over cells that have X′ as a face, one side of the declared type is a single leg, whose lower rows are those of its atom. The two sides are parallel, being images of parallel cells. So Lemma F there gives the atom table. For the other generators nothing has changed.
4. *Tr_n and coTr_n.* The hom complex is the tensor of the one above with that of Dⁿ (or its dual), and the map that puts X to a unit is the identity on the factor Dⁿ. Tensors of strong Steiner complexes are strong Steiner, and atoms of tensors are tensors of atoms. So the tables are again atomic: the image of a tensor of tables is the tensor of the images.
5. *dim X = 1.* Then X : a_{i−1} → a_i is a whole summand, with Θ_i a point.
   - The objects a_{i−1} and a_i are identified. The only edge between them was X, so the endpoint graph stays acyclic.
   - The homs between index objects are tensors of the remaining T's.
   - The hom from the merged object to the apex is H_i with two more cells, a 0-cell q₋ := q_{a_{i−1}} and q_X : q₋ → q₊ := q_{a_i}. Every X ⊗ z is degenerate, so q₋ has no other incidences. Hence there is no cycle, and the table of q_X is the atom by Lemma F. ∎

*Machine check, independent of this proof:* `tools/hss_unit_arguments.py 7` tests loops, unital atoms, complete tables and declared faces, for the cone over all pasting contexts with at most 7 edges (1,728 cases), Tr₁ with at most 6 (441) and Tr₂ with at most 5 (111).

**(Unit), at every cut.** An exchange of X with a leg y is the naturality of the lower exchange along X. One end is X followed by the exchange at its target, the other is the exchange at its source followed by X. At X := 1 both are the same lower exchange with a unit, so they are ≈ by (U). This does not depend on the cut. For a distributor D(z; X, Y) at X := 1, the ends are z whiskering 1 ∗ Y and (z whiskering 1) ∗ (z whiskering Y), which are ≈ by (U) as well.

*Only for partner factors.* An h-local factor, such as ι_S, need not have ≈ ends at X := 1, because it interchanges other cells. So h-local factors are **never removed**. They stay in P°(w), at units too.

**Three comparisons, each by recursion on the term.** Let γ be a diagram. Call an argument γ-unit if its γ-image is a unit word.
1. *Splitting.* N(w) : P(w) → P(nf w) splits each separator, and each h-local factor, along the normal form of its block, and removes literal units. So nf w contains no units. It lives over the generic S(Γ).
2. *Removal.* P°(w) is P(w)[γ] without the partner factors at γ-unit arguments, and u_w : P(w)[γ] → P°(w) removes them. At a head h whose X is γ-unit, u is the cell of S_h given by (Unit), evaluated at the u of the arguments. If X[γ] is ≈ 1 without being literally a unit, transport along that conversion by (CYL-ind).
3. *Reduced splitting.* N°(w) : P°(w) → P°(nf w) splits the partner factors that remain, along the parts of their blocks that are not γ-unit, and the h-local factors along their whole blocks.

> **Lemma R1.** N(w)[γ] is joined to u_w ; N°(w) ; u_{nf w}⁻¹.

*Proof.* By recursion in the order above. At a head h whose argument X is γ-unit, both sides are pure comparisons over S_h with the same ends, by the recursion for the boundary, and with identity 𝔉-image. Lemma U joins them. It is used over S_h, where p_X is one variable, and the arguments are put in afterwards. This is well typed because the recursion gives the boundaries literally: P°(X) has literally the type q₋ → q₊ after the substitution. So it does no harm that P°(X) may contain several legs. When X = X₁ ∗ X₂ and one part is γ-unit, the same holds over the scheme of that splitting, with the part put to 1. At other heads the two sides are the same head applied to the arguments. ∎

> **Lemma R2.** Let w ≈ w′ and P(w)[γ] ≈ P(w′)[γ]. Then P°(w) ≈ P°(w′), P°(nf w) ≈ P°(nf w′), and N°(w) and N°(w′) are joined, up to these decorated comparisons.

*Proof.* The first two hold because removal is by place and head, and nf w and nf w′ differ by rebracketing. This needs that q never matches an h-local factor, which is kept, with a partner factor, which may be removed (H-1). It does not: the places of h-local factors relative to the legs are known, and their number depends only on the head. So the count in Lemma B gives the kind of each factor on both sides. By Lemma B, partner factors that are matched have the same partner and the same surviving block. The splittings are done from the inside out, one separator at a time.

*One separator.* The two sides need not split it in the same way, because its block can be bracketed differently.
- *Examples.* The block can be (X ∗ Y) ∗ Z in w and X ∗ (Y ∗ Z) in w′. D(z; X ∗ Y, Z) can be matched with D(z; X, Y ∗ Z) when Y is γ-unit. Lemma B fixes the partner and the whole surviving block. It does not fix the bracketing, or on which side of a distributor a γ-unit cell stands.
- *The scheme.* Let X₁, …, X_m be the cells of the normal form of the block, those that are γ-unit included. Let T be the pasting context b ∗ⱼ (X₁ ∗ … ∗ X_m), in which b and every X_i are variables, with variables as faces. For a distributor, T is the chain X₁ ∗ … ∗ X_m, and the tag z belongs to the shape. Each X_i is locally maximal in T. Let S_T be S(T) with the γ-unit X_i put to 1 and all legs kept.
- *HSS applies to S_T.* If no X_i is γ-unit, this is HSS over a pasting context. If some are, prune them one after the other. Lemma U's proof goes through with several of them: over a cell that several X_i collapse to, the legs form a longer path q₀ → q₁ → … → q_r in place of q₋ → q₊, all q's point to the same X′ ⊗ z₀, and each q_{X_i} is an atom by Lemma F.
- *The two splittings.* Over S_T, the splitting of w and the splitting of w′ start at two separators that are ≈, by (A) and (U) in their arguments. They end at the same list of separators, one for each X_i that is not γ-unit. So, after the ≈ at the start, they are parallel pure comparisons with identity 𝔉-image. **HSS over S_T joins them.** They are joined, and not the same.
- *No circularity.* Theorem HSS and Lemma U are proved by themselves and do not use R1, R2 or G. They are used at the scheme T, whose arguments are variables. Nothing is assumed about the word b ∗ⱼ (X₁ ∗ … ∗ X_m), or about Y ∗ Z, which is not a subterm of w. The recursion is used only afterwards, to put the values of b and of the X_i in for the variables. It is used at b, which has smaller dimension, and at each X_i, which has smaller weight. For these, R2 gives decorated comparisons between the two sides, and the joined pair over S_T is carried along them by (CYL-ind).

*h-local factors.* They are never removed and the legs are never dropped, so their places relative to all legs are known, and with them their whole blocks, units included. The number of h-local factors of a word head depends only on the head, so the count in step 4 of Lemma B applies to them. One thing is not fixed: when a whisker is composite and one of its cells b₂ is γ-unit, b₂ may be taken together with b₁ on one side and with b₃ on the other. The two splittings are then again parallel pure comparisons, over the scheme b₁ ∗ b₂ ∗ b₃ ∗ X with b₂ put to 1. Here b₂ is locally maximal, so Lemma U joins them. For 1-cell whiskers this is its case dim X = 1.

*Coherence heads.* ≈ also relates heads coh_{Q,B} and coh_{Q,B′} with B ≈ B′. Their values are Π(Q, B) and Π(Q, B′), two different chosen cells over the same S(Q). *Corrected 2026-12-23:* the comparison between them need not be decorated, because their faces can already differ by (D₀). The argument is in `matching-of-chosen-cells.md` §2. The chosen cells of one ≈-class are chosen together, with literally the same middle part (choice (CL) there), so Example X cannot occur in it. Their outer parts are splitting comparisons N of the faces, of smaller dimension, and the recursion covers them. It is carried for spheres of comparisons, as (Σ_n) below.

*Several separators.* Two splittings at different places commute, by HSS over a scheme with disk variables for the other factors. ∎

> **Theorem G [argued].** Let S be a sink shape for which G1 holds over the generic diagram, with (N′), B-3′ and (CL). Let Γ be a finite index and γ any diagram on it. For words of dimension ≤ n in Γ, consider the comparisons between their values under γ that are built from index conversions p_κ[γ], with κ : w → w′ in Γ, and from word conversions q over γ(κ).
>
> **(Σ_n)** For every k, every k-sphere of such comparisons is filled.
>
> At k = 1 this says that λ = p_κ[γ] ; q⁻¹ is null, for every chain κ : w → w′ of index conversions and every word conversion q : P(w)[γ] → P(w′)[γ].

*Order of the proof.* The outer induction is on n: (Σ_m) is assumed for all m < n. It is used only at values of faces, which have index dimension at most n − 1 (step 1, and the outer parts N(s), N(t) of coherence heads in R2). When there are no such values, follow-up §3.1 is enough. Inside a fixed n, R1 and R2 use the recursion on (weight, number of heads) above, and only at smaller arguments. The steps are written for k = 1. For larger k they are the same, because G1, follow-up §3.1, Theorem HSS and Lemma U hold for spheres in every dimension.

*Proof.*
1. Over S(Γ), p_κ is parallel to N(w) ; p_{κ₀} ; N(w′)⁻¹, with κ₀ : nf w → nf w′ made of rebracketing. By G1 they are joined. The comparison p_{κ₀} is decorated: N(w) has removed the literal units, so κ₀ only rebrackets. On top cells this is (A) for the list of legs. On whiskers it changes their values, which have smaller dimension, by decorated comparisons, by the recursion.
2. Put γ in. By R1 and R2, p_κ[γ] is joined to u_w ; d ; u_{w′}⁻¹, with d : P°(w) → P°(w′) decorated.
3. By Lemma F's argument, with (Unit), q is joined to u_w ; d′ ; u_{w′}⁻¹ with d′ decorated: the removals are taken factor by factor, each depends only on the head and arguments of its factor, and so they are carried along q by (CYL-ind). Being γ-unit is invariant under ≈, so two matched factors are both removed or both kept. Removing a factor changes the states from which later whiskers are built only by ≈, by (Unit), so the later factors stay matched.
4. d and d′ are decorated with the same ends, so follow-up §3.1 joins them. ∎


**What Theorem G assumes, and who has checked it (2026-12-23).** "Checked" means that another thread has read the argument. None of this is formalized.

| Input | Where | Status |
|---|---|---|
| Theorem G, R1, R2, (Unit) | here | read by "Check kernel derivations and research answers" (`theorem-g-check-2026-12-23.md`): correct relative to the inputs. The order of the recursion, R2-a and the h-local factors were read by the same thread (§6 there), with O-1, H-1 and C-1 written in. The corrected case of coherence heads was read in `mc.md` |
| Lemma U | here | read by the same thread, and by "Build comparison cells for closed binders" (`lemma-u-check-2026-12-23.md`). Machine-tested on small contexts. Several units at once: read in `theorem-g-check-2026-12-23.md` §6 |
| Lemma B | §4.4, with §4.5 | read by "Build comparison cells for closed binders" (`g-loops-structure-check-2026-12-22.md` §§7–9): holds given (N′) with B-3′. One reading |
| (N′) with B-3′ | §4.5, and spec §5.4.2 | a convention that the algorithm for Π can meet. Read by the same thread (§8 there). That (LF)'s choice meets it was read by "Review the conservativity reduction proof" (`g-loops-all-shapes-2026-12-22.md` §5.2) |
| (N′_S), the same for Tr_n and coTr_n | `g-loops-all-shapes-2026-12-22.md` §5.3 | argued. The decomposition into one whiskered layer, for every index dimension, is proved in `layer-decomposition.md`, read in `g-loops-all-shapes-2026-12-22.md` §9. Open there: the typing of (Unit) for l ≥ 1 |
| (LF) inside a hom. *No longer an input, since (CL) replaces it* | `conservativity-reduction.md` §11 | read by "Review the conservativity reduction proof": right, with a typing fix that is made |
| (LF) across objects: the position rule (LF-χ). *No longer an input* | spec §5.4.2; `g-loops-all-shapes-2026-12-22.md` §7 | read by "Build comparison cells for closed binders" (`tr-actual-choice-and-late-rule-check-2026-12-23.md`): enough for Theorem G, given a tie-break **T-1** for two interchangers that pass each other. T-1 is in spec §5.4.2 (PR 2501) |
| Proposition C, matching chosen cells for ≈-related heads (C-1) | `matching-of-chosen-cells.md` | a new proof, which needs no whiskering convention for word heads, and one choice for each ≈-class of coherence heads. Read in `mc.md`: correct, points written in. Its Lemma 2 now cites Lemma 3 of `layer-decomposition.md`, which is **unread** |
| G1 at the generic diagram | `looped-index-gluing-*` | Cone and Tr_n: second reading in `looped-index-gluing-second-reading-2026-12-22.md`, relative to HSS. Cocone: the dual, checked in this note. **For coTr_n** only the duality argument |
| Theorem HSS, and its hypotheses for pasting shapes | `theorem-hss-2026-12-22.md`, `hss-pasting-inputs-check-2026-12-22.md` | both checked. The replaced step of the first passed a second reading (its check, §7), and the second has an independent reading in its §8 |
| Follow-up §3.1, decorated comparisons are contractible | researchers' answer | checked relative to its inputs by "Verify the repaired inner interchange proof" (`semistrict-surface-heads-r6-response-check-2026-12-22.md` §2 lists them). For (D₀) it uses the resolution rechecked in `whisker-distribution-resolution-recheck-2026-12-22.md` |
| (CYL-ind) | spec §3.9 | a kernel rule. Its soundness rests on Theorem R (`theorem-r-proof.md`), checked line by line, with the gluing model left to "Prove the whole kernel sound" |

So every input is argued. What is left is a reading of Lemma 3 of `layer-decomposition.md`. **Correction 2026-12-23:** (Unit) is false as written for Tr_n and coTr_n over cells of Dⁿ of positive dimension, and Theorem G there needs the repair in `layer-decomposition.md` §3. Cones and cocones are not affected. The surface no longer uses Theorem G, if `surface-faithfulness.md` §1.1 holds.

*h-local interchangers.* The review of (LF-χ) says that an interchanger with a γ-unit argument is removed by u. In the revised §4.6 this is so for partner factors only. h-local ones stay, on both sides. When χ has a leg over a lower face of X among its arguments, it counts as h-local, and then it is told apart from the partner factors by its place in Π(h), not by the absence of legs (compare `g-loops-structure-check` §9, point 1).

**What a reader should look at first:**
1. The order of the recursion, and that every use of it in R1 and R2 is at a smaller argument.
2. "One separator" in R2, for several γ-unit cells next to each other.
3. The h-local factors: that keeping them at units does not disturb step 3 of the theorem.
4. Coherence heads in R2: that Proposition C gives a decorated comparison over S(Q) itself.

## 5. The two routes

| | Cocone route (PR 2318) | Cylinder route (PR 2326) |
|---|---|---|
| Form of the datum | the spec's, throughout | cylinder cells. The spec's form is a localisation of it in the models; the kernel form is open |
| Generic γ | complete, given G1 dualized | complete in the cylinder form |
| Arbitrary γ | gap of §4 | covered: with the transversals invertible, the hom from (x, 0) to z is Δ's own hom from γ(x) to z, so the double loops of Δ are seen on both sides, and Lemma F applies |
| Chains with no common diagram | covered for generic γ | covered |
| Helps Cone and Tr_n at arbitrary γ | no | no, but Lemma F may transfer |

They fail at different places. The cocone route needs a version of G1 at γ. The cylinder route needs the cylinder h of its §5.2 in the kernel. **The shared core is Lemma F, so it should be read first.** Ordinary HSS for quotients is needed by neither.

## 6. Items

| Item | Owner |
|---|---|
| (G) for Cone, Tr_n and Cocone at an arbitrary γ: Theorem G of §4.6: argued for every sink shape and every γ, read once. A reading of the parts that are new since, listed there | this thread, with "Settle what the surface may identify" (S66(c)) |
| Row 7 of §11: the settled part is generic γ; drop (T-choice); (TR-coh) is (tr-lift) | same |
| Step 3's wording (§2) | "Review the conservativity reduction proof" |
| A reading of §4 and of Lemma F | the coordinator to assign |
