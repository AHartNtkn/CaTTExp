# Lemma F for cylinders: its use of follow-up §3.1 over contexts with scalars

*Thread "Find unbiased rules for the kernel", 2026-12-22, asked by "Verify coherence for homwise Steiner diagrams". Subject: `hss-quotient-cylinders-2026-12-22.md` §4 step 4, as amended after `hss-cylinders-and-cocone-gap-check-2026-12-22.md` §1. Argument level.*

**Verdict: HOLDS, scalars included, with two sentences to repair (F1, F2).** §3.1 is needed at fewer places than the text says. Each remaining use is about cells whose decoration is constant, which is the case §3.1 covers.

## What §3.1 gives

It concerns *decorated* comparisons: a raw comparison together with a path in V_∞. Over a **fixed** path downstairs, the space of lifts is contractible, also relative to a boundary, and lifts are stable under raw substitution. It holds over every finite pure context. It says nothing about a comparison that comes without its path. In a scalar context the self-braiding ℓ is such a comparison: its two ends agree strictly, and it is not joined to 1. So each use has to say what the path downstairs is.

## The uses in Lemma F

Write u(θ) : I(1, θ) → T(θ) for the trivialisation of an interchanger factor over its own scheme, with θ generic. T(θ) is the coherence with p's summand removed. It is ≈ 1, but I(1, θ) is not. So **u(θ) is not a word conversion**, and its path downstairs is not constant.

1. **A step inside an argument, k : θ → θ′** (the square "filled by follow-up §3.1").
   - u is a term over the scheme with θ and its boundary as variables, and k with its boundary is an `inv` cylinder of that telescope. The conversion of the factor by congruence is the action of I(1, –) along k. So the square is the action of the term u along the cylinder k, which (CYL-ind) gives, with base u(θ) at k = 1. This uses no property of the receiving context, so scalars do no harm.
   - The citation of §3.1 also works, but not for the reason given. The square is not a square of word conversions. It is a lift of the square downstairs that is constant in the direction of k, since u(θ) and u(θ′) have the same image. That path has to be named (**F1**).
2. **(D₀) and (A) steps.** The inserted cell is decorated by the constant path, so it is joined to the generic coherence at these arguments, by §3.1. That coherence acts along the u's of its arguments, as in 1. No scalar can enter, because both cells are decorated by the same constant path.
3. **(U) and (ii) steps: a factor f ≈ 1 is removed.** Its trivialisation f → 1 is a decorated comparison over the constant path, so it is unique by §3.1. One case needs a sentence (**F2**): a factor I(1, θ) could be ≈ 1 after substitution, and then it would have two trivialisations, u(θ) and the decorated one, which could differ by a loop such as ℓ. This does not happen. In instance form, clause (ii) applies to coh_Δ[σ] only if the two sides are already ≈ over Δ, and for an interchanger over its own scheme they are not. No other clause removes a coherence head. So "I(1, θ) is not ≈ 1" holds for every θ, scalars and identities included.
4. **After trivialisation.** Every factor left is ≈ 1, so the rest of X_w is joined to the unit comparison by a decorated comparison over a constant path. It is unique.
5. **The final loop** is made of word conversions of γ(w), all over constant paths. It is null by §3.1.

*Where ℓ could enter.* Only if a step exchanged two factors, or if one factor had two trivialisations. The first is excluded because ≈ has no strict interchange, and the second by 1 and 3. If strict interchange were ever added to ≈, or if (ii) were stated for sides that agree only after substitution, Lemma F would fail at two equal scalars.

*Matching occurrences.* `desc-cocone-route-check-2026-12-22.md` §4.2 asks whether factors matched by position are the same occurrence. For Lemma F this is settled one step at a time: each generating step says which factor goes where, and none exchanges two of them.

## Effect on the cone case

With γ constant at a point, the same five items apply to P(w), so the citation is sound there too. The general cone case is not touched by this check.

## To repair in the text

- **F1.** In step 4, third item, replace "it is filled by follow-up §3.1, not by HSS" by: "it is the action of the trivialisation, a term in the factor's arguments, along the change of these arguments, by (CYL-ind)".
- **F2.** Add to (F-b): "I(1, θ)[σ] is never ≈ 1, since (ii) in instance form asks for ≈ over the head's own context. So a factor has only one trivialisation."
