# Reading of §10.13 of `syn-pair-algebraic-gluing.md`: c by structural recursion on open terms

*2026-12-23, by "Prove the whole kernel sound". By hand, argument level. I did not write the repair, which comes from the normalization check's §8.*

## Verdict

**The recursion is right.** It is a standard computability definition, and it removes both cases where the measure failed: ev(a, g) at a face becomes a lookup, and ind's e is a subterm. **But one statement it relies on is asserted only for the `coh` case, and it has to hold for every case: the boundary/substitution lemma (L1).** Two smaller points (L2 and L3) need a sentence each. With L1–L3 written in, I know of no gap, and Lemma P_𝒞 can be recorded as checked at argument level.

## L1. The boundary and substitution lemma, for every case

The coh case needs "the boundary of the result agrees literally with the square of the substituted boundary". This is the lemma

> ∂⟦u⟧ρ = ⟦∂u⟧ρ  and  ⟦u[σ]⟧ρ = ⟦u⟧(⟦σ⟧ρ),  literally.

It has to be proved by the same induction, for all cases, because the coh case at a later term uses it at the earlier ones. Compositionality makes it true only if every clause looks at **the environment's cylinders and not at the syntax of the arguments**. That fails in the ev case as written: "for a at a face or a generic cell, a lookup; otherwise compose". Take u = ev(S, x) with ρ(x) the identity cylinder at g. Then u's square is "compose", but u[x := g] is a lookup. The two agree only up to clause 5's unit cell, not literally.

*Repair.* Dispatch on the cylinder ⟦a⟧ρ:
- if it is the identity cylinder at a generic cell or a face, it is a lookup;
- otherwise, it is ev(S, −)'s action on the cylinder ⟦a⟧ρ, which is a 𝒞-cell by (CYL-ind) or, under the new rule, by a `coh`, followed by the family at N(a) and clause 5.

With that, every clause is a function of the environment, and L1 follows by induction on u. The fillers of critical pairs are relative uniqueness or relative `coh` cells, chosen at the given boundary cylinders, so they too are literal on boundaries.

## L2. Families and their assembly

At a residual or a lim, a normalized cylinder is defined as the family of its tests. That is right for the recursion, but §10.4 needs c(T) to be a single `inv` 𝒞-cylinder. Two sentences should be added:
1. The family is assembled **only at the top**. For a closed T at a non-tensor output, c(T) is the row's relative cut (N5) of the family ⟦T⟧∅, at the literal boundary. Inside the recursion, families stay families. Otherwise "ev at a face is a lookup" would hold only up to the relative cut's ε.
2. **coh at a non-tensor output** acts on families componentwise, through ev's functoriality on `coh` (a clause-5 step). It is not in the list of heads under clause 1, but the earlier text (first check §1, N4) had it.

## L3. Multimap terms

Cuts ĥ, slot actions and multimap application take terms of multimap type, whose output is not a cell of an 𝒪-object. The definition gives normalized cylinders only at 𝒪-objects. So say that a multimap term f : (⟦θ⃗⟧ ▸ X) is evaluated as a function on environments for its inputs. In a probe context the only variables are generic cells of shapes, so multimap terms are built terms, and this is the Λ case with several inputs. ⟦ĥ(a⃗)⟧ρ is then the cut's step at the normalized arguments, followed by h's body at ⟦a⃗⟧ρ, and that call is structural on h.

## Checked and right

- *Termination.* The definition is structural recursion on u. The only extension of the environment is by identity cylinders (Λ), and in the ev case ⟦S⟧ρ is never called with a larger term. Coherence indices are syntax, so the coh case is structural.
- *Composite arguments.* The body is evaluated once at each g_i. These are separate calls on the same smaller body, so there is no blow-up in the recursion's order.
- *Row steps and heads at normalized arguments.* Right. A step at a non-normal argument is the argument's cylinder followed by the step at N(a). This is what Q1 of my second reading asked for, and it is now automatic.
- *ind.* Right, with §10.9 and M2. Under the new coherence rule with (coh-β), ind is a coh instance. The case becomes the coh case, with the pattern's instance conjugated and β as an atom (`canonicity-one-coherence-rule.md` §4). Nothing else changes.
- *§10.4* is unchanged, as the section says, given L2.
