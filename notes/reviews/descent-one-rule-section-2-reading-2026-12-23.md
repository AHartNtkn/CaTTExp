# Second reading: `descent-one-rule.md` §2 (the arrows e → h(e) are lifts)

*2026-12-23, "Settle the kernel mark judgment", at the coordinator's request. Argument level. "Extend classifiers and fibration colimits" reads it independently. The question I was asked to check first: does the proof use the clause it derives, or something that rests on it?*

## Verdict

**Right, and not circular.** With the plain pushout P(h) = q*E₀ ⊔_{E₀} E₁, the clause "the arrows e → h(e) are lifts" follows from the first two clauses of (effective) at →. So the rule has the same two clauses at ≡ and at →. There are four precisions (Q1–Q4). None changes the statement.

## What the proof rests on

| Input | Uses the third clause or descent at →? |
|---|---|
| Clause 1: G → S is a fibration | given |
| Clause 2: the ends are E₀ and E₁ | given |
| G is the pushout of total objects | definition of P(h) |
| Proposition 2 of `descent-is-effectivity.md` for G | **no.** Its proof uses Lemma 1 there (Π(G, Z) is cartesian), Inv(P) of G, and lift→. Lemma 1 compares two composites over W ⊗ ⟦[2]⟧, using (universal) at ≡, which comes from last structures |
| Λ, the lifts from (a, 0) to (a, i) | **no.** Clause 1 and lift→ |
| Fib soundness | **not used.** It is a fact about the model, not an input of the derivation |

The circle that `cells-and-ghost-disks.md` §3 had with L(h) does not arise. There the proof needed (universal) for L, and that comes from the third clause through Corollary 3. Here the proof needs only Proposition 2, which is (universal) in the P-form, and that holds without descent.

## The steps

1. ✓ **(Q1)** The two descriptions of a map F : G → Z have to be over the same pair (z₀, z₁). The pushout reads z₀ as M at the end 0. Proposition 2 reads it as F on ι₀*G. Clause 2 makes these the same inclusion of E₀, so β is a map between fibres over (z₀, z₁). Say this.
2. ✓ **(Q2)** "M ; F = M*(σ)" reads an arrow over c in Π(q*E₀, Z) as an arrow of 𝒞_Z. This holds because Π(q*E₀, Z) ≃ q*Π(E₀, Z), so an arrow over c goes to one over q(c) = 1. That is a limit computation, and it should be named. M* preserves composites, since it is a map. It is the identity at the end 0, so M*(x) = x. Hence β(x) = x ; v.
3. ✓ v is invertible, by the Yoneda step. Both z₀ := h ; z₁ and z₀ := t ; z₁ are objects of 𝒞_Z, and β is injective because it is an equivalence.
4. ✓ **(Q3)** "v lies over the end 1": with Z := G and z₁ := the leg, the cartesian lift R in Π(G, G) sends a point of G over s to the transport of it to the end 1, followed by the leg. So every component of v = M*(R) lies in the end 1. Add this line.
   **(Q4)** "a lift followed by an invertible arrow over an identity is a lift": j is stated by limits, so it is invariant under an invertible cell. That is the same remark as Lemma E in `fibrations-by-lifts-sheet-text.md` §2.

## Consequences

- (effective) at → can drop its third clause once P(h) is the glued object, as `descent-one-rule.md` §1 has it. The sheet's present form, with L(h) and "m is a lift" (my P12 edit), can be replaced by that text.
- "h ≅ t" also gives the transport clause of the old (effective): the vertical comparison is v, which is invertible.
