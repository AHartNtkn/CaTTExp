# Does the equation half of the coherence rule follow? Associativity of arrows

*2026-12-29, "Derive the coherence rule's equations", ledger S162. Argument level, unread. Continues [cayley-and-contraction.md](cayley-and-contraction.md), and §1 is the reading of its §§2.2, 2.3 and 4 that was asked for. Rules as on `spec/kernel-summary.md`. I := ⟦D¹⟧ with the arrow i : 0 → 1. f ; g is f first.*

## 0. Outcome

**The question is open.** Write K₀ for the sheet with (coh) only for the operation case, identities and unit laws. Neither a derivation of all t ≡ u in K₀ nor a separating model is known. For associativity of arrows (cells composed inside a hom) there are two reductions:

1. **Theorem A.** In K₀, associativity follows from one closed statement: *min : (I, I ▸ I) has mix(I | I)*, so that min is a map I × I → I. The proof is a square in I × I, where composition is by components and unit laws are enough.
2. **Theorem B.** In K₀, associativity follows from (effective) at → for A = ⊤, E₀ = ⊤. This was a rule until 2026-12-28 and is now derived.

Neither closes the question. The proofs of both inputs that we have use associativity (§4). So what is left is to prove one of the two inputs without it, or to find a model of K₀ where both fail.

## 1. Reading of `cayley-and-contraction.md`

- **§2.2, Proposition 1: holds**, with two precisions.
  - *f does not occur in A.* Then A is over a subchain, and that may be x_n alone, when A is about maps x_n → x_n. That is not the chain without its last map, and there the source is the carrier, so (con) does not apply. One application of (coh) joins the two terms, or the context is replaced by the subchain first.
  - *Lower coherences in the ends of A.* They cause no difficulty in the Proposition as stated: A[f := 1] is a type over the shorter chain, literally, and (coh) is available there. They matter only for the stronger statement with (coh) over D⁰ alone, as the note says.
- **§2.3: the sketch is right, and more is true.** For a first factor f : x₀ → x₁, take the carriers x₁, x₂, … and the cells of the later factors as entries. The structure f ◃ Θ′ has the morphism (f, 1, …) to Θ′, whose cells are p⟨h⟩ ≡ p ; 1 followed by a unit law. The sources of A are over Γ. The same signature works for a factor in the *middle* that is a single map, with everything to its left over Γ. It works for types t → u too, since (con) at (mor) allows them. So exactly the contexts in which every factor has a cell remain.
- **§3, the directed associator: the two cells and their squares have the right types.** a and b are, up to unit laws, a max connection on p and a min connection on r, with q put before it.
- **§4: agrees with the sheet.** The comparison "the same notion, at an operation" is right for one input. For several inputs S⃗ is a tensor over I, and that case is not argued there. I checked item 2 against `naturality-independence.md` §1: (nat) fails there for a symbol without a body, and the other rules hold, descent included.

## 2. Theorem A

**min.** (arrow) gives m : (I, I ▸ I) with m(0, –) constant at 0, m(1, –) ≡ 1_I, m(–, 0) constant at 0 and m(–, 1) ≡ i. As an arrow between maps I → I it has the ends 1₀ and i, and its square is a unit law. No associativity is used. mix(I | I) for m says that its square is invertible at *generic* arrows of the two inputs, not only at i.

> **Theorem A.** In K₀, if m has mix(I | I), then (p ; q) ; r ≡ p ; (q ; r) for all composable arrows p : x → y, q : y → z, r : z → w of any object X.

*Proof.* By (prod), m gives a map I × I → I, also called m. Let Y := I \ᵐ X, whose points are maps I → X and whose arrows are maps I × I → X. The constant maps give K : X → Y.
1. Y has the arrows Kp : Kx → Ky, Kq : Ky → Kz, and ρ : Kz → r, which is m followed by r : I → X.
2. Let E := Kp ; (Kq ; ρ) : Kx → r, a composite in Y. Read it as Ê : I × I → X, with the first I the input of the points of Y and the second the direction of the arrow.
3. Evaluation at 0 and at 1 are maps Y → X, and maps preserve composites, by (nat). ρ is 1_z at 0 and r at 1. So
   ```
   E at 0  ≡  p ; (q ; 1)  ≡  p ; q            E at 1  ≡  p ; (q ; r)
   ```
4. In I × I both ways round the square are (i, i): (1, i) ; (i, 1) ≡ (i, i) ≡ (i, 1) ; (1, i). An arrow into a product is its two components, by (lift→) and (unit→), and the components are 1 ; i ≡ i and i ; 1 ≡ i.
5. Apply Ê. Its side (i, 0) is Kx, so 1_x. Its side (i, 1) is r. Its sides (0, i) and (1, i) are E at 0 and at 1. So (p ; q) ; r ≡ 1_x ; (p ; (q ; r)) ≡ p ; (q ; r). ∎

*Why this closes the gap of the other note.* There the square of a ; b had to be shown invertible. Here a composite in Y is an arrow of Y, so its square is invertible by the type of Y, and nothing is pasted. All the work is in making ρ an arrow of Y.

*With a parameter.* For arrows between maps W → X, use points of the residual W\X.

**Chains of any length and dimension** (sketch). Let t and u be parallel cells over a chain of n arrows of X, with equal value, built from composites and coherences. Put the arrow ρ in place of the last arrow r, and the constants K in place of the others. Then t in Y joins t(…, 1) to t(…, r) by a square, or by a cylinder for higher t. Three of its sides are the same for t and for u, once t ≡ u is known for r := 1. So t ≡ u at r := 1 gives t ≡ u at r, and the chain gets shorter. This is directed path induction for arrows, for types ≡ only. I have not written out the cylinders above dimension 2.

**Contexts with cells of dimension ≥ 2 in a hom** are not covered. The same method needs a pseudo arrow from the identity of a cell x to a cell γ : x → y, and that has to be formed in a hom of X and not in X, since a map I × I → X that is constant at both ends inverts its filler.

## 3. Theorem B

> **Theorem B.** In K₀, (effective) at →, for A := ⊤ and E₀ := ⊤, gives (q ; m) ; n ≡ q ; (m ; n) for all composable arrows of any object Z.

*Proof.* Let q : y → z, m, n be in Z. Take E₁ := Z and h := z : ⊤ → Z. Let G := G_→(z), with projection π : G → I. It is Z with one new point ∗ and an arrow λ : ∗ → z.
1. *Maps out of G.* For each arrow q′ : y′ → z of Z there is φ_{q′} : G → Z with i₁ ; φ_{q′} ≡ 1_Z and φ_{q′}(λ) ≡ q′.
2. *A factorisation.* λ is cocartesian over i. The arrow (λ ; m) ; n lies over (i ; 1) ; 1 ≡ 1 · i. So there is an arrow v of G over 1₁ with λ ; v ≡ (λ ; m) ; n.
3. *v comes from Z.* The map Z → ι₁\*G is invertible, so v ≡ i₁(w), moved along cells of type ≡, for an arrow w of Z.
4. *Which one.* Apply φ_{1_z}: (1 ; m) ; n ≡ 1 ; w. So w ≡ m ; n.
5. Apply φ_q to 2: (q ; m) ; n ≡ q ; (m ; n). ∎

*In words:* composing with λ is freely adjoined, so it can't tell the two sides apart, and every arrow q into z is an image of λ.

This uses only unit laws, and that maps preserve composites.

## 4. What the inputs rest on

**(effective).** On the sheet it is derived from (lift) into ⋆ and (universal). The proofs behind these use associativity:
- `fibrations-from-cells.md` Lemma 2, composition of lifts, says so.
- `descent-is-effectivity.md` Lemma 1, which (universal) at → uses, compares transport along a composite with the composite of the transports, so it needs that Lemma 2.
- `universality-from-last-structures.md` §5 uses η ; t ≡ 1: the lift ℓ : e → α(e, 1) of an identity is invertible. The factorisation gives s with ℓ ; s ≡ 1. For s ; ℓ ≡ 1 one compares ℓ ; (s ; ℓ) with (ℓ ; s) ; ℓ.

*An attempt to avoid them.* (lift) into ⋆ gives a family E over I with the ends ⊤ and Z and the transport z. A map E → Z with q on the lift can be made by hand, as an arrow of ∀(X; x : X → I, e : E ↓ X → Z). The proof of Theorem B then goes through, except that the map is not the identity on Z. It is ζ : Z → Z, ζ(e) := α(e, 1). What I get is
```
(q ; ζm) ; ζn  ≡  q ; w          with w the same for every q, so w ≡ ζm ; ζn
```
So associativity follows if ζ(m) ≡ m for a generic arrow m of Z.
- *At points* ζ(e) ≡ e holds without associativity: by (con) at (mor) it is enough to look at the object ⊤ ⊔ ⊤ with the points z and e. There ℓ is an arrow out of e, and the family with fibre ⊤ over e and ∅ over z shows that it is an identity.
- *At arrows* the same reduction leads to ζ(i) ≡ i in I. The naturality square of ℓ gives a directed cell between them, and s gives one back. A family that tells two arrows 0 → 1 of I apart has homs of I as its fibres, and that this is a fibration is what associativity gives. `connections-from-descent.md` §3a met the same obstacle.

**mix(I | I) for min.** It follows if every 2-cell of I is invertible. The proofs of this that I know go through the homs of I, so through comma fibrations, and `fibrations-from-cells.md` Proposition 1 proves that commas are fibrations with the associator.

**Where a separating model would have to differ.** By Theorem A, I × I is not the commuting square there: I has a 2-cell, at a generic parameter, that is not invertible. By Theorem B, (effective) fails at a cone. The directed associators exist in both directions, so the model has to tell "cells in both directions, at every level" from ≡. The sheet does tell these apart: no rule concludes a ≡ b from infinitely many cells. So a separating model is not excluded by anything here.

## 5. What this says about the sheet

Nothing changes on it. If either input gets a proof that avoids associativity, the first assumption loses the associativity of arrows. The interchange laws and contexts with several factors that all have cells remain to be done after that.

## 6. Items

| Item | Owner |
|---|---|
| mix(I \| I) for min, or (effective) at a cone, without associativity; or a separating model | "Derive the coherence rule's equations" (S162), and `conjectures/outbox/associativity-from-units.md` |
| Contexts with cells of dimension ≥ 2, and with several factors | the same thread |
| An independent reading of §§2 to 4 and of the prompt | "Check kernel derivations and decidability" |
