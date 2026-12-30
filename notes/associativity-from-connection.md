# Does the equation half of the coherence rule follow? Associativity of arrows

*2026-12-29, "Derive the coherence rule's equations", ledger S162. Argument level. §§2 to 4 are read, and Theorems A and B hold as stated (`reviews/associativity-from-connection-check-2026-12-29.md`); its C-1 is applied. The map E → Z of §4 and Theorem C of §4a are read and hold, with E-1, E-2 and F-1 to F-3 of that reading applied. §1, the chains in §2 and the remarks on (P) at the end of §4a are unread. Continues [cayley-and-contraction.md](cayley-and-contraction.md), and §1 is the reading of its §§2.2, 2.3 and 4 that was asked for. Rules as on `spec/kernel-summary.md`. I := ⟦D¹⟧ with the arrow i : 0 → 1. f ; g is f first.*

## 0. Outcome

**Yes, by a proof by hand.** Write K₀ for the sheet with (coh) only for the operation case, identities and unit laws. **K₀ with the equations over trees without cells proves every instance t ≡ u of (coh)** (§4h; each step is read). *Corrected 2026-12-30:* the condition on trees was missing. Those are the associativity laws of substitution f ∘ (…, g, …) for maps with several inputs (§7). For chains of maps with one input they follow from (nat), and the checker accepts that. For several inputs §8 has a proof by hand, which is unread (S184). The native checker accepts Proposition V and steps 1 to 4 of Proposition W for strings of up to four arrows, with the triangle and the pentagon (§6). Step 5 of Proposition W and the transfer to K₀ are by hand. *Until S182 is repaired (2026-12-30), the check of Proposition W, the triangle and the pentagon does not count:* `kcheck` takes an identity in a slot and an empty slot for the same term, which the sheet does not, and ten steps of vignette 172 use that. The check of Proposition V does not use 172. Whether another file uses the identification will show in the repair. No unchecked citation is left in the chain: the last step is taken by the route at the end of §4h, which avoids (H) and the older notes behind it (read, review Update 26). Theorem E stays as a second proof, with the condition of §4b.

The proof in one line each:
1. Associativity of arrows, from (lift) into ⋆ and (nat) (Proposition V, or §4f with the clause on lifts).
2. The walking arrow I has one arrow 0 → 1 (Proposition W). This is the researchers' argument with Lemma N in place of naturality of families.
3. Hence the pasting law (P), by the rectangle argument, and then (P⁺) (Theorem F).
4. Hence all equations, in every context (*The last step without the audit of (H)*, §4h; or Theorem E; for trees with several vertices also Proposition 1 of `one-pasting-rule.md`). This uses the equations over trees without cells (§7).

The clause of the sheet that lifts are no data is a theorem on the way (Proposition W, 5). So nothing is traded for the equations.

*What the other sections are.* §§2 to 4g are the way there, and they speak of (P) and (thin) as open. Theorems A to F and the Propositions in them are used or stand by themselves. **For the sheet:** `which-rule-carries-associativity.md`.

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
- `universality-from-last-structures.md` §5 uses η ; t ≡ 1: the lift ℓ : e → α(e, 1) of an identity is invertible. The factorisation gives s with ℓ ; s ≡ 1. For s ; ℓ ≡ 1 one compares ℓ ; (s ; ℓ) with (ℓ ; s) ; ℓ. The Rocq proof does the same: `OverIdentity.v`, removed since and last at commit d244e62fb, has the step "A ; (F ; A) ≡ (A ; F) ; A" as `cas` in `kq1`, and uses `cas` again in `left_inv`.

*An attempt to avoid them.* (lift) into ⋆ gives a family E over I with the ends ⊤ and Z and the transport z. A map E → Z with q on the lift can be made by hand, as an arrow of ∀(X; x : X → I, e : E ↓ X → Z). The proof of Theorem B then goes through, except that the map is not the identity on Z. It is ζ : Z → Z, ζ(e) := α(e, 1). What I get is
```
(q ; ζm) ; ζn  ≡  q ; w          with w the same for every q, so w ≡ ζm ; ζn
```
So associativity follows if ζ(m) ≡ m for a generic arrow m of Z.
- *At points* ζ(e) ≡ e holds without associativity: by (con) at (mor) it is enough to look at the object ⊤ ⊔ ⊤ with the points z and e. There ℓ is an arrow out of e, and the family with fibre ⊤ over e and ∅ over z shows that it is an identity.
- *At arrows* the same reduction leads to ζ(i) ≡ i in I. The naturality square of ℓ gives a directed cell between them, and s gives one back. A family that tells two arrows 0 → 1 of I apart has homs of I as its fibres, and that this is a fibration is what associativity gives. `connections-from-descent.md` §3a met the same obstacle.

### The map E → Z, written out

*2026-12-29, read, holds. It replaces the sketch in "An attempt to avoid them".* E → I is the family from (lift) into ⋆ with the ends ⊤ and Z and the transport z : ⊤ → Z. Write p for its map, α, ℓ for its lifts, ∗ for its point over 0, i₁ : Z → E for the end 1, and λ : ∗ → i₁ z for the lift of i at ∗. Let q : y → z be an arrow of Z.

1. *Transport to the end 1.* max gives a map I → [I, I], s ↦ (s → 1). Put R(e) := α(e, p e → 1), a map E → Z. Then R(∗) ≡ z, since the transport is z, and i₁ ; R ≡ ζ.
2. *Two arrows of* Π := ∀(X; x : X → I, e : E ↓ x → Z).
   - c₁ lies over the constant map 0. There E ↓ x is (E ↓ 0) × I, and c₁ is the projection to I followed by q. It goes from the constant y to the constant z.
   - c₂ lies over 1_I and is α ; R : E ↓ I → Z. At s = 0 it factors through the fibre at 0, which is ⊤, so it is constant at R(∗) ≡ z.
   - So c := c₁ ; c₂ is an arrow over 1₀ ; i ≡ i, that is, a map ĉ : E ↓ I → Z.
3. *The map.* φ_q(e) := ĉ(e, p e, 1). Then φ_q(∗) ≡ y. On the end 1 only c₂ counts, so i₁ ; φ_q ≡ ξ := ζ ; ζ, and neither ξ nor this cell depends on q.
4. *Its value at λ.* The arrow (λ, i) : (∗, 0, 1₀) → (i₁ z, 1, 1₁) of E ↓ I is a composite a₁ ; a₂. Here a₁ keeps ∗ and moves s along i, and a₂ is λ at s = 1. For the plain choice of a₁ the filler of a₁ ; a₂ is some cell of type ≡, not known to be the unit cell. *No pasting law is needed:* every filler here is a cell of type ≡, so (con) at (≡) contracts it, and a₁ can be chosen so that a₁ ; a₂ is (λ, i). The choice is made in E ↓ I, so it does not depend on q. In the same way a₁ is made from its parts over 1₀ and over i. On the first part ĉ is q. On the second part, and on a₂, only c₂ counts. So φ_q(λ) ≡ (q ; κ₁) ; κ₂ with arrows κ₁, κ₂ between points that are ≡ z, and neither depends on q.
5. *κ₁ and κ₂ are identities.* They are terms over (Z : ⋆, z : ⊤ → Z) alone. By (con) at (mor), that is (nat), for the morphism z : (⊤, 1) → (Z, z) and the covariant target Z, it is enough to have κ ≡ 1 at Z := ⊤, and there all arrows are identities. The same argument gives ξ(z) ≡ z. So φ_q(λ) ≡ q.
6. *Conclusion.* As in Theorem B, λ ; v ≡ (λ ; i₁ m) ; i₁ n with v ≡ i₁(w). Apply φ_q: (q ; ξm) ; ξn ≡ q ; ξw. At q := 1_z this gives ξw ≡ ξm ; ξn. (There φ(λ) is |c| for a cell c of type ≡, and |c| is cancelled by contracting c.) Hence
```
(q ; ξm) ; ξn  ≡  q ; (ξm ; ξn)
```
in K₀, for all composable q, m, n. ∎

With Theorem C (§4a) ζ ≡ 1, so ξ ≡ 1. So **K₀ with (P) proves associativity of arrows.** This uses (lift) into ⋆ and not (universal) or (effective).

**mix(I | I) for min.** It follows if every cell (S, ⟦D²⟧, T ▸ I) is invertible, with a parameter on both sides. The last gap alone, (S, ⟦D²⟧ ▸ I), is not enough: this is where `derive-connections.md` failed. The one written proof is `connection-marks.md`. It goes through comma fibrations, and `fibrations-from-cells.md` Proposition 1 proves that commas are fibrations with the associator. It is written for older rules, (GLB-Σ) among them.

*Corrected 2026-12-29.* An earlier version of this paragraph said that the present sheet has no proof. **With the whole of (coh) there is one,** from two results in other notes: I is `trunc 1`, so it has the `grpd_2` datum (`descent-and-what-it-gives.md` §4.5, at the pasting diagram D¹, checked), and then the top cell of every (S, ⟦D²⟧, T ▸ I) is invertible, in its gap (`groupoid-on-the-right.md` §9, Proposition D, read twice). The square of min at generic arrows is such a cell, by (tensor) and (shape). In K₀ this is no proof, since the first result goes through homs as free fibrations, so through associativity.

**Where a separating model would have to differ.** By Theorem A, I × I is not the commuting square there: I has a 2-cell, at a generic parameter, that is not invertible. By Theorem B, (effective) fails at a cone. The directed associators exist in both directions, so the model has to tell "cells in both directions, at every level" from ≡. The sheet does tell these apart: no rule concludes a ≡ b from infinitely many cells. So a separating model is not excluded by anything here.

## 4a. The gap at ζ, reduced to one pasting law

*Added 2026-12-29; Theorem C is read and holds.* The obstacle in §4 was ζ(m) ≡ m for an arrow m, that is: a cocartesian a : u → v over an identity is invertible. The usual proof needs a ; (s ; a) ≡ (a ; s) ; a. It can be replaced by a law about squares that contains no associator.

*Notation.* For u in E let u↓E have the points (x, r : u → x). An arrow r → r′ that keeps u fixed is an arrow y : x → x′ with a cell m : r ; y → r′. Write it [y; m], leaving out unit laws. [1; κ] is *vertical*. By (lift→) and (unit→), a cell [y; m] ≡ [y; m′] *that lies over the unit cell of y* gives m ≡ m′. So (P) is stated over the unit cell of y, and θ is used fibrewise over E.
```
(P)     [y; m] ; [1; κ]  ≡  [y; m · κ]                 m : r ; y → r′,   κ : r′ → r″,   m first in m · κ
```
In words: a triangle followed by a 2-cell is the triangle pasted with that 2-cell. This has equal values on both sides, so (coh) gives it. It is not an instance of a unit law: the left side is a composite in u↓E, and not a composite in E with an identity in it. So K₀ does not have it as a rule. It would follow from directed induction on κ, which (con) does not give for arrows inside an object.

> **Theorem C.** In K₀ with (P): let a : u → v be such that θ : v↓E → u↓E, w ↦ a ; w, is invertible over E. Then a is invertible.

*Proof.* θ preserves composites of arrows, since it is a map. Let s be the point with θ(s) ≡ 1_u, so a ; s ≡ 1_u. For a vertical arrow write θ[1; κ] = [1; aκ]. Ends are moved along a ; s ≡ 1_u without mention.
1. Let τ be the cell with θ[a; 1_{s ; a}] ≡ [a; τ], from the arrow s → s ; a. So τ : a → a ; (s ; a).
2. Let κ : s ; a → 1_v be the cell with θ[a; κ] ≡ [a; 1_a], from the arrow s → 1_v over a. Let κ′ : 1_v → s ; a be the cell with θ[1; κ′] ≡ [1; τ]. Both exist since θ is invertible over E.
3. *κ · κ′ ≡ 1.* By (P), θ[a; κ · κ′] ≡ θ[a; κ] ; θ[1; κ′] ≡ [a; 1_a] ; [1; τ] ≡ [a; τ] ≡ θ[a; 1]. So [a; κ · κ′] ≡ [a; 1].
4. *κ′ · κ ≡ 1.* By (P), [a; τ · aκ] ≡ [a; τ] ; [1; aκ] ≡ θ([a; 1] ; [1; κ]) ≡ θ[a; κ] ≡ [a; 1_a]. So τ · aκ ≡ 1. Hence θ[1; κ′ · κ] ≡ [1; τ] ; [1; aκ] ≡ [1; τ · aκ] ≡ [1; 1]. This is (P) at y = 1, which is free: the hom maps into u↓E, and maps preserve composites.
5. So s ; a ≡ 1_v by (eqv), and with a ; s ≡ 1_u, a is invertible. ∎

All of it holds with a parameter, so for a cell a between maps T → E.

**Consequence.** ℓ at an identity is cocartesian over an identity, so θ is invertible there and ζ ≡ 1_Z as a map. With the map E → Z of §4, associativity of arrows follows in K₀ from (P).

**What is left** is (P). Write ŷ := [y; 1] : r → r ; y.
- *(P) has two parts.* For m = 1 it says ŷ ; [1; κ] ≡ [y; κ]. Given that, (P) for general m says (ŷ ; [1; m]) ; [1; κ] ≡ ŷ ; ([1; m] ; [1; κ]), if m · κ is taken to be composition in the hom. So (P) does contain one special associativity in u↓E, of a triangle with two vertical arrows, although it does not look like it.
- *What I tried.* Moving y to an identity with a connection, and comparing both sides as maps out of the object of all [y; m]. Each gives a directed cell between the two sides of (P), and one in the other direction from the other gap, one dimension higher than before. None gives a cell of type ≡.
- *What this suggests.* Every direct argument in K₀ gives cells in both directions at every level, and (eqv) needs cells of type ≡ to start from. That is how a separating model would behave, but it is no proof of independence. I have no model.

## 4b. From arrows to all pasting diagrams in one hom

*Added 2026-12-29. Theorem D is read and holds, given (H) and associativity with parameters (review §11, H-1 to H-4 written in). The first part of the audit of (H) is read too, and holds (review §12, I-1 and I-2 written in). The end is read in part, as marked there (review §13).* This says what associativity of arrows would be worth. It concerns contexts with one factor: a globular pasting diagram P of points and cells of an object X, or of a residual W\X.

> **(H)** For a pasting diagram C = ΣP₁ ∨ … ∨ ΣP_m the map P_{i+1} × … × P_j → Hom_C(i, j), (x_{i+1}, …, x_j) ↦ x_{i+1} ; (… ; x_j), is invertible for i ≤ j, and Hom_C(i, j) = ∅ for i > j.

On the sheet (H) is `descent-and-what-it-gives.md` §4.5. Its proof uses more than associativity: see the audit below.

> **Theorem D.** In K₀ with associativity of arrows, with parameters on both sides, and (H), any two parallel cells of ⟦P⟧ that are composites of the generators and have the same value are ≡.

*Proof.* Call the value of a composite its cell in the free strict ω-category on P. Induct on the dimension of P. The hypothesis is that the identification of the cells of ⟦P_i⟧ with strict cells sends binary composites to strict composites, and that the Theorem holds for P_i.
0. *Points.* The points of ⟦P⟧ are its vertices, by §4.5 step 2 there with (img). They are discrete: i ≡ j gives an arrow j → i, and Hom(j, i) = ∅ for i < j. The arrows i → i form ⊤, so there are no loops.
1. *Cells of ⟦P⟧.* By (H) and induction the cells of ⟦P⟧ between vertices form sets, and these are the sets of cells of the free strict ω-category, since that has the same homs. Under this identification, composition of two arrows of ⟦P⟧ is concatenation of tuples, by associativity. Two n-cells composed along a point are arrows with the parameter ⟦Dⁿ⁻¹⟧, which stands to the right of I, in the gap (I, ⟦Dⁿ⁻¹⟧ ▸ ⟦P⟧). So their composite is concatenation by associativity in that gap, taken as a cell between maps and not only at points. Composition along a cell of dimension ≥ 1 takes place in a hom, that is, in a product of ⟦P_i⟧, so it is strict by induction.
2. *Composites over Q.* Let c : s → t be an operation-case coherence over Q, of dimension n. The top cells of ⟦Q⟧ are determined by their two ends: by (H) this goes down to arrows of a string of points, of which there is at most one for given ends. Factors of Q of lower dimension contribute cells above their dimension. These are identities, and unique by induction. So c is the total cell of Q as soon as s and t have their strict values, which holds by induction on the dimension of the cell. In particular c is ≡ to any composite of binary composites with the same ends.
3. *Any composite.* By 2 every composite is an iterated binary one, and by 1 those have their strict values. So two composites with the same value are the same element of a set, and are ≡. ∎

A coherence t ≡ u over P in X is the image of the one in ⟦P⟧ under the map ⟦P⟧ → X that names the diagram. So under (H) **associativity of arrows, with parameters, gives the whole equation half of (coh) for diagrams in one hom,** interchange inside a hom included.

**Audit of (H).** *2026-12-29.* I went through `fibrations-from-cells.md` §§2, 3 and 5, `universality-from-last-structures.md` §§1 and 5, `descent-is-effectivity.md` §§1, 2, 4 and 5, `descent-one-rule.md` §2, and `descent-comparison-form.md` §3. Each use of an equation is of one of these kinds:

| Use | Where | Status in K₀ |
|---|---|---|
| unit laws | throughout | assumed |
| a map preserves composites | throughout | a rule |
| interchange of two whiskerings along a point | naturality of composition | holds: composition is a map out of the cartesian product Hom(a, b) × Hom(b, c), since arrows at a common parameter W are a map into the limit, naturally in W. In a product (α, 1) ; (1, β) and (1, β) ; (α, 1) are both (α, β) |
| equations between cells ≡ over a string of arrows (X-1, V-2) | the third component of a point of Q: `extension-by-comma.md` §2, `fibrations-by-lifts.md` §2 | step 4 of Proposition W (§4h). *Added later: the first form of the audit missed this kind* |
| associativity of arrows, with parameters | Lemma 2 and Proposition 1 of `fibrations-from-cells.md`, (tr-comp) | the hypothesis |
| **composites in a limit are pasted** | "fact (i)" of `fibrations-from-cells.md` §1, used in Proposition 1 and Lemma 1, so in every use of W ↓ C as a free fibration | **not associativity** |

The last row is
```
(P⁺)    [y; m] ; [y′; m′]  ≡  [y ; y′;  (r ; (y ; y′) ≡ (r ; y) ; y′) · (m ▹ y′) · m′]
```
in u↓E, and the same for squares in [I, E]. (P) of §4a is the case y′ = 1. So **(H) is not known to follow from associativity alone.** The hypothesis under which the plan works is (P⁺) and not associativity. This is no loss for the plan, since (P) is what has to be proved anyway, and it gives associativity.

*From (P) to (P⁺).* Write ŷ := [y; 1], so [y; m] ≡ ŷ ; [1; m] by (P).
1. By associativity, which (P) gives, the left side is ŷ ; ([1; m] ; ŷ′) ; [1; m′].
2. [1; m] ; ŷ′ ≡ ŷ′ ; [1; m ▹ y′]. This is the square of a map F : Hom(u, x) × I → u↓E at m and the arrow i of I, and F is defined on ×, so the square is invertible. F is 1 × j followed by composition Hom(u, x) × x↓E → u↓E, where j : I → x↓E is the arrow from (x, 1) to (x′, y′) made from y′ and min. F(r, i) ≡ ŷ′ by units only.
3. So by (P) all that is left is ŷ ; ŷ′ ≡ [y ; y′; assoc]. It is enough to take r = 1: the map r ; – : x↓E → u↓E sends [w; 1] at y to [w; assoc], which is ŵ ; [1; assoc] by (P). So this uses (P) once more, and associativity with parameters. There ŷ ; ŷ′ is [y ; y′; ω] for a 2-cell ω from y ; y′ to itself, natural in y and y′, and ω ≡ 1 if y or y′ is an identity. **Open:** ω ≡ 1 in general. For the string of two arrows it says that a certain 2-cell of ⟦[2]⟧ from the long arrow to itself is trivial.

*What is known of ω (read; the first two hold, the directed 3-cell of the third is not checked).* Write ω(y, w) for the 2-cell with ŷ ; ŵ ≡ [y ; w; ω(y, w)], at r = 1 and leaving out associators.
- *ŷ is cocartesian iff ω(y, w) is invertible for every w.* An arrow over w out of the end of ŷ is ŵ ; [1; k], by (P). Composing with ŷ gives [y ; w; ω(y, w) · k], by associativity and (P). So composition with ŷ is k ↦ ω(y, w) · k. Hence "(P) makes ŷ cocartesian" can't be used to prove ω ≡ 1 without a separate argument that ω is invertible.
- *ω is a normalised 2-cocycle.* The two bracketings of ŷ ; ŵ ; v̂ give ω(y ; w, v) · (ω(y, w) ▹ v) ≡ ω(y, w ; v) · (y ◃ ω(w, v)), and ω is trivial if y or w is an identity. A normalised 2-cocycle need not be trivial, so this alone does not give ω ≡ 1.
- *If ω is invertible and ω · ω ≡ ω, then ω ≡ 1.* On ⟦[2]⟧ the section s ↦ (0 → s) of 0 ↓ ⟦[2]⟧ gives a directed 3-cell between ω and ω · ω, but no cell of type ≡. This is the pattern of §4a again: directed cells one dimension higher.

*The rest of the audit (read by a second reader with one level of citations, and agrees: review §16).* Lemmas 1 to 3 of `descent-comparison-form.md`, Proposition 9 of `descent-is-effectivity.md` §7, `full-by-image.md` §4 and Theorem 2 of `descent-and-what-it-gives.md` use the results of the table, (tr-comp), and cells of type ≡ that are contracted by (con). I found no further kind of equation in them, and no pentagon. The one text that leaves equations unnamed is `descent-from-algebras.md` §§2.1 and 2.5, which says "up to (coh)" twice. It is cited for Lemma 1 of `descent-and-what-it-gives.md`, that W ↓ C is the free family on s : W → C. It is not needed there: Proposition 1 and the Theorem of §5 of `fibrations-from-cells.md`, at q := s, prove the same for the present form of Fib, and their equations are in the table. So, up to deeper citations, **(H) holds in K₀ with (P⁺).**


Contexts with two or more factors that have cells, whose free object is a tensor ⟦P₁⟧ ⊗ … ⊗ ⟦P_k⟧, are in §4c.

## 4c. Several factors: all of (coh) from (P⁺)

*Added 2026-12-29. Read, holds (review §14, J-1 to J-4 written in). Conditional on the audit in §4b, since it uses (DESC-maps) and Yoneda.* The free object of a context is ⟦P₁⟧ ⊗ … ⊗ ⟦P_k⟧. Call an object X *gaunt* if its n-cells form a set for every n ≥ 0, that is, if Core([⟦Dⁿ⟧, X]) is a set.

> **Lemma G.** Assume K₀ with (P⁺). Let X be gaunt. Then the cells of X with their binary composites form a strict ω-category C(X).

*Proof.* Units are assumed. Associativity along a k-cell is associativity of arrows in an iterated hom of X, with parameters. Interchange is the row of the table in §4b. All these are equations between elements of sets, so there is nothing further to check. ∎

> **Lemma H.** Assume K₀ with (P⁺). Let A be gaunt. Then A ⊗ I is gaunt.

*Proof.* The points are Core(A) ⊔ Core(A) (`descent-is-effectivity.md` §4). An (n + 1)-cell is a pair of points and an n-cell of the hom between them, so it is enough that the homs are gaunt.
1. Between two points at the same end the hom is that of A. From the end 1 to the end 0 it is ∅ (Lemma 2 of `descent-comparison-form.md`).
2. *From (a, 0) to (x, 1) it is the object of pairs* (u : a → a′, v : a′ → x), that is, the fibre over x of the free fibration T(a↓A). *Proof.* Let R be the family over A ⊗ I glued from a↓A, T(a↓A) and η : a↓A → T(a↓A). For every family F over A ⊗ I, a map of fibrations R → F is, by (DESC-maps), a map h₀ : a↓A → F₀, a map h₁ : T(a↓A) → F₁, and a cell t ∘ h₀ ≡ h₁ ∘ η. By Yoneda h₁ is the same as h₁ ∘ η, so h₁ and the cell can be contracted. By Yoneda again h₀ is a point of F over (a, 0). So R is free on the point 1_a, and R ≃ (a, 0) ↓ (A ⊗ I), by Lemma 1 of `descent-and-what-it-gives.md`. *Check:* for A = I, a = 0 and x = 1 it is I, that is, the two ways round the square and one 2-cell. The direction of this 2-cell is the one of (arrow) on the sheet at j = 1, from s[i] ; q to p ; t[i]. With the other direction the fibre would be the opposite of the hom in its 2-cells, and it would still be gaunt.
3. This object is a limit made from A and [I, A]. An n-cell of [I, A] is a map out of ⟦Dⁿ⟧ and I into A. By (arrow) it is a tuple of cells of A, so [I, A] is gaunt. Limits of gaunt objects are gaunt. ∎

> **Theorem E.** Assume K₀ with (P⁺). In ⟦P₁⟧ ⊗ … ⊗ ⟦P_k⟧ any two parallel composites of the generators with the same value in the Gray tensor product of the free strict ω-categories are ≡. So **the whole equation half of (coh) follows.**

*Proof.*
1. *Cubes are gaunt,* by Lemma H, starting from ⊤. So step 4, whose proof uses nothing else, gives a strict functor from the strict cube to C(Q), for every cube Q. Step 2 uses this.
2. *Each ⟦P⟧ is a retract of a cube.* For strict ω-categories, with strict functors, this is known: T. Campion, "Cubes are dense in (∞,∞)-categories", arXiv:2209.09376, Theorems 2.1 and 2.2. There m-cube ∨ n-cube is a retract of the (m + n)-cube, and Σ of the n-cube is one of the (n + 1)-cube, both as strict categories with two base points. Every ⟦P⟧ is built from ⊤ by Σ and ∨. The two strict maps give maps here. The section sends the generators of P to cells of C(Q). The retraction sends each generator a₁ ⊗ … ⊗ a_n of the cube to a cell of C(⟦P⟧), dimension by dimension, with the right boundary by (arrow) and Theorem D. The composite is 1 on generators, by Theorem D, and all the objects are gaunt, so it is ≡ 1.
3. *The free object is gaunt.* It is a retract of a tensor product of cubes, which is a cube, and a retract of a gaunt object is gaunt.
4. *The strict functor.* Let S be the strict Gray tensor product. It is free on its generators. The generators of X := ⟦P₁⟧ ⊗ … ⊗ ⟦P_k⟧ have the boundaries of those of S, since (arrow) takes them from there. So there is a strict functor S → C(X) that sends generators to generators.
5. *Conclusion.* An operation-case coherence over Q is ≡ to an iterated binary composite in ⟦Q⟧, by Theorem D, so in X too. So every composite in X is the image of its value under S → C(X). Two composites with the same value are the same element of a set. ∎

**What this says.** (P⁺) is itself an instance of (coh). So, up to the audit, *the equation half of (coh) is equivalent to (P⁺) over K₀*: two arrows in a comma compose by pasting. By §4b that is (P) together with ω ≡ 1. Everything left of S162 is in this one law.

**What a separating model has to look like** *(a constraint, not a model).* In the smallest case ω is a 2-cell of ⟦[2]⟧ from the arrow 0 → 2 to itself. The arrows 0 → s → 2 give, for s from 0 to 1 and from 1 to 2, two more such 2-cells N and N′. If all 3-cells are taken to be identities, naturality of ω in s gives N · ω = N and ω · N′ = N′. These equations and the cocycle identity do not force ω = 1: ω = N = N′ = e with e · e = e satisfies the first two. So the thing to look for is an *idempotent* ω that is not invertible, and not a twist by an invertible cocycle. Whether the rules on families allow it is open: the lift of an arrow in u↓E would have to come from a splitting of e.

## 4d. (P) gives (P⁺)

*Added 2026-12-29. Read, holds (review §17).* The cell ω of §4b is trivial, by the argument of Theorem B with the family E → I and the maps φ_q : E → Z of §4 in place of (effective).

*ω without (P).* For y : x → x′ and w : x′ → x″ in X, ŷ ; ŵ in x↓X lies over y ; w. So it is [y ; w; ω(y, w)] for a 2-cell ω(y, w) from y ; w to itself, and this needs no (P). It is preserved by every map X → X′, and ω(1, w) ≡ 1 and ω(y, 1) ≡ 1 by units.

> **Theorem F.** In K₀, if ζ ≡ 1 (so with (P), by Theorem C, or with associativity), ω(q, m) ≡ 1 for all composable q, m. Hence **(P) gives (P⁺)**.

*Proof.* Let q : y → z and m : z → z′ be arrows of Z. Let E be the family over I with ends ⊤ and Z and transport z, and λ : ∗ → i₁ z its lift. Since ζ ≡ 1, also ξ ≡ 1, so i₁ ; φ_q ≡ 1 and φ_q(λ) ≡ q, for every q with target z.
1. Put ω_E := ω(λ, i₁ m), a 2-cell from λ ; i₁ m to itself. The map p : E → I sends it to ω(i, 1) ≡ 1.
2. λ is cocartesian, and Inv(P) is an equivalence of objects, so it holds for 2-cells too. So there is ω″ : i₁ m → i₁ m over the identity with λ ◃ ω″ ≡ ω_E. Being over an identity it lies in the fibre: ω″ ≡ i₁(ω₀) for a 2-cell ω₀ : m → m of Z.
3. Apply φ₁, for q := 1_z. It sends λ to 1_z, so ω_E to ω(1_z, m) ≡ 1, and λ ◃ ω″ to 1_z ◃ ω₀ ≡ ω₀. So ω₀ ≡ 1, and ω_E ≡ 1.
4. Apply φ_q. It sends ω_E to ω(q, m). So ω(q, m) ≡ 1.

With (P), §4b reduces (P⁺) to this. ∎

**So the one law left is (P).** Up to the audit in §4b, the equation half of (coh) is equivalent to (P) over K₀. In particular the idempotent ω at the end of §4c is no way to a separating model in which ζ ≡ 1: (P) itself has to fail.

**A case of (P) in K₀.** The same argument without ζ ≡ 1 gives (P) for m = 1, y = q and κ = q ◃ ξ(κ₀), for κ₀ : 1_z → b in Z. In E, λ̂ ; [1; λ ◃ i₁κ₀] is [λ; κ′], where κ′ lies over the identity by units. So κ′ ≡ λ ◃ i₁κ₁, and φ₁ gives ξκ₁ ≡ ξκ₀, since (P) at y = 1 is free. Then φ_q gives the claim. Theorem C uses (P) for such κ, but also for the cell s ; a → 1_v, which is not of this form. That is what is missing.

## 4e. (P) holds in truncated objects

*Added 2026-12-29. Read twice, holds; the repairs L-1 to L-3, M-1 and M-2 are written in (review, Updates 10 and 11).* It makes precise the remark in §4a that every direct argument gives directed cells one dimension higher.

> **Proposition T.** In K₀, (P) holds, for every m, in every object that is `trunc n` for some n.

*Proof.* Induct on n, for all objects at once. Let X be `trunc n`. Fix y and m : r ; y → r′, and let H be the hom that contains r′. It is `trunc (n − 1)`, so (P) holds in it by induction. For κ : r′ → s write [y; m] ; [1; κ] = [y; Φ(κ)]. So Φ is a map from r′ ↓ H to r ; y ↓ H over H, and Φ(1) ≡ m by units. The claim is Φ(κ) ≡ m · κ.
1. *One direction.* Let κ̂ : 1 → κ be the arrow [κ; 1] of r′ ↓ H. Φ(κ̂) is an arrow from m to Φ(κ) over κ. By (lift→) it is a 3-cell f : m · κ → Φ(κ) of X, natural in κ and trivial at κ = 1.
2. *The other direction.* Use naturality in r′. On the object of triples (r′, m, κ : r′ → s), with s fixed, there is the arrow (r′, m, κ) → (s, m · κ, 1) made of [κ; 1] and the unit law for κ. Φ sends it to an arrow from Φ_m(κ) to Φ_{m·κ}(1) ≡ m · κ over 1_s. By (lift→) and units this is a 3-cell g : Φ(κ) → m · κ, natural in κ and trivial at κ = 1.
3. *One dimension up.* w := f ; g is an endocell of m · κ, natural in κ and trivial at κ = 1. The image of κ̂ under κ ↦ (m · κ, w_κ) is a filler whose ends are composites of [κ; 1] with vertical cells. To read it as a cell between w and 1 one needs (P) in H and its homs, one dimension lower. This is the induction hypothesis, and not a unit law. The other gap gives a cell in the other direction. The same holds for g ; f, and for the composites of the new cells, in every dimension.
4. *The end.* In dimension n + 1 all cells of X are invertible, so the last cells are of type ≡. Going down with (eqv), each pair of cells before them is a pair of inverses, and so f is invertible. For n ≤ 2 f is invertible at once. Hence Φ(κ) ≡ m · κ. ∎

**What this says.**
- *In a separating model (P) fails in an object that is not truncated at any n.* There are two cases. (i) Some object has (P) failing, while (P) holds in all its iterated homs. Then steps 1 to 3 give the endless tower: f has inverses up to cells that have inverses, and so on, and f is not of type ≡. (ii) Every object where (P) fails has an iterated hom where it fails again, and so on down without end. Then nothing is said about a tower. The idempotent ω of §4c, in a setting where all 3-cells are identities, is no candidate, since (P) and so ω ≡ 1 would hold there, if the families that Theorems C and F use are truncated too.
- *In case (i) the missing step is a limit.* K₀ with (P) in the homs gives f, g and all the higher cells, each by the same term. A rule "such a tower is of type ≡" would exclude case (i), but it has infinitely many premises, and the standard model with inductive equivalences does not satisfy it in general. So it is no candidate for the kernel.
- *A smaller question.* If ⟦D²⟧ is `trunc n` for some n in K₀, then (P) for m = 1 holds in it at the generic κ, and so everywhere. For general m the same holds with the free object on (r, y, r′, m, κ) in place of ⟦D²⟧. On the full sheet these are `trunc 2`, by (H) and (P⁺), so by (P) itself.

## 4f. Associativity from "lifts are no data"

*Added 2026-12-29. Read; valid as a derivation, with Z-1 and Z-3 of the review (Update 14) written in. It does not show that associativity follows from units alone.* The researchers proved associativity from the axioms of the prompt and an assumption that families are natural in their data (`conjectures/outbox/associativity-from-units-followup-answer.md`). The sheet has a clause that does the same work. A morphism between structures over ⋆ has an equivalence of families as its component at El, and "lifts and inverse data are properties and get no component" (sheet §6, *Structures and morphisms*). Call this clause **(no-lift-data)**. An equivalence F ≡ G over ⋆ is an equivalence of total objects over the base, and the lifts may differ.

> **Proposition Z.** In K₀ with (no-lift-data), let F be a family over ⊤ with total object Z and any lifts α, ℓ. Then ζ := α(–, 1) ≡ 1_Z.

*Proof.* Let F₀ be the family Z → ⊤ whose lifts are identities. It is a family by units alone. The identity of Z is a cell c : F₀ ≡ F over ⋆, since nothing is asked about the lifts. For a generic G with c : F₀ ≡ G, let θ be the map of total objects that c gives. The statement is θ followed by α_G(–, 1) ≡ θ, a cell ≡ between two maps of total objects over ⊤. By (con) at (≡) it is enough to give it at G := F₀, c := refl, and there α(e, 1) is e. At G := F it is ζ ≡ 1. ∎

(The first version used (nat) with the total object as a covariant target. That is not legal. With (nat) the two sides have to be read as cells between families.)

**Consequence.** For the family E → I of §4 this gives ζ ≡ 1 at the end 1, hence ξ ≡ 1, and the result of §4 is associativity of arrows. With Theorem F ω ≡ 1 too. No equation of (coh) other than units is used.

**Why this is a trade and no proof of redundancy.** *(Before §4h, which proves the clause without the equations, so that nothing is traded.)* On the sheet (no-lift-data) is not an assumption: it is justified by the theorem that Fib(X) is a property (`fibrations-by-lifts.md` §2), whose proof uses associativity and interchange. Without the equations of (coh) that theorem is not available, so the clause would be an assumption, and it is at least as strong as associativity. So the text of the sheet has associativity twice: in (coh), and in this clause. Which of the two should carry it is a question for the sheet. It is recorded in S162.

**What is left, whichever carries it,** is (P). By §5 of the researchers' answer it follows, with associativity, from one case on the diagram with two composable arrows r, y and one 2-cell k : r ; y → t:
```
(†)     [y; 1] ; [1; k]  ≡  [y; k]
```
*Which composite of 2-cells.* In (P), m · κ is composition in the hom, taken as an object. Then (P) at y = 1 is free, since the hom maps into u↓E. If · is the 2-cell composite of (coh) instead, the case y = 1 has to be added (P-1 of the review). That the two composites agree is itself an equation of (coh). It follows afterwards: with (P⁺) a top cell of a pasting diagram is determined by its ends (Theorem D, step 2).

## 4g. The last case is one hom: 0 → 1 in I

*Added 2026-12-29. Read, holds; Q-1 and Q-2 of the review (Update 15) are written in. The part on the cone test is not read.* Three further notes of the researchers (`conjectures/outbox/associativity-from-units-interval-test.md`, `…-chain-comparison.md`, `…-rectangle.md`) reduce (P) to a statement about the walking arrow I = ⟦D¹⟧. Write K for the object Hom_I(0, 1), and i for its point. All of this section is in K₀ with associativity and the naturality of families in their data, that is, with (no-lift-data) of §4f.
```
(thin)     K ≡ ⊤          every arrow 0 → 1 of I, with any parameter, is i
```
> **Their result.** (thin) is equivalent to (P).

(thin) ⟸ (P) is also in our notes: it is (H) at D¹. The new direction starts from a proof that u ↓ X → X is a family. The lift is H(r) / M(y), a square identity above a minimum, and the inverse of its comparison is written with a maximum. It needs only that the two composites of a minimum and a maximum are identity squares, and with (thin) they are. My reading of the three notes is in `reviews/associativity-from-units-answer-check-2026-12-29.md`.

So a separating model with (no-lift-data) is a model in which **the walking arrow has a second arrow from 0 to 1.** The next two facts say what such an arrow t : 0 → 1, with a parameter S, looks like. For p : x → y in X write pᵗ for the composite of t with the map I → X that names p.

> **Lemma K1 (families do not see t).** For a family F over I with ends E₀, E₁ and transport h, transport along t is h.

*Proof.* In I × E₀ the arrow (t, 1_e) is cocartesian over t, by units in the second factor. The pair (1, h) is a map of data from (1 : E₀ → E₀) to (h : E₀ → E₁) over ⊤. So it gives a map I × E₀ → E over I that preserves cocartesian arrows and is h on the fibre over 1. It takes (t, 1_e) to a cocartesian arrow over t from e to h e. Here e is generic. ∎

> **Lemma K2 (t acts on every hom).** p ↦ pᵗ keeps the ends of p and is natural in X. Also 1ᵗ ≡ 1, (p ; q)ᵗ ≡ pᵗ ; qᵗ, pⁱ ≡ p. There are 2-cells p → pᵗ and pᵗ → p, equal to 1 at t = i.

*Proof.* The first claims hold since t has the ends 0 and 1, and I → ⊤ kills t. For composites take the free pair of arrows J. By (1) of the chain comparison, Hom_J(0, 2) ≡ K × K by the two collapses. Both sides have the components (t, t). For the 2-cells, take the square with constant top and left side, bottom p, right side p and filler 1. Precompose it with t in one of its two variables. By (arrow) this is a 2-cell between p and pᵗ, and the other variable gives the other direction. ∎

In the first of these cells the parameter S stands on the left, and in the second between the two factors I. So they are not yet natural in the same gap. *Later:* `conjectures/outbox/associativity-from-units-endomorphisms.md` §3 gets both directions in the same gap, from a minimum and a maximum with the same filler (read, holds).

**What this says.**
- *The argument that the universal property of families forces t ≡ i does not exist in this form.* Families can't tell t from i (K1), unless 0 ↓ I is itself a family, and that is the claim. So (con) at (mor) and descent, used on families that are glued from given ones, can't prove (thin).
- *Shape of a separating model.* Every hom carries an action of the monoid K, compatible with composition. K has cells from i to every point and back. Nothing is shown about the levels above that (they have the two cases of §4e). If K is not ⊤, it is not truncated at any n: Hom_I(1, 1) ≡ ⊤ and Hom_I(1, 0) ≡ ∅ by the family {1} → I, and Hom_I(0, 0) ≡ ⊤ by the cartesian family {0} → I. So if K is truncated, I is too, Proposition T gives (P) in I with parameters, and that gives (thin).
- *One attempt, without result.* Take (∞, ∞)-categories with inductive equivalences, and call a map K → Hom_X(x, y) an arrow, for a fixed K with that property. Units and associativity hold, by the diagonal of K. (arrow) is the problem: a square on edges p, q, p′, q′ has a filler p(a) ; q(b) → p′(a) ; q′(b) for independent a and b, and the 2-cell in (arrow) has a = b. The two are related by cells in both directions, not by an equivalence as (arrow) asks. So this is not a model as it stands, and no model is known.

**The same statement as a contraction.** *From `conjectures/outbox/associativity-from-units-cone-test.md`, §1 checked by me.* (thin) is equivalent to:
```
(cone)     there is a map P : I × I → I with P(–, 0) ≡ 1_I and P(–, 1) constant
```
*(cone) ⟹ (thin), by units only.* Let v be the constant value. P(1, –) is an arrow 1 → v, and an arrow out of 1 stays at 1, so v ≡ 1 and P(1, –) ≡ 1. Put d := P(0, –) : 0 → 1. Let a : 0 → 1 be any arrow, with a parameter. In I × I the arrow (a, i) is (a, 1) ; (1, i) and also (1, i) ; (a, 1), by units in each factor. P sends the first to a ; P(1, –) ≡ a and the second to d ; 1 ≡ d. So a ≡ d for every a. ∎

*(thin) ⟹ (cone):* max is a map I × I → I by the rectangle note §1. So with (no-lift-data) these are all one statement: (P), (thin), (cone), and "min and max are maps out of I × I", the hypothesis of Theorem A. By the cone test it is also enough to have a map E → I that is 1 on the fibre over 0, where E → I is the family with transport I → ⊤.

**The same statement about endomorphisms.** *From `…-endomorphisms.md`; read twice, holds.* (thin) holds iff every arrow i → i in K has a left inverse, for the ordinary composition of arrows in K. No parameter is needed. Every such arrow has arrows to and from 1_i one level up, so a separating model needs an endomorphism of i that is joined to 1_i in both directions and still has no left inverse.

**Truncated objects need nothing but units.** *From `…-padding.md`; read twice, holds (review, Update 18).* The proof there uses the operation case of (coh), the unit laws and (eqv). So it is a proof in K₀, without (no-lift-data) and without (P):

> **Proposition U.** In K₀, let P be a globular pasting diagram and let x, y be parallel composites over P with the value of its total cell. Then x ≡ y in every object that is `trunc n` for some n.

So for one diagram, a failure of an equation of (coh) needs an object that is not truncated at any n. Proposition T said this for (P).

*Several factors.* Write K₀⁺ for the sheet with all directed instances of (coh), that is, all types t → u with exactly one cell in 𝔉, and with only the equations t ≡ u left out, except identities and units.

> **Proposition U⁺ (read, holds; review, Update 19).** In K₀⁺, let x, y be parallel composites of dimension r ≥ 1 over shapes P₁, …, P_k that stand together in one gap, with the same value in the Gray tensor of the free strict ω-categories. Then x ≡ y in every object that is `trunc n` for some n. Only the values have to agree: x and y need not use the whole of the shapes.

*Proof.* Attach the globe g : a → b, of dimension r + 1, at the first vertex of P₁, and let v₀ be the first vertex of P₂ ⊗ … ⊗ P_k. Then a ⋆ x means (a ⊗ v₀) followed by x. The padding argument goes through word for word, at every depth, if (a ⋆ x) → (b ⋆ y) has a coherence. That is the Lemma. ∎

> **Lemma (one cell).** Let A := D^{r+1} ∨ P₁, glued at the first vertex of P₁, and B := P₂ ⊗ … ⊗ P_k. In 𝔉 of A ⊗ B, g ⊗ v₀ is the only positive (r+1)-chain c with ∂c = b ⊗ v₀ − a ⊗ v₀.

*Proof.* The complexes are those of 𝔉. They are strongly loop-free in Steiner's sense, and tensor products of such complexes are again (R. Steiner, *Omega-categories and chain complexes*, 2004). So a positive cycle of dimension ≥ 1 is 0. In dimension 1 no positive chain f ≠ 0 has ∂f = v₀ − v, since no edge ends at v₀, the first vertex.
1. Project B to a point. The image of c is a positive chain of A with boundary b − a, and b is in the boundary of g only. So g has the coefficient 1 in it, the rest is a positive cycle, and that is 0. The image is g. So c = g ⊗ v + w for a vertex v, with w ≥ 0, and all terms of w have a factor of positive dimension in B.
2. ∂w = (b − a) ⊗ (v₀ − v). Let f_a, f_b ≥ 0 be the 1-chains of B that stand beside a and b in w. A term a ⊗ vertex of ∂w can come only from a ⊗ edge, since every term of w has a factor of positive dimension in B, and the same for b. So the parts of ∂w at a and b give (−1)^r ∂f_a = v − v₀ and (−1)^r ∂f_b = v₀ − v.
3. For either sign, one of f_a, f_b has boundary v₀ − v. So v = v₀.
4. Then ∂w = 0 and w ≥ 0, so w = 0. ∎

An (r+1)-cell of 𝔉 between given ends is given by such a chain, and the summands of x and y cancel in ∂c, as they have the same value. At the next depth P₁ is replaced by (D^{r+1} ∨ D^{r+1}) ∨ P₁, glued along D^r and at the first vertex, and the Lemma is the same.

**A second proof of Theorem E, and what it needs in K₀ (C-1).** *2026-12-29. The audit is mine; read, with D-1 to D-3 of the review (Update 17) written in.* The researchers' notes `…-suspensions.md` and `…-coherence.md` prove all of question 1 from (thin), with families natural in their data (review, Update 16: checked, except three parts that were read as a plan). They avoid (H), (DESC-maps) and Yoneda. They use the axioms 6, 7, 9 and 10. In the kernel, with (P) and (no-lift-data):

| Axiom | Kernel form | Equations of (coh) used |
|---|---|---|
| 6, families over A ⊗ I | (lift) into ⋆, its uniqueness (`structures-over-a-base.md` §7a), base change, composites and comparison of lifts (`fibrations-by-lifts.md`, `fibrations-from-cells.md`) | associativity and interchange inside a hom, and (P⁺) for composites in a comma |
| 9, detection on cubes | (cubes), from the rule (fill) | none in the step, which is that gap(g) is invertible if g is. The type of (fill) needs ℕ to be a groupoid, and that comes from (effective) at ≡ |
| 10, full images | the rule (img), and (core-grpd) for its derived form | (core-grpd) from right to left is `groupoid-on-the-left.md`: the groupoid datum, and (con) at (≡). From left to right it uses (effective) at →, and that a lift over an identity is invertible. The second needs associativity only, by Question A |
| 7, descent | (effective), from (lift) into ⋆ and (universal) | associativity and (P⁺), by the table in §4b. (P) gives both |

So this route needs, of all the texts in the audit of §4b, only those on (effective) and (universal) (`universality-from-last-structures.md`, `descent-is-effectivity.md` §§1, 2, `structures-over-a-base.md` §7a, `groupoids-without-directed-descent.md` §3, `fibrations-by-lifts.md` and `fibrations-from-cells.md`). The condition on `descent-comparison-form.md`, `full-by-image.md` and `descent-and-what-it-gives.md` falls away for it. The condition "up to deeper citations" stays for the others.

## 4h. (thin) is proved, given naturality of families

*Added 2026-12-29. Read twice, holds (review, Update 22).* `conjectures/outbox/associativity-from-units-resolution.md` proves (thin) from the axioms of the prompt and the naturality of families in their data. The steps are in `reviews/associativity-from-units-answer-check-2026-12-29.md`, *The resolution*. So with that naturality (P), associativity and every equation of (coh) follow from the operation case, identities and units.

**What it means in the kernel.** On the sheet as it is written, naturality is there, by (nat) and the clause that lifts get no component. So the equation half of (coh) and (no-lift-data) give each other, over K₀ (§4f here and `which-rule-carries-associativity.md` §3 for the other direction). This needs the transfer of the researchers' proof to K₀, which is audited only in part (C-1).

**The question that is left, and it is one about the kernel.** Is naturality of families in their data available in K₀ *without* (no-lift-data), that is, if a morphism over ⋆ has to carry lifts to lifts by a component? There is a reason to expect it for A = ⊤. The signature of the data is (Z₀, Z₁ : ⋆; h : Z₀ → Z₁), and it has no entry El, so the clause does not speak about it. (nat) for it gives the induced map between the families, from the identity at 1_σ, and a cell ≡ that says that it preserves the chosen lifts. What has to be checked is the uniqueness of the family with given data (`structures-over-a-base.md` §7a), which compares structures over ⋆ and so does use entries El. If this works, the equation half of (coh) follows from the other rules, with nothing traded.

### Associativity without (no-lift-data)

*2026-12-29, read, holds; V-1 of the review (Update 22) written in.* Let K₀′ be K₀ with the clause replaced by the plain reading: El with its lifts is one entry, so a morphism, and a cell ≡ over ⋆, preserves the lifts too, by a component. No statement that lifts are a property is made or used. This changes two things. (con) at (≡) and (mor) over ⋆ asks for more in its telescope, so it is weaker. (lift) gives a morphism, so it gives more: the restrictions of the family [σ] to the ends are the given families *with their lifts*.

> **Proposition V.** K₀′ proves associativity of arrows.

*Proof.* Take E → I from (lift) into ⋆ with the ends ⊤ and Z and the transport z. Give Z → ⊤ the lifts α(e, 1) := e, with the identity as ℓ. This is a family by units alone (§4f). The cell o at the end 1 is an equivalence i₁^*E ≡ Z that preserves lifts. So ζ(e) = α(i₁e, 1) ≡ i₁e, that is, ζ ≡ 1. Then ξ ≡ 1, and *The map E → Z, written out* in §4 gives associativity. That argument uses (nat) for the object carrier Z with its point z. The family Z → ⊤ with identity lifts is formed from Z by units, so it is the same construction at Z and at ⊤, and no further data has to be compared. ∎

*Is this (lift) an assumption of the property?* Not as a rule: nothing says that two choices of lifts are ≡. Its soundness in the model does use that lifts there are unique up to a contractible choice, as the soundness of the clause does.

So associativity does not rest on the clause. In §4 ζ ≡ 1 looked like an extra assumption because the lifts of Z → ⊤ that E restricts to were left unspecified.

### (thin) and the clause on lifts, from K₀′

*2026-12-29, read, holds; W-1 and W-2 of the review (Update 23) written in.* The review (Update 22, V-2) found that the proof that Fib(X) is a property needs, besides associativity, an equation of pentagon shape between cells ≡. It can be had in this order.

> **Lemma N.** In K₀′, let E → I be the family with ends Z₀, Z₁ and transport h, let e be a point of Z₀, and let D be a multimap (S ▸ Z₁) that is made from E, its lifts, e, and arrows of I with parameter S, uniformly in (Z₀, Z₁, h, e). Then D is ≡ to the constant at h e.

*Proof.* (e, h e) is a morphism from (⊤, ⊤, 1) with its point to (Z₀, Z₁, h, e). Z₀ and Z₁ are plain object carriers, not declared over ⋆, and all families over ⊤ are given identity lifts. The type D ≡ const has sources over Γ, and its target is the carrier Z₁, so (nat) applies. At (⊤, ⊤, 1) both sides are maps into ⊤. ∎

*Which family (W-1).* The Lemma is about the family [σ] that (lift) into ⋆ makes, since only that one is uniform in its data. Another family over I with the same ends and transport, *and the same lifts at the ends*, is ≡ to [σ] with its lifts, by the uniqueness in `structures-over-a-base.md` §7a. In K₀′ the condition on the lifts at the ends has to be checked each time.

This replaces naturality with A = ⊤ wherever the researchers use it for a map from the identity family.

> **Proposition W.** K₀′ proves (thin), that any two cells ≡ between composites of a string of arrows are ≡ (in every dimension, so the pentagon), and that Fib(X) is a property.

*Proof.*
1. *Associativity* is Proposition V, and Question A follows with (eqv).
2. *D₀ is invertible* (resolution §3): it is a multimap into the end fibre [I, I] made from E, its lift at the point and P. Here E is the residual family of the resolution, §2, and it is [σ] by W-1: its lifts over 1 come from the identity lifts of G at the collapsed vertex, through the adjunction. Use Lemma N. The lift retraction §§1 to 3 uses besides this the axioms 4, 6, 7 and Hom_I(0, 0) ≡ ⊤, and gives the two interval equations.
3. *(thin).* By the interval test §1, 0↓I → I is a family with the lifts L(r, y) from r to r ; y. Let t : 0 → 1 have a parameter. The transport of 1₀ along t is 1₀ ; t ≡ t by L, and it is 1₀ ; i ≡ i by Lemma N. The family 0↓I is [σ] by W-1, since L(r, 1) is an identity by units. So t ≡ i.
4. *Strings.* For W = I ∨ Z the chain comparison §1 gives Hom_W(o, x) ≡ Hom_I(0, 1) × Hom_Z(z, x). It needs R with R ∘ j ≡ 1, which is ζ ≡ 1, and that R sends the lift of t at the first point to an identity, which is Lemma N. (The same map gives Hom_I(0, 0) ≡ ⊤ for step 2.) With (thin) and induction, Hom(0, n) ≡ ⊤ in the string of n arrows. So its cells ≡, and those between them, are all ≡ when parallel. Any string in X is a map out of this object.
5. *Fib(X) is a property.* In step 1 of `fibrations-by-lifts.md` §2 contract o and c by (con) at (≡). What is left to compare are cells ≡ between composites of the string ℓ, v, w and its image under p. The morphism (E, 1_E) → (X, p) contracts p: the target of the cells compared is over X, so the type is covariant and (nat) applies. Then the image is taken in the string itself, and step 4 applies. *(W-2)* Step 1 there is needed only at W := T E and t := 1, where step 2 uses it. At a general t it would also need coherences that move t past ℓ and p, and those are not over a string. At t := 1 they are units. The other steps are as they are there. ∎

**What it gives.** With 5 the clause (no-lift-data) is a theorem of K₀′ (`which-rule-carries-associativity.md` §3, which used nothing else of (coh)). So K₀′ has naturality of families over every A, as the sheet has it, and the resolution applies in full. **Then the equation half of (coh) follows from the other rules, and nothing is traded for it.** The transfer (C-1) is in *The order of the steps* below. All of it is read.

*Two checks for the transfer.* (a) The residual with Map(T, [A, X]) = Map(A ⊗ T, X) is A\X = ∀(X′; (A, X′ ▸ X)) on the sheet. Its arrows with parameter T are the cells (A, T, I ▸ X), so the parameter stands on the left and time last, as families at ◁ ask. (b) The Gray boundaries of the generators of Dᵐ ⊗ Dⁿ in the coherence note §4 (V-3): induct on n. A ⊗ Dⁿ is a quotient of (A ⊗ I) ⊗ Dⁿ⁻¹, since ⊗ preserves colimits. The generators of A ⊗ I have the right boundaries by (arrow), so those of (A ⊗ I) ⊗ Dⁿ⁻¹ do by induction, and the quotient map preserves the strict structure and sends x ⊗ i ⊗ y to x ⊗ Σy.

### The order of the steps: no circle, and what C-1 comes to

*2026-12-29. Read (review, Update 24): no circle through (P⁺), but the proof of (universal) at ≡ first cited here has a gap in K₀′ (X-1). The repair is below, read, holds (Update 25): another proof of (universal) at ≡, and no descent at → before (P).* The table in §4g says that the kernel's proof of descent uses (P⁺). Proposition W uses axioms 6 and 7 and comes before (P). So it has to be checked that (P⁺) is not used too early. "Before (thin)" means steps 1 to 3 of Proposition W.

**1. What is used before (thin).**

| Used | Kernel proof | Why (P⁺) does not enter |
|---|---|---|
| families over I and over the quotients W, V of the square | (lift) into ⋆, once for each: V has two points and one arrow with the parameter I between the constant maps, so its family is given by ⊤, I and the diagonal | no gluing and no comma |
| a family with given data is unique | `structures-over-a-base.md` §7a | base change of transport, and (unit). The components are cells ≡ |
| pullback of families, and [A, –] of families | `fibrations-from-cells.md` Proposition 2; resolution §1 | in a pullback the third component of an arrow is a cell ≡, and (con) at (≡) contracts it. The 2-cells of (P⁺) are directed, and only a comma has those |
| pulling back along a family preserves pushouts | (universal) at ≡, by the proof with sources N ↓ X, `universality-from-last-structures.md` §5 | see *Repair of X-1* below |
| u↓X, for X = I | interval test §§1 to 3 | its arrows are squares, composed by subdivision. Fillers are never pasted |
| Hom_I(1, 1) ≡ ⊤ and Hom_I(0, 0) ≡ ⊤ | the families {1} → I at ⋆⁺ and {0} → I at ⋆⁻, both from (lift) into ⋆^v, as in §1 of the first answer | the sheet has (lift) for both variances (§7), so `descent-is-effectivity.md` §5, which does use (DESC-maps), is not needed |

(effective) and (universal) at → are not used here, and neither is the rule (img). So there is no circle.

**Repair of X-1.** The proof in §1 of `universality-from-last-structures.md` has an entry with source E ×_S X. That source is derived in `extension-by-comma.md` §2, from the claim that u ▹ t is invertible, and the proof of this claim needs an equation between cells ≡ in a hom of the base, which K₀′ does not have before step 4. The proof in §5 of the same note has only sources E ↓ X, which are primitive. Besides last structures it uses one fact, η ; t ≡ 1, that is, α(e, 1) ≡ e, natural in e.
- *This fact holds in K₀′.* ℓ : e → α(e, 1) is cocartesian over an identity. So k can be contracted against r in the target of P, and what is left of P is composition with ℓ, from the arrows out of α(e, 1) to all arrows out of e. This is an equivalence. Take s with ℓ ; s ≡ 1. Then ℓ ; (s ; ℓ) ≡ ℓ by Proposition V, so s ; ℓ ≡ 1, and ℓ is invertible by (eqv). No r component is left to compare.
- *Steps 1 to 3 there* use the universal property of S for maps into Π_Z := ∀(x : X → S; E ↓ x → Z), and the definition of t.
- *Steps 4 and 5 there, over A.* On E_B and E_C the comparisons are the cell κ : η ; t ≡ 1, pulled back and followed by a leg g_B or g_C. Over A one has to see that the two agree along the gluing cell. State this for two maps x, y : A → S, any c : x ≡ y, maps g_x, g_y out of E_x and E_y, and any cell ≡ between g_x and the transport along c followed by g_y. Here transport along c is that of the pullback, not α. Contract c and then this cell. Both sides become the same term. Step 5 is the same, with t in place of η ; t. ∎

So (universal) at ≡ is available before (thin), over every base. (effective) at ≡ follows from it and (lift) into ⋆ (`structures-over-a-base.md` §7). The short proof of step 4 there, by (effective), is not used.

**2. Nothing at → is needed before (P).** Points 3 and 4 use (lift) into ⋆ over J ⊗ I, but not what the total object of such a family is. (img) is used only for a set of vertices V. V is a groupoid by (effective) at ≡ (`groupoids-without-directed-descent.md` §2), and ι : Core(V) → V is invertible by (core-grpd) from right to left, which uses no descent. The criterion of `smallest-type-theory-comparison.md` §3.1 uses descent at ≡ over groupoids only, and that ℕ is a groupoid, which is §3 of the note on groupoids. So (universal) and (effective) at →, and the source N ×_P X, come after (P). Then (P⁺) and step 4 are there. The equation of X-1 is one between coherences over a string in the base, so step 4 gives it. This use is a further row for the table of §4b.

**3. From (thin) to (P): the rectangle note.** By Proposition W the clause (no-lift-data) is available here, so families over every A are natural in their data. The researchers use the copower of ⊤ by a space, which the kernel does not have. Two facts replace §1 of their note.
- *Points of a string J.* The full image of its vertices maps to J, fully faithfully. It is monic, since x ≡ y is the object of invertible arrows x → y, by (eqv). The edges of J lie in it, so it has a section, and it is J. So Core(J) is the set of vertices.
- *Maps into J are determined by points.* Let f, g : S → J agree on the points of S. The object of s with f(s) ≡ g(s) maps to S. On points this is an equivalence, as Core(J) is a set. On homs it is one, as the homs of J are ⊤ or ∅. So it is an equivalence (`smallest-type-theory-comparison.md` §3.1). ∎

§2 of that note needs a map J ⊗ I → J that is constant at the first vertex at 0 and the identity at 1. (arrow) gives it: the sides are edges and composites of J, and the filler exists since the homs are ⊤. The rest of §§2 and 3 is grids, families over J ⊗ I from (lift) into ⋆, naturality, and coherences between words in ⊤, I and J, which agree by step 4. So (P) follows in every object, with a parameter on the left.

**4. From (P) to all equations.** Theorem F gives (P⁺), and Theorem E gives the equation half of (coh). Both are read. So **the suspension and coherence notes are not needed**, and C-1 comes down to 1 to 3 above, with the repair of X-1. The condition of Theorem E stays: the audit in §4b holds up to deeper citations. The second proof in §4g does without most of those texts.

**Outcome.** K₀′ proves the equation half of (coh), and K₀ does too. (For K₀ alone use §4f in place of Proposition V.)

### The last step without the audit of (H)

*2026-12-29. Read, holds; Y-1 and Y-2 of the review (Update 26) written in.* Theorem E uses the homs of pasting diagrams (H), (DESC-maps) and Yoneda, and the audit of their proofs goes one level down. The researchers' suspension and coherence notes prove the same from (thin), and both are read (review, Updates 16 and 22). What they use of the kernel is in *The order of the steps* already:
- families over a quotient of A ⊗ I, from (lift) into ⋆, their uniqueness and naturality, and pullback of families;
- (universal) at ≡, for the subdivided cylinders and for wedges;
- the two grids and the retract argument, with associativity;
- full images, at a finite set of vertices only. The copower of ⊤ by a component of the points is replaced as in point 3 there: a cube is generated by its vertices and cells of positive dimension, so it is the full image of its vertices, and these have no endomorphisms but 1;
- transport along a composite is the composite of transports. The r component is over a mixed string: ℓ₁ ▹ p, ℓ₂ ▹ p, and then the continuation b in X. *(Y-1)* It becomes a plain string: glue a free arrow to E at the end e₂ of ℓ₂, let p′ be p on E and b on the new arrow, and contract p′ as in W-2. `fibrations-from-cells.md` Lemma 2 needs the same step;
- min and max on I ⊗ I, in the retractions of §3 of the suspension note, from (arrow) *(Y-2)*.

The strict structure on cells is made outside the kernel, by induction on the dimension, as in Theorem E. So by this route **the condition on the audit of §4b falls away**.

## 5. What this says about the sheet

No rule changes. The equations of (coh) are no extra strength over its other instances, except possibly those over trees without cells (§7). The text of (coh) should stay for its uniformity, and the sentence on lifts in §6 of the sheet is an abbreviation justified by a theorem (`which-rule-carries-associativity.md`).

## 6. Items

| Item | Owner |
|---|---|
| (P) of §4a in K₀, or a separating model | done: (P) is proved, §4h |
| Whether the free object of (P) is `trunc n` for some n in K₀ (§4e) | no longer needed, since (P) is proved |
| (thin) of §4g | proved given naturality (§4h), read twice |
| The transfer to K₀ (C-1) | written, §4h *The order of the steps*. The suspension and coherence notes are not needed. read; its one gap (X-1) is repaired, and the repair is read, holds (review, Update 25) |
| *The last step without the audit of (H)*, §4h | read, holds; Y-1 and Y-2 applied |
| A machine check in the native checker, beginning with Proposition V | "Derive the coherence rule's equations" (S162). Done: step 6 of §4, the algebra from the values of φ₁ and φ_q to associativity (`checker/vignettes/85-associativity-last-step.ktt`, which uses no equation of (coh) but units). Done too: Proposition V's ζ ≡ 1, the constant family and the factorisation through a lift (vignettes 92 and 93, and 94 and 95 at the other side), and the arrow to the end of the free arrow (96). Done too: the map E → Z with q on the lift and 1 on the end Z (104 to 106), and from it **associativity of arrows with no hypotheses** (107 to 109). Done too: steps 1 to 4 of Proposition W for arrows, that is, (thin) and strings, with uniqueness of the cells ≡ between those arrows (166 to 177), and the triangle and the pentagon in every object (178, 179). Not done in the checker: step 5, that Fib(X) is a property, and the transfer to K₀; both are read by hand |
| Proposition V | read, V-1 applied |
| A reading of Lemma N and Proposition W (§4h) | done, holds; W-1 and W-2 applied |
| Whether (coh) or (no-lift-data) should carry associativity | done: (coh), `which-rule-carries-associativity.md` (§3 read) |
| A reading of §4g, of the researchers' three further notes, and of `which-rule-carries-associativity.md` | done, holds; W-1, Q-1 and Q-2 applied |
| A reading of the cone test, §§3 to 5, and of the researchers' seven notes after it | done, nothing wrong found; some parts read as a plan only (review, Update 16) |
| Proposition U and C-1 in §4g | done, D-1 to D-3 applied |
| Proposition U⁺ and its Lemma in §4g | done, U-1 to U-3 applied |
| A reading of §4f and of the researchers' second answer | done, Z-1, Z-3 and P-1 applied |
| A reading of §4d, and of the texts in the audit of §4b with one level of what they cite | done, holds |
| A reading of §4c | done, holds; the citation in step 2 is confirmed in the paper |
| A reading of §4b | done: Theorem D, the first part of the audit and the facts on ω hold. (H) in K₀ with (P⁺) is conditional on the texts read there: a second reader checked only one of the last four, and what they cite was not read |
| A last look at the prompt | done, G-1 to G-6 applied; ready to send |

**The machine check of steps 1 to 5: what is done, and the route for the rest.** *2026-12-29, after S156. Unread, except by the checker.* The checker has carriers over ⋆ now, and (nat) at a type that mentions a family.

*Checked* (`checker/vignettes/92-constant-family.ktt`, `93-lifts-factor.ktt`):
- The family Z → ⊤ with identity lifts, with all its data. Any two maps, arrows and cells ≡ into ⊤ agree, and χ is invertible.
- ζ ≡ 1 at an end that is this family. It is one use of (nat): "transport along an identity is 1" is a type over (X, El), and the cell o of the end is a morphism from (⊤, Z) to (I, E). So Proposition V is checked up to the argument of §4 that it feeds.
- (lift) into ⋆ over a string 0 → 1 → 2, with ends ⊤, ⊤, Z and transports 1 and z.
- In every family, an arrow over a composite f ; k is the chosen lift of f followed by an arrow over k. This is the step λ ; v ≡ (λ ; m) ; n.

*What these files use of (coh).* Operations, identities and unit laws. Also equations with at most two arrows between maps, all in one factor, with whiskers by maps. These follow from the unit laws by `cayley-and-contraction.md` §2. No equation has three arrows in a string. One of them, that whiskering by p preserves a composite, stands in the checker's type of χ.

*The route for the rest, without base change.* *2026-12-29, unread. It replaces an earlier text here, which took entries r : a ; El → Z over ⋆ and so needed the pullback of E as a family with all its data.* Let X be the base from (lift) into ⋆ with p : E → X, let J be the free arrow 0 → 1, and u : J → X its map to the arrow of X. The structure Π of §4, with source a comma, does not mention a family over Π. So only the following is needed of E over J:
- the object E_J := J ×_X E with π : E_J → J, and the transport E_J ↓ J → E_J, (e, f) ↦ α(e, u(f)). No comparison and no inverse data for E_J.
- c := c₁ ; c₂ is an arrow of Π over 0 → 1, so it is a map J → Π, by (lift) for J at an object. No map out of X is used.

*What is left, in this order.*
1. *max:* **done** (`checker/vignettes/96-end-of-the-free-arrow.ktt`). There is an arrow 1_J → const 1, and at the end 1 it is |c| for a cell c of type ≡. It is made from (arrow) at j = 0 and 1, as an arrow over (I, ⊤) from the generic arrow to the constant one, read as a map into the object of arrows of J, and then (lift) for J. The checker's `LamC` gives such an arrow too, but its construction uses an interchange, so it may not be used here. (arrow) at j = 1 gives a cell before I, so the arrow stands in the first gap, and the rest is done with families at ▷. Vignettes 94 and 95 are vignettes 92 and 93 at that side, with the same text. Two small changes in the checker were needed: it refused to whisker a cell in the first gap with a list as source, and to pass a multimap where a map V → Z is asked. Neither is a rule: the first builds a term that is checked as before, the second is in the elaborator.
2. *The map φ_q : E_J → Z* and its values: **done**, with no hypotheses (`checker/vignettes/104-map-from-a-comma.ktt`, `105-family-over-an-arrow.ktt`, `106-identity-on-the-end.ktt`).
   - *The lift* (105). For every arrow q : s → z of points of Z, the section of E_J → J that the lift λ gives, followed by φ_q, is the map J → Z that classifies q.
   - *The end* (106). With i : Z → E_J the end 1, i ; φ_q ≡ 1_Z for every q. The cell depends on q. So in item 4 the value on the lift is q up to a loop ω_q : z ≡ z. The loop is removed there.
   - *What differs from §4.* κ₁ and κ₂ do not occur. φ_q is made from a map J → Π(p, Z), the composite of an arrow made from q and an arrow g₂ made from the transports. Along λ the arrow g₂ is constant at z. This is a cell ≡ between terms in (Z, z) with a fixed source, so by (nat) it is enough to have it for Z = ⊤, z = 1. The cell at the start of g₂ is compared in the same way, one dimension higher. For Z = ⊤ a point of Π(1_J, Z) is determined by its point of J, so only cells of J are compared.
   - *Proposition V over the base.* For maps into the pullback E_J, ζ ≡ 1 alone is not enough: the cell has to lie over the unit cell of the base. This follows by the same use of (nat), one dimension higher (`znT` in 106), since in ⊤ all parallel cells ≡ agree.
3. *The value of φ_q along a section:* **done** (`checker/vignettes/107-value-along-a-section.ktt`). This replaces the factorisation in E_J, which is not needed. For every section L of E_J → J and every q, the value of φ_q along L is q ; ψ_L, up to a loop of z, where ψ_L does not depend on q.
   - *Why.* φ_q evaluates the map J → Π(p, Z), the composite of an arrow made from q and the arrow g₂. Restrict to L. Then the source is Π(1_J, Z), and a point of it over x, a map out of 1_J ↓ x, can be evaluated at x itself. So evaluation is a map Π(1_J, Z) → Z, and a map preserves composites. The first factor gives q and the second gives ψ_L.
   - The cells of Π over J are not compared: the base of the evaluated point is a variable that a cell ≡ contracts.
4. *Joining:* **done**, with no hypotheses (`checker/vignettes/109-associativity-of-arrows.ktt`). Let L classify (λ ; m) ; n. This is a section of E_J → J by units, since m and n lie over the end 1. The end of λ is i ; z, by Lemma N. By 2 the value of φ_q along L is (q ; m) ; n, and by 3 it is q ; ψ_L. For q = 1 this gives ψ_L ≡ m ; n, and so (q ; m) ; n ≡ q ; (m ; n). The algebra of vignette 85 is not needed in this form.
   - *Loops.* Each of these equations holds up to loops ω : x ≡ x of the points s, z and z₂, and the loops depend on q. By (nat) it is enough to have the equation in the free string S = (0 → 1 → 2 → 3). There is an arrow from 1_S to the constant map 3, with values c₁ ; (c₂ ; c₃), c₂ ; c₃, c₃ and 1 at the points. Moving a loop of a point along it gives |ω| ; t ≡ t for its value t at that point (`checker/vignettes/108-loops-in-a-string.ktt`). At 3 this says |ω| ≡ 1. This is enough, since every loop stands before one of these values.
5. *Left:* Proposition W, that is, (thin) for the free arrow, and then for strings.
   - *Two short ways that do not work* (by hand, not read, not in the checker). Let a : 0 → 1 be any arrow of J.
     - The arrow 1_J → const 1 of vignette 96 gives, by naturality along a, a 2-cell between a and the generic arrow i. It is directed, and not of type ≡. So vignette 108 has no analogue here: a loop is a cell ≡ and can be contracted, a is not. This is the pattern of §4a and §4e again.
     - Let Z := J, z := 1, and let λ_a : ∗ → i(z) be the lift over a in E_J. Then φ_i(λ_a) ≡ a and φ_1(λ_a) ≡ 1, up to loops. So a ≡ i would follow from φ_q(ℓ) ≡ q ; φ_1(ℓ) at ℓ := λ_a. Vignette 107 has this along sections of E_J → J only, that is, over 1_J. φ_q comes from the map J → Π that names c₁ ; c₂, and its value at a is not c₁ followed by the value of c₂ at a. In the string 0 → 1 → 2 these are the arrows (a, a) and (i, a), so the step that is missing is (thin) again.
   - *What it needs.* Step 2 of Proposition W, for the two interval equations. Step 3 can be done without the family 0 ↓ J → J, by the Lemma below. The first thing for step 2 is there: the family over the collapsed square, with fibres ⊤ and J and an arrow with the parameter J, by (lift) into ⋆ (`checker/vignettes/111-family-over-a-suspension.ktt`).

> **Lemma Z ((thin) from the two interval equations, by one grid).** *2026-12-29, unread.* In K₀ with associativity, let M : const 0 → 1_J and N : 1_J → const 1 be arrows between maps J → J, with M(0) ≡ 1₀, M(1) ≡ i, N(0) ≡ i, N(1) ≡ 1₁, and with M / N ≡ const i and M | N ≡ 1 (the equations (Z), up to loops ≡ at the edges). Then every arrow t : 0 → 1 of J is ≡ i, with any parameter.

*Proof.* A square has its parameter to the right and its arrow downwards, "|" composes in the parameter and "/" in the arrow. Let κ : J → J classify t. Write κM for M at the parameter κ, and Mκ for M followed by κ, and the same for N. The edges are:

| Square | top | bottom | left | right |
|---|---|---|---|---|
| κM | const 0 | t | 1₀ | i |
| κN | t | const 1 | i | 1₁ |
| Mκ | const 0 | t | 1₀ | t |
| Nκ | t | const 1 | t | 1₁ |

1. U := κM / Nκ has the sides t and i, and V := Mκ / κN has the sides i and t. Both have constant top and bottom, so they are arrows U : t → i and V : i → t of the object Hom_J(0, 1).
2. *U | V ≡ 1.* By units write U as const 1₀ / κM / Nκ and V as Mκ / κN / const 1₁, in three rows:
```
        const 1₀  |  Mκ                 row 1  ≡  Mκ           (unit)
        κM        |  κN                 row 2  ≡  κ(M | N)  ≡  1_κ
        Nκ        |  const 1₁           row 3  ≡  Nκ           (unit)
```
   The middle edges agree in each row: 1₀, i, 1₁. The rows compose to Mκ / Nκ = (M / N)κ ≡ const t.
3. *V | U ≡ 1.* In the same way, with the middle edges 1₀, t, 1₁:
```
        const 1₀  |  κM                 row 1  ≡  κM
        Mκ        |  Nκ                 row 2  ≡  (M | N)κ  ≡  1_κ
        κN        |  const 1₁           row 3  ≡  κN
```
   The rows compose to κM / κN = κ(M / N) ≡ const i.
4. So U is invertible, and t ≡ i by (eqv). ∎

*What the grid uses.* A square on two parameter intervals is a map out of the string 0 → 1 → 2, and restriction along the composite J → (0 → 1 → 2) preserves composites of arrows between maps. No filler is pasted, no family over J is used, and no statement about Hom_J(1, 1).
- *One place needs more.* In row 2 of step 2, κM | κN is the arrow M at t followed by the arrow N at t, in the object of arrows of J, and κ(M | N) is (M ; N) at t. Write pᵗ for κ followed by the map that names p. So the row needs (p ; q)ᵗ ≡ pᵗ ; qᵗ, which is in Lemma K2. The rows with κ on the other side need only that maps preserve composites.
- *A proof of it that fits the vignettes.* Let E be the family with ends ⊤ and Z and transport z, and λ its lift at ∗, for q : s → z and m : z → z₁ in Z. The arrows λᵗ and (λ ; m)ᵗ lie over t. Let α : ∗ → z′ be the chosen lift of t at ∗, with z′ : ⊤ → Z.
    1. The factorisation of vignette 95 gives λᵗ ≡ α ; v₂ and (λ ; m)ᵗ ≡ α ; v₁, with v₂ : z′ → z and v₁ : z′ → z₁ in Z.
    2. *v₂ is invertible.* It is not assumed that λᵗ is a lift. z′ and v₂ are made from (Z, z) and the fixed arrow t alone, uniformly, with neither q nor m. So Lemma N applies twice. The type z′ ≡ z has a source over Γ and the target Z, and for Z = ⊤ it holds, so there is a cell c : z′ ≡ z for every (Z, z). The type v₂ ≡ |c| is of the same kind, one dimension higher, and for Z = ⊤ it holds, since any two parallel arrows into ⊤ agree.
    3. So (λ ; m)ᵗ ≡ λᵗ ; v with v := |c⁻¹| ; v₁. The map φ for q := 1 gives v ≡ mᵗ, and then φ_q gives (q ; m)ᵗ ≡ qᵗ ; mᵗ, since v does not depend on q.
    4. *Loops.* 3 holds up to loops ω ≡ of the points s, z and z₁, since φ_q is 1 on the end only up to ω_q : z ≡ z. Here they have to be identities themselves, since vignette 108 removes a loop only in front of some arrows, and qᵗ and mᵗ are not among them. By (nat) take the free case. A loop at z that is made from q alone is a loop at the end 1 of J, and |ω| ≡ 1 there (`loopD` in 108). A loop at z₁ is one at the end of the free string of two arrows, and the same argument applies. A loop at s is one at the first point. There use an arrow from the constant map 0 to the identity that is |c| at 0, the dual of vignette 96 (vignette 116). ∎

  This is no proof of t ≡ i: it says that families do not see t (Lemma K1), and λᵗ and λ lie over different arrows.

The interval test uses the same kind of grid to show that 0 ↓ J is a family. Here it is used on t directly.

*What comes next in the checker.* 2026-12-29.
- *Pullback of a family, the lifts:* **done** (`checker/vignettes/113-lifts-in-a-pullback.ktt`). Let u\*F be the pullback of a family F over X along u : A → X (`fibrations-from-cells.md` Proposition 2). An arrow into a pullback is given by its two parts and a cell ≡ between their images in X, and it has these parts. So u\*F has its transport and its lifts, with any source, and a lift lies over the given arrow.
- *Pullback of a family, the factorisation:* its main step is **done** (`checker/vignettes/115-factorisation-over-the-base.ktt`). The maps φ_q start from the pullback of E to the free arrow, not from E itself, since a map out of the base X would need a family over its target. So the factorisation of vignette 95 is needed in the pullback, for the proof of (q ; m)ᵗ ≡ qᵗ ; mᵗ. Let m be an arrow of E and r : m p ≡ g ; k a cell over the base, with g the arrow that is lifted. Then there is w with ℓ ; w ≡ m and w p ≡ k, *and r is the image of the first cell, up to the second.* The last part compares cells over X, and vignette 95 did not have it. An arrow of a pullback is a pair of arrows with such a cell, so this is the factorisation in the pullback. The inverse of the comparison χ of u\*F, so the parts j and k, is not needed.
  - *Proof.* χ : LS → FR is an equivalence. A structure (t, e, m, k, r) of FR can be moved along a map, by (nat) in FR, and moving along s and then χ is moving along s ; χ. So every such structure is moved from LS, and there the claim holds by definition.
- *Squares, and loops at the start:* **done** (`checker/vignettes/116-squares-and-loops-at-the-start.ktt`). A square of arrows p ; Q → P ; q of X, with its directed cell, gives an arrow between any two maps J → X that name p and q, with the values P at 0 and Q at 1. So the arrow const 0 → 1_J is there, the dual of vignette 96 and the M of Lemma Z at this level. From it, a loop at the first point of a string is an identity. This is the last sentence of step 4 above, *Loops*.
- *Arrows of a pullback are determined by their parts:* **done** (`checker/vignettes/117-arrows-in-a-pullback.ktt`). A cell ≡ between two maps out of the free arrow has three parts, one at each end and one at the arrow. Two such cells with the same parts are equal, and there is a cell with any given parts. From this: let w and w′ be arrows m₀ → m₁ of a pullback whose images in both factors are equal, compatibly over the base. Then w and w′ agree up to a loop at each end. With the factorisation over the base this gives the factorisation in the pullback.
- *Arrows of a pullback from their parts, with the cell that relates them:* **done** (`checker/vignettes/118-parts-of-an-arrow-into-a-pullback.ktt`). Vignette 113 makes an arrow from an arrow a of E, an arrow b of A and a cell S between their images in B, and shows that a and b are its images. Here S is also recovered, as the cell that the pullback gives for the new arrow. This is what the comparison of vignette 117 asks for.
- *The factorisation in the pullback:* **done** (`checker/vignettes/119-factorisation-in-a-pullback.ktt`). Let P be the pullback of a family along u : A → X, ℓ : e → T the lift of an arrow of A at a point e of P, and n : e → e′ an arrow of P over ℓ followed by k. Then n ≡ ℓ ; w for some w over k, up to a loop at each end.
- *(q ; m)ᵗ ≡ qᵗ ; mᵗ and 1ᵗ ≡ 1:* **done**, for any arrow t : 0 → 1 of J, with no hypotheses (`checker/vignettes/120-another-arrow-respects-composites.ktt`). The proof is the one above, with two changes. The arrow α is the lift of t in the pullback, and v₁ comes from the factorisation in the pullback and from the fibre over 1, where the arrows over an identity live. Every loop is removed as soon as it appears: loops at s and at z₁ are loops at the ends of a string (vignettes 108 and 116), and no loop at z is left, since v₂ is the cell c exactly.
- **The two interval equations: what is left for them, piece by piece.** *2026-12-29, by hand, unread, nothing of it in the checker. It is more than the bullets above suggest: a map out of a second family, not one more use of the factorisation.* Let V be the free arrow b : 0 → 1 with the parameter J, and for k : J → Z let G be the family over V with fibres ⊤ and Z and transport k. Its lift at ∗ is an arrow λ : const ∗ → k with the parameter J. For q : const s → k write bg(q) : const s → const k(1) for the same 2-cell, read as a square with constant bottom. The statement that gives both equations is
```
(★)    bg(q) ≡ q ; kN        for every q : const s → k
```
  - *Both equations from (★).* N is defined by it for q := λ: factor bg(λ) through λ. For q := M the left side is const i, and this is M / N ≡ const i. For M \| N ≡ 1 put D := M \| N. The grid with rows (M \| N) and (N \| const 1₁) gives D ; N ≡ N, from the first equation and units. So (★) in G for q := λ ; D gives bg(λ ; D) ≡ λ ; D ; N ≡ λ ; N ≡ bg(λ), so λ ; D ≡ λ since bg is an equivalence, and D ≡ 1 by cancelling the lift.
  - *(★) from a map.* It holds for q := λ by definition. For any other q it needs a map φ : G → Z that is 1 on the end Z and sends λ to q.
  - *Pieces for φ*, made as in vignettes 104 to 106 from an arrow c₁ ; c₂ of Π(p, Z), now with the parameter J:
    1. V with its maps out and their uniqueness, and the pullback of a family to V. As for the free arrow.
    2. *Transport along a composite:* α(e, f ; g) ≡ α(α(e, f), g) in every family. c₂ starts at (e, f) ↦ k(α(e, f ; b_d)), and this has to be the constant k(d). By 2 it is α(α(e, f), b_d), and α(e, f) is in the fibre ⊤. So the comma of p and 0 need not be ⊤, and no family at the cartesian variance is needed, as an earlier text here said.
       - *Uniqueness of factors:* **done** (`checker/vignettes/121-factors-through-a-lift-are-unique.ktt`). If ℓ ; w ≡ ℓ ; w′ and w p ≡ w′ p, compatibly over the base, then w ≡ w′. It is the other half of the comparison χ, and it is also the cancelling of a lift that the second equation uses.
       - *A map preserves the associativity cell:* **done** (`checker/vignettes/122-a-map-preserves-associativity.ktt`), for arrows between maps V → Z. The cell can also be chosen so that at an identity in the last place it is the one given by the unit laws. Both are needed here, since the cells over the base have to be compared.
       - *The two factors are inverse, so the ends of the lifts are equal:* **done** (`checker/vignettes/123-transport-along-a-composite.ktt`), for maps V → E and any three lifts over f, g and f ; g. Let v be the factor of ℓ₁ ; ℓ₂ through ℓ₃, w the factor of ℓ₃ through ℓ₁ and v′ the factor of w through ℓ₂. Then v ; v′ ≡ 1 by uniqueness. For the other side w ; v ≡ ℓ₂, but uniqueness as stated does not say what this cell is over the base. So v′ ; v is only known to be the factor of ℓ₂ through itself for *some* cell over the base. Such a factor is invertible, since the factor for the inverse cell is an inverse. This gives v another left inverse, and (eqv) needs no more.
    3. The arrow c₂, from N on the interval of V with J as parameter.
    4. *The value of φ on λ.* It is q up to the arrow t ↦ α(λ(d, t), b_d(t → 1)) from k to k. By 2 this is the transport of ∗ along b_d taken at the arrow M ; N of J, and it has to be constant. This is step 2 of Proposition W (D₀). Lemma N gives it for the family over J with ends ⊤ and the residual [J, Z]. So that family has to be compared with J ×\_{[J, V]} [J, G], as families. For this the pullback of a residual family needs all the data of a family, also the inverse of χ, which vignette 113 left out.
  - *What one equation alone gives.* Take U : t → i and V : i → t as in Lemma Z. Restrict M / N ≡ const i along t. Then V \| U ≡ 1, with no use of M \| N. For U \| V ≡ 1 the second equation is needed.
  - *A case that needs no φ.* Let B : g → h be an arrow of maps J → Z, and λ′ the lift at the generic point of the family over J with ends J and Z and transport g. Then the 2-cell of λ′ ; B is the pasting of the 2-cells of λ′ and B: factor the pasted square as λ′ ; v, and the map of families to Z × J sends λ′ to 1, so v ≡ B. The same holds for A ; λ′ with A in the first end. This does not give (★), since a map out of this family that sends λ′ to a given arrow is the condition (cone) again, unless the first end is ⊤.
- *Two more short ways that do not work.* 2026-12-29, both tried to avoid the pieces above.
  - *The parameter as the first end.* Let E be the family over one arrow with ends Z₀ and Z₁ and transport h, and λ : i₀ → h i₁ its lift, an arrow of maps Z₀ → E. One would like a map φ : E → Y with λ φ ≡ q for every arrow q : s → h ι of maps Z₀ → Y. This is false. For Z₀ = Z₁ and h = 1 the family is the product Z₀ × D, so the squares of λ are invertible, and those of q need not be. For the arrows q with invertible squares it holds, but the proof of vignette 104 would need q as a map out of a *product* with D, and with the ends J and ⊤ and q := N the statement is (cone). For Z₀ = ⊤ there is no difference. This is why the parameter has to stand in the base V.
  - *The value on λ from uniqueness.* The identity of G and the map φ made from q := λ agree on both ends. If they were equal, then λ ; D₀ ≡ λ, and D₀ ≡ 1 by cancelling the lift, with no use of [J, Z]. But the arrows of Π(p, G) that they come from are compared by the transport, which is natural only up to a directed cell. So one gets a directed cell between them, and no ≡. Piece 4 stands as it is.
- *The size of what is left.* Piece 4 needs J ×\_{[J, V]} [J, G] as a family over the free arrow with *all* its data, so also the inverse of χ. Vignettes 113 and 117 to 119 give lifts and factors in a pullback, and the factors only up to loops at the ends. This is the largest piece.
- *A shorter way that does not work.* Let G be the family over J with fibres J and ⊤. For any t : 0 → 1, let λ₀ and λ₁ be the lifts at the points 0 and 1 of the first fibre, pulled back along t, and i′ the arrow i of that fibre. Then i′ ; λ₁ ≡ λ₀ in G, since both are over t and the last fibre is ⊤. A map φ : G → J that is 1 on the first fibre and sends the lift at x to x → 1 would turn this into i ≡ t, up to loops that do not depend on t, and so t ≡ i at once. Such a φ is the condition (cone) of §4g. The construction of vignette 104 does not give it: the fibre at 0 is not ⊤, so the first arrow c₁ of Π(p, J) needs the arrow 1_J → const 1 as a map out of the *product* J × J, and that is (cone) again.
- **A gap in the second equation, and the repair.** *2026-12-29; found by the reading (`reviews/interval-equations-plan-reading-2026-12-29.md`, I-1), the repair is not in the checker.* From λ ; D ≡ λ one may not cancel λ: uniqueness of factors asks that the cell also lies over the unit cell of the base, and (★) does not say so. What one gets is that D = M \| N is *invertible*. So Lemma Z does not apply as it stands, since its rows need D ≡ 1.
  - *A direct repair* *(2026-12-29, by hand, unread).* D ≡ 1 holds after all, and Lemma Z stands. Here "/" composes arrows, "\|" composes in the parameter, M / N ≡ const i is the first equation, and D = M \| N : 1_J → 1_J.
    1. D / N ≡ N. This is the grid with rows (M \| N) and (N \| const 1₁): its columns are M / N ≡ const i and N / 1₁ ≡ N.
    2. M / D ≡ M. By (★) for q := M / D and 1, bg(M / D) ≡ M / D / N ≡ M / N ≡ bg(M), and bg is an equivalence.
    3. D is invertible. By (★) and 1, bg(λ / D) ≡ λ / D / N ≡ λ / N ≡ bg(λ), so λ / D ≡ λ. So D is a factor of λ through itself over some cell of the base, and such a factor is invertible (vignette 123).
    4. D / D ≡ D. Take the grid with rows (M \| N) and (D \| const 1₁). The second row is D, since D is 1₁ at the point 1. The columns are M / D ≡ M and N / 1₁ ≡ N. So D / D ≡ M \| N = D.
    5. By 3 and 4, D ≡ 1.

    Only the exchange of a grid of four squares is used, as in Lemma Z. So the family 0 ↓ J is not needed.
  - *The sides (J-1).* The reading (Update 1 of the review) found that steps 1 to 4, as written, do not fix the sides. An equation q ≡ q′ between arrows with the parameter J has a cell ≡ at each end of J. If the sides of M / N ≡ const i are not known, then M / D ≡ M holds for every invertible D, with a side at 1 that is not the unit, and the grid of step 4 cannot be glued. So the steps need this form of (★), and with it they hold *(2026-12-29, by hand, unread)*:

    **(★) with sides.** The equation bg(q) ≡ q / kN has the units as its sides, that is q(0) ; k(i) ≡ q(0) ; k(i) at 0, and q(1) ≡ q(1) ; 1 at 1.
    - *For q := λ.* N is the factor of bg(λ) through λ over a cell r of the base, from p(bg λ) to b followed by the constant. Take the coherence of units for r, so its sides are units. At d = 0 the factor is an arrow n₀ with λ(0) ; n₀ ≡ λ(0) ; k(i), over the unit of the base. By uniqueness of factors, which here is exact, n₀ ≡ k(i), and this cell gives the one before. The same at d = 1 gives n₁ ≡ 1. Move the sides of N along these two cells. Then N(0) is i, N(1) is 1₁ and the sides of λ / kN ≡ bg(λ) are units. This is where the cell over the base is controlled: it is chosen, and not found.
    - *For any q.* Let E : φ(λ) ≡ q, with any sides E₀ and E₁, and let c : φ ≡ 1 on the end Z. The equation for q is the image under φ of the one for λ, with E and c on both of its ends. So its side at d is the unit, moved along E_d and c at both ends, and that is the unit.
    - *The steps.* M is defined by bg(M) ≡ const i with units as sides. So M / N ≡ const i has units as sides. Then so have D / N ≡ N, from the grid of 1, and M / D ≡ M, since bg is an equivalence for fixed sides. In 4 the two columns now agree on the shared edge.

    The count of the reading agrees with this. If M has the cell m and N the cell n, both automorphisms of i, then M / N has n m and D has m n. With units as sides M / N ≡ const i says that n m ≡ 1, and so m n ≡ 1. Without the sides it says nothing.
  - *Another repair,* if this one fails: the interval test (its §1) makes 0 ↓ J a family over J from the weaker premise that M \| N is invertible with fixed sides, and M / N ≡ const i. Then step 3 of Proposition W gives (thin). This needs 0 ↓ J with all its data.
  - *I-2.* Let k : J → Z, and λ_k the lift of its family. The factor of bg(λ_k) through λ_k is N followed by k. This is (nat) along the morphism (⊤, J, 1_J, ∗) → (⊤, Z, k, ∗), and (★) in the form above uses it.
  - *I-3.* Piece 4 has two parts. (R): the lifts of [J, G] and its χ⁻¹ are those of G at the parameter J ⊗ W′. (B): base change of [J, G] along b̂ : J → [J, V] with all its data, also χ⁻¹ (`fibrations-from-cells.md` Proposition 2 by hand), to compare it with the family E₁ over J with ends ⊤ and [J, Z].
  - *(B) may not be needed* *(2026-12-29, by hand; read, holds).* What piece 4 asks is that λ, restricted along an arrow r of J with a parameter, is a lift up to an invertible arrow. In E₁ this is Lemma N. (lift) for the signature of E₁, applied to the family [J, G] over [J, V] with the points const 0 and const 1 and the arrow b̂, gives a map E₁ → [J, G] over b̂. Since El with its lifts is an entry of that signature, (lift) also gives a component that says that this map *preserves the chosen lifts*. So the lifts in [J, G] over the arrows b̂(r) are images of those of E₁, and the comparison is not needed in the other direction. What is needed of [J, G] is that it is a family with all its data, which is (R), and that its fibres at const 0 and const 1 are ⊤ and [J, Z]. *(Read, holds: J-2.)* The conditions are these.
    1. (R).
    2. The fibre of [J, G] at const v is [J, G_v], where G_v is the fibre of G at v, since [J, –] preserves the pullback: both classify maps W ⊗ J → G over the constant v. So it is [J, ⊤] at const 0 and [J, Z] at const 1. [J, ⊤] ≡ ⊤, since a map W → [J, ⊤] is a multimap (W, J ▸ ⊤), and any two of these are ≡. The lifts of [J, G] over an identity are α(e, 1) ≡ e, as in every family.
    3. The transport along b̂ from the point of the fibre at const 0 is k̂. The chosen lift there is the one of G at the parameter d, by (R), and it ends at k(d) for each d. As a map J → Z this is k.
  - *(R), first part:* **done** (`checker/vignettes/128-arrows-from-their-values.ktt`). An arrow between maps A → [J, Y] is the same as an arrow between the multimaps (A, J ▸ Y) that they name, and an arrow between maps out of A ⊗ J is the same as one between their values at (A, J). Both are exact, with no loop at an end, and the same holds for cells ≡. This moves an arrow of [J, G] with parameter W′ to an arrow of G with parameter W′ ⊗ J, where vignettes 115 and 121 apply.
  - *(R), the comparison:* **done** (`checker/vignettes/129-a-family-from-its-lifts-and-factors.ktt`), for any p : E → X with lifts α, l. If the arrows out of the start of the generic structure (t, e, m, k, r) factor through the lift, with the cell over the base, and if such a factor of l_t ; w is w, then the last two components j and k of a family follow. On the way: a map into the object of structures (t, e, m, k, r) is determined by its parts, with their cells. The Rocq check accepts all items too.
  - *(R):* **done** (`checker/vignettes/131-the-family-of-maps-from-an-object.ktt`, with `130-cells-from-their-values.ktt`). For every family F over X with total object E and every object J, the maps J → E form a family over the maps J → X, with all its data. The lifts are those of F at the parameter J. The factors are those of F at the parameter V ⊗ J, moved back, with the equation of a structure (gw3 of vignette 115), and they are unique. The Rocq check accepts all exported items (536, one of an earlier vignette without an answer in 60 s). So of *(B) may not be needed*, condition 1 is met, and conditions 2 and 3 are left.
  - *Factors with their cells (K-1):* **done** (`checker/vignettes/132-factors-with-their-cells.ktt`), for every family F. Let (w, h₁, h₂, h₃) and (v, g₁, g₂, g₃) be two factors of the same m through the lift l_t, over the same k, with their cells l_t ; w ≡ m and w p ≡ k and the cell that relates these over the base. Then there is u : w ≡ v with (l_t ◃ u) · g₁ ≡ h₁ and (u p) · g₂ ≡ h₂. Vignette 121 gave only w ≡ v. The cell found there has the right image only up to a loop, and the loop is removed as one corrects an equivalence to have a matching unit and counit. This is the uniqueness that "(★) with sides" uses at d = 0 and d = 1. The Rocq check accepts the items too.
  - *A shorter plan for φ and its value on λ* *(2026-12-29, by hand, unread).* Let A be any object in place of the parameter J, V the free arrow b : const v₀ → const v₁ with parameter A, and G the family over V with fibres ⊤ and Z and transport k : A → Z.
    1. *Two transports in a row, not one.* c₂ is made from the map (e, f, d, t) ↦ α(α(e, f), b_d(t → 1)), as vignette 105 does without the parameter. At t = 0 the inner transport lies in the fibre ⊤, so the value is k(d) at once. Transport along a composite (vignette 123) is then not needed here.
    2. *The value on λ from a string.* Let S be the free string of two arrows 0 → 1 → 2 with parameter A. The section V → Π(p, Z) takes b to c₁ ; c₂. Evaluate c₁ at the constant point ∗ and c₂ at λ: this is one map S → Z. On the first arrow of S it is q, on the second it is D₀ : t ↦ α(λ(d, t), b_d(t → 1)), and on their composite it is φ(λ). Since a map preserves composites, φ(λ) ≡ q ; D₀. No restriction of Π(p, Z) along λ is needed. That step of vignettes 104 and 105 does not carry over: over V the comma of λ also contains the arrows b_d for all d, and there the second map is not constant.
    3. *D₀ ≡ 1.* This is a statement about any family F over X with a point e₀, an arrow x₀ → x₁ of X and the two fibres ⊤ and Z. For the generic such family it is vignette 105. For F := [A, G] over [A, V] it follows by (nat) along the map given by (lift) into ⋆, which needs the two fibres of [A, G] and its transport (J-2). D₀ of [A, G] is D₀ of G with the parameter A.
    4. *Done of this:* the free arrow with parameter A (`checker/vignettes/133-the-free-arrow-with-a-parameter.ktt`), both the one between any two maps out of A, and V itself with its two constant ends. Maps out of V are given and determined by their data. A square of arrows between maps A → X gives an arrow between maps out of the free arrow, as in vignette 116 for A = ⊤. From it come the arrows id → end and start → id over the projection to A, with their values at both ends. The first of them is the b_d(t → 1) that c₂ uses.
    5. *How to split φ(λ) in 2.* Write φ(λ) as the value of one map on an arrow of the pullback of G and Π(p, Z) over V, with the parts λ and c₁ ; c₂. By vignettes 117 and 118 it is the composite of the arrow with parts (1, c₁) and the one with parts (λ, c₂), up to a loop at each end. Loops at the ends do no harm: (★) with sides allows any E₀ and E₁.
    6. *Also done:* an arrow of a pullback whose two parts are composites is the composite of the arrows with the separate parts, up to a loop at each end, and so is its image under any map out of the pullback (`checker/vignettes/134-arrows-of-a-pullback-along-a-composite.ktt`). This is the step that splits φ(λ) into q and D₀.

       *A simplification:* take Π over X instead of over V, that is Π(F.p, Z), and let γ : V → Π(F.p, Z) lie over V → X. Then the pullback E is needed only for the source of φ, and V₂ has points (e in F.E, t in VI(A), an arrow from e to the point of X at t).

       *Two transports in a row (`checker/vignettes/135-two-transports-in-a-row.ktt`):* **checked**, for every family F over X, every w : W → X with an arrow ν : w → const z₁, and Z the fibre at z₁. V₂ is natural. Where ν is a cell ≡, V₂(e, b, f) is the one transport of e along f. Where w is const z₀ and ν is a, and the fibre at z₀ is ⊤, V₂(e, b, f) ≡ k(b), with k : A → Z the transport of the point along a. These are the two ends of c₂.

       *The arrows c₁ and c₂ and the evaluation (`checker/vignettes/136-two-arrows-of-an-object-of-sections.ktt`, `137-values-at-a-point-of-the-family.ktt`):* **checked.** c₁ lies over the unit of const z₀ and c₂ over a. The evaluation κ goes from the pullback of F.E and Π(F.p, Z) over X to Z. It sends every arrow of this pullback over c₁ to q, with cells at the two ends.

       *D₀ ≡ 1 for a without a parameter (`checker/vignettes/138-the-lift-moved-to-its-end-is-constant.ktt`):* **checked**, for every family F over X with an end ⊤ at z₀, an end Z at z₁ and an arrow a : z₀ → z₁ with transport z : ⊤ → Z. Let L : D → F.E be the lift of a as a map out of the free arrow. Then t ↦ (L(t) transported along the arrow from u(t) to z₁) is the constant map z. For Z = ⊤ this is clear, (nat) gives it for the free family with ends ⊤ and Z, and (nat) again for every F.

       *The same with weaker conditions (`checker/vignettes/139-the-lift-is-constant-for-every-family.ktt`):* **checked.** Nothing is asked of the end z₁: its fibre is the pullback itself, and the transport of the family along a is computed from the family. Only the fibre over z₀ has to be ⊤.

       *D₀ ≡ 1 in [A, F] (`checker/vignettes/140-the-start-of-the-family-of-maps-is-a-point.ktt`):* **checked.** If the fibre of F over z₀ is ⊤, then so is the fibre of [A, F] over const z₀, so the last statement applies to [A, F] and to any arrow of [A, X] that starts at const z₀.

       *Reading [A, F] for F (`checker/vignettes/141-the-family-of-maps-read-for-the-family.ktt`):* **checked.** A map V → F.E/A is a map Ten(V, A) → F.E. This takes the cells over the base along, naturally in V, and it takes the transport of [A, F] to the transport of F.

       *D₀ ≡ 1 with the parameter A (`checker/vignettes/142-the-lift-is-constant-with-a-parameter.ktt`):* **checked**, for an arrow a of [A, X] from const z₀ to const z₁. Let ℓ : VI(A) → F.E be its lift. Then the map VI(A) → Z that sends t to the transport of ℓ(t) to z₁ is constant in t: it is the projection VI(A) → A followed by a map A → Z.
       *Maps out of ⊤ into [A, Y] read as maps A → Y (`checker/vignettes/143-arrows-with-a-parameter-at-a-point.ktt`):* **checked**. An arrow of [A, X] between constant points is read as the arrow const z₀ → const z₁ of maps A → X that it names, and the reading of a cell of [A, X] over V agrees with its restriction along a point of V.
       *The lift in [A, F] read for F (`checker/vignettes/144-the-lift-in-the-family-of-maps.ktt`):* **checked**. The lift is natural in the point, and the lift of an arrow of [A, X] in the family [A, F], read as an arrow of maps V ⊗ A → F.E, is the lift of its reading.
       *D₀ ≡ 1 with the parameter A, in the form that φ needs (`checker/vignettes/145-the-lift-is-constant-in-the-form-for-the-comparison.ktt`):* **checked**, for an arrow a : const z₀ → const z₁ of maps A → X and any e′ : A → F.E over const z₀. Let ℓ : VI(A) → F.E be the lift of a that starts at e′. It lies over the map VI(A) → X that a names, and from that map there is an arrow ν to const z₁, which is a at the start and the identity at the end. The transport of ℓ along ν is the projection VI(A) → A followed by a map A → Z.
       *A cell ≡ is determined by its arrow, and the value of a section at a lift (`checker/vignettes/146-a-section-at-a-given-lift.ktt`):* **checked**. If the arrow of a loop d : f ≡ f is the identity, then d is refl. This follows from (eqv), without associativity of arrows. With it, a transport along a cell can be left out in front of another transport, also over the base (from vignette 123). So the evaluation κ sends the point of the pullback with the parts ℓ and the section of c₂ to the transport of ℓ along ν.

       *The two arrows and the evaluation at their composite (`checker/vignettes/147-the-evaluation-at-a-composite-of-two-arrows.ktt`):* **checked.** Let E′ be the pullback of F.E and Π(F.p, Z) over X, and w₁₂ the composite of two of its arrows: the first stays at e′ and moves the section along q by c₁, the second is the lift ℓ with the section of c₂. The evaluation κ sends w₁₂ to q, with cells at the two ends. The second arrow counts for nothing there, by 145 and 146.

       *Equal arrows of a pullback (`checker/vignettes/148-arrows-of-a-pullback-with-different-ends.ktt`, `149-a-map-between-two-pullbacks-and-its-value-on-an-arrow.ktt`, `150-cells-between-maps-out-of-the-free-arrow-with-a-parameter.ktt`):* **checked.** Two arrows of a pullback with the same parts, and the same cell between the parts, are equal, also when their ends are different maps (148). A map g over B, with a cell β : g ; x₂ ≡ x₁, gives a map Φ of pullbacks. If an arrow w has the parts of l under Φ, and the value of β on the arrow is chosen to fit, then l ; Φ ≡ w (149). Such a β exists when g is a map out of the free arrow WV(A) with parameter A (150).

       *The comparison map φ and its value on the lift (`checker/vignettes/151-the-comparison-map-and-its-value-on-the-lift.ktt`):* **checked.** Let u : WV(A) → X be the map that names a, and E_u the pullback of F along u. The arrow of w₁₂ in Π(F.p, Z) gives a map γ : WV(A) → Π(F.p, Z), and β : γ ; π ≡ u is made with the value that 149 asks for. So there is Φ : E_u → E′, and φ := Φ ; κ : E_u → Y. Let λ be the lift of the arrow of WV(A) in E_u that starts at e′. Then φ(λ) ≡ q, with a cell at each end. Here Y is any object with a map j : Z → Y, k₀ : A → Z is the end of λ, and q is any arrow const s₀ → k₀ ; j of maps A → Y. In the texts on 136 and 147 above Y is Z; 147 and 151 have it for any Y.

       *The concrete family (`checker/vignettes/152-a-family-over-an-arrow-with-a-parameter.ktt`, `153-the-comparison-map-for-the-free-arrow.ktt`):* **checked.** The family over the arrow ga : const g₀ → const g₁ with the parameter A, with fibres ⊤ and A and transport 1\_A. The transport k₀ that 151 computes is the identity. So for every Y, x : A → Y and q : const s₀ → x there is a map E → Y that sends λ to q, with cells at the ends. With A := J, an operation on such q that is natural in Y is determined by its value on λ.

       *What is left after φ:* the two interval equations with the parameter A (step 2 of §4h), then Lemma Z and the last step.

       *An arrow read with a constant bottom (`checker/vignettes/154-an-arrow-read-with-a-constant-bottom.ktt`):* **checked.** This is bg, for multimaps (I, ⊤ ▸ Y). bg(w) has the sides w(0) ; t(i) and w(1). There is an operation back, and it undoes bg. So two arrows are equal if their readings are equal and the sides at 0 agree, which is what step 3 cancels.

       *The reading for maps out of a tensor (`checker/vignettes/156-the-reading-for-maps-out-of-a-tensor.ktt`):* **checked.** The same operation bg for arrows s → t of maps T → Y, with T := I ⊗ ⊤. The end of bg(w) is T → T → Y, the constant map at the point 1 followed by t. bg is natural in Y, it respects cells ≡, and if t is already constant then bg(w) is w, moved along t ≡ (constant ; t). The last point gives the base arrow under bg(λ).

       *Exact factors in a pullback (`checker/vignettes/155-exact-factors-in-a-pullback.ktt`):* **checked.** Vignette 119 factors an arrow n of a pullback through the lift ℓ up to a loop at each end. Now ℓ ; ν ≡ n holds with no loop, if n starts at a point whose fibre is ⊤. The two parts of each loop are trivial (they come from the exact cells of 118). The loop at the end goes into ν. The loop at the start is one of a map into the fibre ⊤, so it is trivial. For this, the fibre of a pullback over a point is computed: it is ⊤ if the fibre of the family is. The lift λ of E(A) starts at such a point. So the factor N of bg(λ) through λ exists with λ / ν ≡ bg(λ) exactly.

       *The factor N (`checker/vignettes/157-exact-factors-through-any-lift.ktt`, `158-the-reading-of-the-lift.ktt`):* **checked.** Exact factors exist through every arrow of the pullback whose part in F.E is a lift, so through λ itself. The reading bg(λ) lies over a cell of units between two constant maps, by the last two points of 156. So there is ν with λ / ν ≡ bg(λ), with no loop at the ends, and ν lies over units. This holds for every family F with fibre ⊤ at the start, with the parameter A := I ⊗ ⊤. And ν comes from the fibre (`checker/vignettes/159-the-fibre-of-a-pullback-over-a-point.ktt`, `160-the-factor-comes-from-the-fibre.ktt`): if Z is the fibre of F at the end, there are a map m : Z → Q and an arrow N of maps I ⊗ ⊤ → Z with N ; m ≡ ν, up to one given cell at each end. For the concrete family Z is I ⊗ ⊤.

       *(★) for every arrow out of a constant (`checker/vignettes/161-the-factor-is-an-arrow-from-the-identity.ktt`, `162-the-reading-is-one-arrow-after.ktt`):* **checked.** With Z = T = I ⊗ ⊤, the arrow N goes from the identity of T to the constant map 1, and N ; m ≡ ν, with the same cell m ≡ t used at both ends. The comparison map φ takes λ to any q : const s → x of maps T → Y, the reading is natural in Y, and m ; φ ≡ x. So bg(q) ≡ q / (N ; x) for every such q. The outer sides are identities, and the only cell in the middle is the unit law 1 ; x ≡ x. What is left of this step: the values of N at 0 and 1.

       *Automorphisms of the generic arrow are trivial (`checker/vignettes/163-automorphisms-of-the-generic-arrow-are-trivial.ktt`):* **checked.** Let p : p₀ → p₁ be the arrow of points of T = I ⊗ ⊤. Every cell u : p ≡ p is trivial. Proof. An arrow w : f → g of maps A → Y is an arrow of points of the residual, so u acts on it: Ω(w) : w ≡ w, and the value of Ω(w) at a point a of A is u whiskered with the map T → Y named by a ; w. Let M : const p₀ → 1 be the arrow of maps T → T with 1 at 0 and p at 1. Then Ω(M) at 0 is u whiskered with a constant map, so it is trivial, and at 1 it is u. The square of M over i is invertible, so a cell M ≡ M that is trivial at 0 is trivial at 1. No associativity of arrows is used.

       *A factor of a lift through itself is invertible (`checker/vignettes/164-a-factor-of-a-lift-through-itself-is-invertible.ktt`):* **checked.** Let Q be the pullback of a family F, ℓ : e → h an arrow of Q whose part in the total object of F is a lift, and w : h → h an arrow over an identity of the base with ℓ / w ≡ ℓ, by any cell. Then w has an inverse on both sides. In F this is the end of the proof of vignette 123. In Q it needs one more fact: an arrow of a pullback with identities as its two parts is invertible, whatever loop relates the parts over the base. This is what step 3 of the direct repair uses for D. It also applies to N(1), so D and N can be changed so that N(1) is the identity, and the exact value of N at 1 need not be computed.

       *The values of N, and arrows that λ absorbs (`checker/vignettes/165-arrows-that-the-lift-absorbs-are-invertible.ktt`):* **checked.** The reading bg(w) has the values w(0) ; t(i) and w(1) at the two points. So (★) gives q(0) ; x(N(0)) ≡ q(0) ; x(i) and q(1) ; x(N(1)) ≡ q(1). Let w : k → k be an arrow of maps V → I ⊗ ⊤ with (k ; λ) / (w ; m) ≡ k ; λ, by any cell. Then w is invertible: w ; m is, by the vignette before, and the comparison map φ takes m to the identity. In particular N(1) is invertible. For V := I ⊗ ⊤ and w := D this is the step of the second equation, once λ / D ≡ λ is there.
       *The first interval equation (`checker/vignettes/166-the-first-interval-equation.ktt`):* **checked.** M ; N ≡ bang ◁ i, the constant arrow at i : 0 → 1, with M : const 0 → id from vignette 163 and N : id → const 1 from vignette 162. (★) at q := M reads M ; N as bg(M). Three steps. (1) The square of a constant arrow is trivial: it is the interchange cell of bang ; i with i, and bang ; i is an identity, so this is a unit law. (2) If the square of w is trivial, so is that of bg(w), and it stays so when the target is replaced along ≡. (3) Two arrows of maps out of I ⊗ ⊤ with trivial squares and a constant target are equal if they agree at 1: the square then gives the value at 0, and an arrow is determined by its values and its square. At 1 both are i, by the values of bg(M).

       *The sides (`checker/vignettes/167-loops-at-the-start-of-a-free-arrow.ktt`):* **checked.** This is what the cancelling of bg needs, and it replaces the values of N and the cell α′ below. Let y : y₀ → y₁ be the free arrow of maps out of T = I ⊗ ⊤. Every cell from y(0) ; y₁(i) to itself is trivial. (1) For g : s₀ → x(0) the arrow const g ; M ▹ x has a trivial square: its reading is const g ; (M ; N) ▹ x by (★), which is const (g ; x(i)) by the first interval equation, and an arrow is trivially squared if its reading is. (2) Precompose y₀, y₁ and y with M. This gives a family of maps from the free arrow to itself, which is the identity at parameter 1 and goes through T at parameter 0. At 0 the cell is the image of a cell i ≡ i, so it is trivial (vignette 163). The family takes y(0) ; y₁(i) to the arrow of (1), so its trivial square carries this to parameter 1. An earlier version by hand asked for cells that are natural in the target, which was not enough: maps out of the family E are not known to be unique at this stage. The free arrow has unique maps out of it.

       *When D is the identity (`checker/vignettes/168-an-arrow-that-the-end-absorbs-is-the-identity.ktt`):* **checked.** Let D : 1 → 1 be an arrow of maps T → T with D ; N ≡ N and D(0) ≡ 1. Then q ; (D ▹ x) ≡ q for every arrow q : const s₀ → x. Both sides have the reading q ; (N ▹ x), by (★). Bg is cancelled with the sides at 0. These are cells from y(0) ; y₁(i) to itself in the free arrow, so they are trivial by vignette 167. The general q is the image of const y₀(0) → y₀ → y₁. For q := λ this makes D invertible (vignette 165), because the start of the family is constant. So if also D ; D ≡ D, then D ≡ 1. What is left of the second interval equation is a D with these three properties.

       *Arrows out of a string (`checker/vignettes/169-arrows-out-of-a-string.ktt`):* **checked.** Let U, V : F → G be arrows of maps out of the string 0 → 1 → 2, with cells e₁ : U ≡ V on 0 → 1 and e₂ : U ≡ V on 1 → 2 that agree at the point 1. Then U ≡ V. The proof takes the object where U and V agree, Last{(W) (h : W → S) (e : h ▹ U ≡ h ▹ V)}. The string has a map to it, by e₁ and e₂, and following it with h gives the identity. If e₁ and e₂ do not agree at 1, e₂ can be corrected when V is N on 1 → 2. N has an automorphism with any given value at 0, by the natural automorphisms of vignette 163.

       *The second interval equation (`checker/vignettes/170-the-second-interval-equation.ktt`):* **checked.** N is first changed by an automorphism of const 1, so that N(1) ≡ 1; then N(0) ≡ i. Let S be the string 0 → 1 → 2, and let f, g : S → T send 0, 1, 2 to 0, 0, 1 and to 0, 1, 1. There is an arrow Q : f → g that is M on 0 → 1 and N on 1 → 2, because M(1) ≡ i ≡ N(0). Let c : T → S be the arrow 0 → 2. Then c ; f ≡ 1 ≡ c ; g, so D := c ▹ Q is an arrow 1 → 1. It has the three properties that vignette 168 needs:

       - D ; N ≡ N, from Q ; (g ▹ N) ≡ f ▹ N. On 0 → 1 this is the first interval equation, and on 1 → 2 it is N ; const N(1) ≡ N.
       - D(0) ≡ M(0) ≡ 1, and in the same way D(1) ≡ N(1) ≡ 1.
       - D ; D ≡ D, from Q ; (g ▹ D) ≡ Q. On 0 → 1 this is M ; D ≡ M (vignette 168), and on 1 → 2 it is N ; const D(1) ≡ N.

       So D ≡ 1. The two equations on the string are checked on its parts by vignette 169. Loops at the points 0 and 1 are trivial, by the naturality of M and N, so it does not matter how the ends are identified.

       *The last step (`checker/vignettes/171-the-walking-arrow-has-one-arrow.ktt`):* **checked.** Every arrow t : 0 → 1 of T is ≡ i, with no hypotheses. It is the grid of Lemma Z. For the row with κ on both parts of the string, κ has to keep the arrow 0 → 2, which is vignette 120. Loops at κ between the rows do not matter, since M followed by κ absorbs them, and so does N followed by κ. (eqv) is used once, for maps from ⊤ to the object of arrows of T.

       *The free arrow (`checker/vignettes/173-the-free-arrow-has-one-arrow.ktt`):* **checked.** Any two arrows j₀ → j₁ of D = VI(⊤) are equal, with no hypotheses. D is a retract of T, and T has one such arrow. The two images have their ends read in the same way, so no loops have to be compared.

       *What these vignettes use of (coh)* *(2026-12-30).* They keep to the operation case, identities, unit laws, and equations with at most two arrows in one factor. `tools/audit_coherences.py` lists no exception among these vignettes and the files they import. An earlier form of vignette 166 used two equations between forms of the interchange cell (`xi3`, `gm3`) for `csh`: the square of a constant arrow bang ▹ v is trivial. They are gone.

       *The square of a constant arrow (`checker/vignettes/172-the-square-of-a-constant-arrow.ktt`):* **checked.** The input I is discarded, so w = bang ▹ v is w₀ ∘ k with k : I → ⊤ and w₀ an arrow of maps out of (⊤, ⊤).
       1. `sc_SQn`: the square of w₀ ∘ k at i is the square of w₀ at k ∘ i, for any k. The arrow i and the arrow w₀ are in two factors, with the map k between them, so this is not one of the equations allowed here. Nor can k be contracted by §2 of `cayley-and-contraction.md`, since the target of k is an input of w₀ (this was claimed here before; the reading `reviews/square-of-a-constant-arrow-reading-2026-12-30.md` found the mistake). It is **derived** by (nat) in k, at the signature (X : ⋆) (u, v : (X, T ▸ Y)) (c : u → v), as that reading proposed. At k = 1 what is left is that the square of an arrow w at an arrow j does not change when w and j are replaced by equal ones. That is (con) at each ≡ (`sq_A2`, `sq_B6`).
       2. `sc_ehz`: k ∘ i is an identity. There is only one map I → ⊤, and the lift with value an identity at i is one.
       3. `sc_gu4`: the square at an identity is trivial, by a unit law.

       *A condition that "(★) with sides" leaves out, and how to meet it* *(2026-12-29, by hand; read, holds: Update 3 of the review).* Step 3 of the direct repair reads bg(λ / D) ≡ (λ / D) / N ≡ λ / (D / N) ≡ λ / N ≡ bg(λ) and cancels bg. Cancelling bg needs the unit as the side at d = 0. That side contains the associativity cell of λ(0), 1₀ and the arrow i in E, with the identity in the *middle*. Before (thin) nothing says that this cell is the one given by the unit laws. Vignette 122 arranges this for an identity in the last place only. The same correction works in the middle:
       1. Let α(a, b, c) : (a ; b) ; c ≡ a ; (b ; c) be the cell of vignette 122. Let L(a, c) be the loop of a ; c that α(a, 1, c) makes with the unit laws. Both are preserved by maps, and by cells ≡ between the arrows.
       2. Put α′(a, b, c) := α(a, b, c) after the inverse of the loop L(a ; b, c). For b = 1 the loop is L(a, c), up to the cell a ; 1 ≡ a. So α′(a, 1, c) is the cell of the unit laws.
       3. For arrows between maps J → E use α′ in the object E/J of maps. Evaluation at the point 0 is a map E/J → E, so it takes α′ to α′. So the side at d = 0 is the unit.

       *Where the sides matter* *(2026-12-29, by hand; read, holds, with L-1 written in).* The sides have to be units in (★) for q := M and q := λ / D, and in the grids for M / D ≡ M, D / D ≡ D and D / N ≡ N, at the shared edge. Two more associativity cells have an identity in the middle at d = 0, and α′ is needed for them too: α(1₀, 1₀, i) in step 2, for M / D ≡ M by (★), and α(1₀, 1₀, E(0)) in step 5, where E is the inverse of D. (The grid with rows (const 1₀ \| M) and (M \| N) gives M / D ≡ M with no associativity cell.) The interchange cell of the grids in steps 1 and 4 has units as its sides, by subdivision: its outer edges are one composite read twice. In Lemma Z they do not matter. There U and V are arrows of the object of arrows of J, between the points t and i. A loop at t or at i between them only changes the inverse, and (eqv) takes a left inverse and a right inverse that may differ. The cell t ≡ i that comes out has a loop at 0 and at 1 as its sides, and these are identities by vignettes 108 and 116.
- **From the free arrow to strings:** *2026-12-29, checked* (`checker/vignettes/125-maps-out-of-the-family.ktt`, `126-strings-from-the-walking-arrow.ktt`), given (thin) for the free arrow. Let W be Z with a new first point o and an arrow a : o → z.
  - *Maps out.* For i : Z → Y and any arrow q : s → i(z) there is a map from the family E_J with fibres ⊤ and Z to Y. It is i on the end Z, s on the other end and q on the lift, with all cells (125). Vignettes 104 to 106 had this for Y = Z and i = 1.
  - *Retract.* So W is a retract of E_J.
  - *Factors.* Let f : o → i(x) be an arrow of W. Its image in E_J lies over an arrow t of the free arrow. If t ≡ i, then f ≡ a ; m for an arrow m : z → x of Z, up to a loop at each of o, x and z. If Z is a string, then so is W, and these loops are identities (vignettes 108 and 116). The case where they are identities is also stated (`fs`).
  - *The loops, and the induction* *(2026-12-30, checked: `174-a-string-with-a-new-first-point.ktt`, `175-the-step-to-a-longer-string.ktt`, `176-one-arrow-in-a-longer-string.ktt`).* Let M : const z → 1 be an arrow on Z whose value at z is 1_z, and let m : z → x be its value at a point x. Then W has an arrow const o → 1 of the same kind. Its value at o is 1ₒ, and at x it is a ; m. It is made as a map W → o/W into the comma, from the arrow const o → (inclusion of Z) that is a followed by M. An arrow u : o → y that is a value of it absorbs loops at y. So loops at o are identities, loops at z vanish after a, and loops at x vanish after a ; m. So if m is the only arrow z → x of Z, then a ; m is the only arrow o → x of W. The hypothesis t ≡ i is now a theorem (vignette 173).
  - *Strings* (`177-strings-have-one-arrow.ktt`): **checked, with no hypotheses,** for 0 → 1 → 2 and 0 → 1 → 2 → 3: every arrow from the first point to the last is the composite. The cells ≡ between two such arrows are unique too: contract the cell, and it is the composite of the two cells to the composite arrow. The same argument applies to the cells between those, and so on. A longer string takes the same lines again, with the data of the string before it. The induction over all lengths is outside the kernel, as for every statement over all contexts.
  - *The triangle and the pentagon* *(2026-12-30, `178-equations-from-a-string.ktt`, `179-the-pentagon.ktt`)*: **checked, with no hypotheses.** The string of four arrows also has one arrow from the first point to the last. So in the strings all cells ≡ between composites of the whole string are equal, and with them the triangle (associativity with an identity in the middle is given by the unit laws) and the pentagon hold there. For arrows q₁, …, qₙ between points s₀, …, sₙ of any object Z there is a map from the string to Z that takes the arrows of the string to them. A map takes the associativity cell to the associativity cell (vignette 122) and keeps composites of cells ≡, so both equations hold in Z. The associativity cell here is the derived one, `asW` of vignette 122. The points are maps ⊤ → Z; for maps V → Z the currying of vignette 114 would have to be repeated, which is not done. This is the kind of equation that step 5 of Proposition W uses.
- Then the grids of Lemma Z, as maps out of the string 0 → 1 → 2.

*What the whole proof uses of (coh).* I listed the coherences of vignettes 94 to 96 and 104 to 109 by a script, 162 of them. In each, after the entries of type ≡ are contracted, there are at most two arrows between maps in a string, and all arrows are in one factor. `LamC` does not occur. So no instance is an associativity of *arrows*, or an interchange. *Associativity of maps between objects is used* (S168): the coherence `asE` for three maps about 200 times, `as1` and `as2` for four maps in 95, and about 45 coherences whose types mention such associators, among them whisker associativity. They follow from (nat) by `cayley-and-contraction.md` §2, and the checker accepts this for every equation in the files that vignette 179 imports (§7). The statement of 109 is *at points* ⊤ → Z. The step to maps V → Z, which Lemma Z and Theorem D need, is checked in vignette 114 (next paragraph). The independent reading is `reviews/associativity-machine-check-reading-2026-12-29.md`. It also found that vignettes 107 to 109 prove what items 3 and 4 say.

*From points to maps* (`checker/vignettes/114-associativity-between-maps.ktt`, S168, unread except by the checker). Let f, g : V → Z be maps and a : f → g an arrow.
1. The input ⊤ can be discarded: there is π : (⊤, V ▸ V) with π(t₀, 1) ≡ 1 at the point t₀ : ( ▸ ⊤). This is (prod) without factors, that the free object on a point is ⊤.
2. So f gives f ∘ π : (⊤, V ▸ Z), and by (residual) a point f̂ : ⊤ → Z/V. In the same way a gives (I, ⊤, V ▸ Z), and an arrow â : f̂ → ĝ of points. The ends agree by the uniqueness of (residual).
3. Evaluation at V and t₀ takes f̂ to f and â to a, up to ≡, and it preserves a composite of two arrows. So the theorem of vignette 109 in Z/V gives (a ; b) ; c ≡ a ; (b ; c) for arrows between maps V → Z.

Here (coh) is used for operations with several inputs too. There are again at most two arrows in a string, all in one factor.

*A rule beyond the sheet, found later and removed.* Vignettes 96 and 108 applied (lift) of a last structure at a list (I, ⊤), and the sheet has it at an object only. The checker accepted this. Now it refuses it, and the two vignettes use a derivation from the tensor (vignette 112, S169). All of 94 to 109 pass with it, with the same final statement. The type of χ in the checker uses that whiskering preserves a composite, as said above.

*The second check* (`checker/cross-check.sh`, vignettes 104 to 109, 20 seconds an item): the Rocq table accepts every coherence and check that the export can write, except a few for which it gave no answer in time. It refuses none. The last check of 109, associativity itself, is not among them: its term uses arrows between multimaps (I, ⊤ ▹ X), which the export does not have. So for the whole term there is only the native checker.

## 7. Equations between maps of objects

*Added 2026-12-30 (S168, S184). The counts are from the checker. The rest is unread.*

**What is checked.** `tools/map_coherences.py` takes the 1719 equations t ≡ u of (coh) in the files that vignette 179 imports. After the entries of type ≡ are contracted, 516 of them have maps in three or more homs of objects. For each of the 516 it writes a term of the same type, made by (nat) and (con) from one coherence with fewer such homs. The native checker accepts all 516 (6360 items, 0 failed, about 4 seconds).
- *The last map of a string:* (nat) at the signature (X : ⋆), as in `cayley-and-contraction.md` §2.2.
- *A map k before a last factor u,* where u is a map, or a multimap with a second input, or two of these with an arrow between them: (nat) at (X : ⋆; u : X → Y), or at (X; u, v; c : u → v). The structure at the source is k ; u, and k is a morphism from it. So the middle factors of `cayley-and-contraction.md` §2.3 are now checked too, in these cases.
- *The entries of type ≡:* (con), one at a time.

476 of the 516 come down to at most two homs. The terms use lower coherences, such as the associator `asE`, in their types as they are. Three more equations (`turn` of 95, `ufA` and `ufAt` of 121) have an entry A ≡ B between objects, which the tool does not contract. By hand, they have at most two homs after that. Only the native checker has seen these terms.

**What is left: 40 equations, about substitution.** The tool prints them. A typical one is `asc` of vignette 114: for h : (J, T ▸ R), e : (R, V ▸ Z) and a point p of J,
```
e ∘ (h ∘ p)  ≡  (e ∘ h) ∘ p        as multimaps (T, V ▸ Z)
```
Here no map with one input is left to contract. The hand proof does not derive these equations:
- §§4 to 4h treat cells between multimaps with the same inputs, that is, one vertex or a chain. The researchers' notes start from a monoidal ∞-category, so composition of maps and ⊗ are coherent there by assumption (axiom 1 of `conjectures/outbox/associativity-from-units.md`). The transfer to K₀ did not name this assumption.
- For trees with several vertices, Proposition 1 of `one-pasting-rule.md` curries the cells into one chain. It uses "the instances over trees without cells" as an input.

So the result of §§0 to 4h is relative to those instances. Let (tree) be the statement that two composites of the same tree without cells are ≡, with the higher equations between such cells. The sheet is not affected, since it has (coh) for trees.

## 8. Associativity of substitution (S184)

*Added 2026-12-30. By hand. The first version was read (`reviews/associativity-of-substitution-reading-2026-12-30.md`): the method is sound, with four gaps N-1 to N-4. The repaired version was read too (the same file, *Second reading*), and it holds except for the Lemma (N-2). **The proof of that Lemma is new again, and unread** (P-1, P-2).* **Claim: K₀ proves (tree).** So the condition in §0 can go, if this holds. §8.1 defines a property of objects and shows that it passes from Z to Z ⊗ I. §8.2 proves (tree) from it. §8.3 shows that there is no circle.

### 8.1 Rigid objects

*Arrows both ways* between maps f, g : X → Z are cells a : f → g and b : g → f, both in the last gap (X, I ▸ Z). Nothing is asked about their composites.
- **(R)** Z is *rigid*: whenever there are arrows both ways a, b between maps X → Z, for any X, a is invertible.
- **(N)** Z has *no loops*: Z → Z × Z is monic. So a cell θ : f ≡ f, for a map f : X → Z, is refl.

Each is **one** property, Inv of one map, and not a list over all dimensions. For (R) let B(Z) → [I, Z] be the object of all pairs (a, b), with its projection to a. Z → [I, Z] is monic by (eqv), and (R) says that B(Z) lands in it. So the source X is generic, and there is no induction on disks. By exchanging a and b, b is invertible too.

*Why not only on points.* If arrows both ways between *points* are invertible, those between maps need not be. The reading has the example of the 2-category with one object and the hom (ℤ, ≤, +) (N-1).

> **Lemma R1.** (R) and (N) are closed under limits. If Z has both, so has [I, Z].

*Proof.* An arrow into a limit is invertible if its components are, since ≡ is monic in →. (N) for [I, Z] is (N) at the maps X ⊗ I → Z. For (R) let a, b be arrows both ways between maps φ, ψ : X → [I, Z]. As cells of Z they are (X, I, I′ ▸ Z), with I′ the input of [I, Z].
1. At I′ = 0 and 1 they are arrows both ways between maps X → Z in the last gap. By (R) all four are invertible. Contract the two of a. Those of b become loops, and are refl by (N).
2. What is left of a and b are 2-cells φ → ψ and ψ → φ with fixed ends. By (arrow) at j = 1 and units, a 2-cell with fixed ends is an arrow in the middle gap (X, I, I′ ▸ Z) and also one in the last gap (X, I′, I ▸ Z), in the opposite direction. We have both directions. So there are arrows both ways between φ and ψ, as maps X ⊗ I′ → Z, in the last gap. By (R) they are invertible. Contract. Then the 2-cell is an identity, and a is invertible. ∎

> **Lemma R2.** If Z has (R) and (N), so has T := Z ⊗ I.

*Proof.* Let p : T → I. Three facts are used, all from the part of the notes for one hom.
- *(i)* The fibres of T are Z and Z, and their inclusions are monic. The object H_T of arrows from the fibre over 0 to the one over 1 is [I, Z] ×_Z [I, Z] (Lemma H, step 2, at generic points).
- *(ii)* A map X′ → X of objects over I is an equivalence if it is one on the fibres over 0 and 1 and on the objects H. For X is glued from these three (`collage-rule.md` §4.1, Proposition 5).
- *(iii)* [I, I] → I × I is monic. Both are fibrations over I by the source, and by (thin) the fibres over 0 and 1 are I → I and ⊤ → I, which are monic.

*(N).* Let L(T) → T be the object of loops of T. I has (N) by (i) at Z = ⊤. So L(T) → T is over I, and on the fibres it is L(Z) → Z, an equivalence. A loop of an arrow of T, trivial at the ends, is a loop in H_T, which has (N) by Lemma R1. So L(T) → T is an equivalence by (ii).

*(R).* Let a, b be arrows both ways between f, g : X → T.
1. p a and p b are arrows both ways between maps X → I. Their composites are identities by (iii), so p a is invertible by (eqv). Contract it. Then p b is a loop, so refl by (N) for I. Now a and b lie over a map q : X → I.
2. Let P → X be the locus where a is invertible. It is monic. It is all of X over 0 and over 1, by (R) for Z.
3. *On the objects H.* Let h : V ⊗ I → X be an arrow over 0 → 1. Then a at h is an arrow f h → g h between maps V ⊗ I → T, in the last gap, and b is one back. At the ends of h all four are invertible, by 2. Contract the two of a; those of b are refl, by (N). So we have 2-cells both ways between f h and g h with fixed ends. As in Lemma R1 these are arrows both ways between maps V → H_T. H_T is rigid by Lemma R1. So a at h is invertible, and h is an arrow of P.
4. By (ii) P → X is an equivalence. ∎

> **Theorem C (cubes).** For the family Q → ℕ of all cubes, every Q_k has (R) and (N), and this holds for a generic k.

*Proof.* (R) and (N) are properties, so there is the locus L → ℕ of the k for which they hold. It is monic. 0 is in it, since Q₀ = ⊤. Let Q_L be the family over L. Its total object has (R) and (N): L is a groupoid with (N), so all arrows and loops are in the fibres. (The locus is that of the family over ℕ, so the properties hold at every generic k : L.) By Lemma R2 Q_L ⊗ I has both. It lies over L ⊗ ⊤ ≃ L with the fibres Q_k ⊗ I, since – ⊗ I commutes with pullback to the summands of the set L. So it is the family of the Q_{k+1} over L. So L is closed under successors. As ℕ is the first structure with 0 and a successor, L → ℕ has a section, and L = ℕ. ∎

This is the induction of `groupoid-on-the-right.md` §9, step 2. It is inside the kernel and uniform in k, as (cubes) needs (N-3).

*Groupoids.* A groupoid W has (R), since every arrow into it in the last gap is invertible. It need not have (N). So W × Q_k has (R), by closure under products.

### 8.2 (tree) from rigid cubes

> **Theorem T.** Let L and R be two composites of a tree with inputs X₁, …, Xₙ and output Z. Then L ≡ R.

*Proof.*
1. *Arrows both ways.* Put an arrow w : e → e′ at one vertex e. The operation case of (coh) gives a cell from L, with e, to R, with e′, since one end uses the source of w and the other its target. At w = 1 this is α : L → R. In the same way there is β : R → L. Both are natural in every Xⱼ, by (nat) at the last signature with the carrier Xⱼ and the vertex that Xⱼ enters. They are natural in Z and in the inner edges by (nat) as in §7.
2. *Invertibility is a property.* Curry the inputs other than Xⱼ away. Then α is a map Xⱼ → [I, Y], for an object Y made from Z by residuals. The map Y → [I, Y] is monic, by (eqv). Let P → Xⱼ be its pullback along α. So P → Xⱼ is monic, and α is invertible iff this map is an equivalence.
3. *Detection.* By (cubes) it is enough that every cube of Xⱼ lifts to P, with a groupoid W of parameters. The spheres of lifts are filled since P → Xⱼ is monic. A lift of q : W × Q_k → Xⱼ says that α is invertible after q, and by 1 that is α for the tree with W × Q_k in place of Xⱼ. Do this for one input after the other. So all inputs may be taken of the form W × Q_k.
4. *Universal vertices.* Every vertex is ≡ to a universal multimap followed by a map with one input. By 1 it is enough to treat the tree of universal multimaps, with a vertex without inputs replaced by t₀ : ( ▸ ⊤). Then Z is a tensor of objects W × Q_k and ⊤. By the Lemma below Z ≃ W′ × Q_m.
5. So Z has (R). α and β are arrows both ways between two maps X₁ ⊗ … ⊗ Xₙ → Z. So α is invertible, and L ≡ R.

*Higher equations.* Let θ, θ′ : L ≡ R be parallel cells made from such cells. |θ| and |θ′| are arrows, and step 1 one dimension higher gives cells both ways between them. Steps 2 to 4 apply. By (R), used as in step 2 of Lemma R1, |θ| ≡ |θ′|. So θ ≡ θ′, since ≡ is monic in →, by (eqv). The same in every dimension. ∎

> **Lemma (N-2).** For groupoids W, W′ and all objects X, Y: W ⊗ X → W × X and X ⊗ W → X × W are equivalences, and (W × X) ⊗ (W′ × Y) ≃ (W × W′) × (X ⊗ Y).

*Proof.* Both halves use this fact, which is the relation behind (θ) in §8.3 and which the second reading derived for trees of depth one.

> **(E)** Let a tree have the vertices u ; f̂ᵥ, with u universal multimaps and f̂ᵥ maps. *One* chosen composite of the tree is ≡ to the nested ⊗ of the maps f̂ᵥ after E, where E is the same composite of the universal multimaps alone. E is an equivalence and natural in every input.

It follows from (nat) at the maps f̂ᵥ (§7) and from ⊗ on maps. An equation of (tree) comes in only when *two* composites of a tree are compared. So a proof that writes each tree in one way, and moves maps through ⊗ and E, uses no equation of (tree).

*On the left* (the argument of `groupoid-on-the-left.md`, Theorem C′, written with maps). Let t̂ : W ⊗ X → Z. A mixed cell of t is given by the evaluations e : [I, W] ⊗ I → W and e′ : I ⊗ (I\X) → X.
1. By (E) the composite over the list ([I, W], I, I, I\X) is t̂ ∘ (e ⊗ e′) ∘ E.
2. W is a groupoid, so e ≡ s ∘ pr, for the source s : [I, W] → W and pr := ρ ∘ ([I, W] ⊗ !), with ! : I → ⊤.
3. By ⊗ on maps, e ⊗ e′ ≡ ((s ∘ ρ) ⊗ e′) ∘ (([I, W] ⊗ !) ⊗ 1). By naturality of E in its second input, the composite of 1 is a map out of the list ([I, W], ⊤, I, I\X), after ! in the second input.
4. So the square in the middle I ⊗ I factors through ! ⊗ I : I ⊗ I → ⊤ ⊗ I ≃ I. The cell of the square goes to a cell of I between two arrows 0 → 1, which is invertible, by (thin). So the mixed cell is invertible, and (prod) gives the claim.

(prod) and the word "mixed" are about one composite t ∘ (e, e′), and it does not matter which. Two choices of E differ by an automorphism of the list that is natural in both I's. At points of the two I's it is one automorphism of the other inputs (*θ at a point*, §8.3), so the squares are the same after it, and one is invertible iff the other is.

*On the right* the arrow of W is of the form (I, V ▸ W), and the datum does not speak about it. This is `groupoid-on-the-right.md`. Its steps, one by one:

| Step there | Equations between composites | Source |
|---|---|---|
| Lemma 1 (the ends of T = I ⊗ U) | (σ ⊗ U)(δ ⊗ U) ≡ σδ ⊗ U, and the same with χ; a constant map ⊗ U is the projection, then an end | ⊗ on maps. Two inputs |
| the pushout [2] ⊗ U | none: maps out of it are maps [2] → C/U | (lift) with an input beside the carrier. Two inputs |
| (1), maps T → C as triples; (2), crossing arrows of [2] ⊗ U; Lemma 4 | pasting in one hom, with a parameter on the left: lists (Q, ⟦Dʲ⟧) | gluing over I and descent (`collage-rule.md` §4.1), after §§4 to 4h |
| Lemma 2 and Proposition 3 | composites of cells of type ≡; a map preserves composites; the composite of two arrows of C/U is restriction along δ | contraction; units; naturality in the first input of (–, U ▸ C) |
| Theorem A: I\C is a groupoid | (I, V, I ▸ C) read as maps out of (I ⊗ V) ⊗ I and of I ⊗ (V ⊗ I). The constant map of the one is that of the other after an automorphism of I ⊗ V, natural in V | naturality of ρ and of the equivalence between the two. The claim is that a map is an equivalence, so the automorphism does no harm |
| Theorem C: the mixed cell with ev_K : (I, I\K ▸ K) | the composite over ([I, W], I, I, I\K) | (E), as on the left, now with ! in the third input |

Corollary B for j ≥ 2 and §9 there are not used. So no equation of (tree) is used, neither for the old substitution nor for the new one. The pasting in one hom is what §§4 to 4h prove, so the right half comes after them.

*The last claim.* The two sides are W ⊗ X ⊗ W′ ⊗ Y and W ⊗ W′ ⊗ X ⊗ Y, and X ⊗ W′ ≃ X × W′ ≃ W′ × X ≃ W′ ⊗ X. This uses ⊗ on maps and *some* equivalence (A ⊗ B) ⊗ C ≃ A ⊗ (B ⊗ C), but no equation about it: step 4 only needs that Z is equivalent to W′ × Q_m in some way. For the same reason Q_k ⊗ Q_l ≃ Q_{k+l}, by induction on l, is enough. ∎

The idea that was missing in the first attempts is step 2: L ≡ R is data, but "α is invertible" is a property, so it can be tested on cubes.

### 8.3 Why this is no circle

Theorem C uses §§4 to 4h: (thin), Lemma H and the gluing of objects over I. These use some instances of (tree). So one has to see which.

**Which instances are used.** In the checked part they are the 40 equations of §7. I went through all 40, and the reading through 15. *Each has a point, or an arrow between points, put into a tree of two vertices.* They say
```
(g ∘₁ h) ∘₁ p  ≡  g ∘₁ (h ∘₁ p)          (g ∘₂ h) ∘₁ p  ≡  (g ∘₁ p) ∘ h          (u ∘₁ p) ∘ q  ≡  (u ∘₂ q) ∘ p
```
with the mirror images, or that these cells are natural in an arrow. In the part by hand (§4h, *The last step without the audit of (H)*) I find the same, and so does the reading. One equation there has no point: the grid's (u ∘₁ f) ∘₂ g ≡ (u ∘₂ g) ∘₁ f with *maps* f and g. That is a case of (nat) (§7), so it is derived. The equivalences (A ⊗ B) ⊗ C ≃ A ⊗ (B ⊗ C) are used, with their values at points, but no equation between two composites of them.

**These instances can be had by a choice.** Use ⊗ with two factors, its functoriality in each factor, which is about maps with one input, and the unit maps λ_T : ⊤ ⊗ T → T and ρ_T : T ⊗ ⊤ → T. They are natural, and λ_⊤ ≡ ρ_⊤ since ⊤ is terminal. Let a_{A,T,V} : (A ⊗ T) ⊗ V → A ⊗ (T ⊗ V) be the natural equivalence that multimaps with three inputs give.

> **Lemma N.** a can be changed by natural automorphisms so that the three unit triangles hold:
> λ_{T⊗V} ∘ a ≡ λ_T ⊗ V at A = ⊤,   (A ⊗ λ_V) ∘ a ≡ ρ_A ⊗ V at T = ⊤,   (A ⊗ ρ_T) ∘ a ≡ ρ_{A⊗T} at V = ⊤.

*Proof.*
1. The first triangle holds up to an automorphism r_{T,V} of T ⊗ V, natural in T and V, with r ∘ λ ∘ a ≡ λ_T ⊗ V. Replace a by (A ⊗ r_{T,V}) ∘ a. At A = ⊤ naturality of λ gives λ ∘ (⊤ ⊗ r) ∘ a ≡ r ∘ λ ∘ a, so the first triangle holds.
2. The second holds up to s_{A,V}, an automorphism of A ⊗ V with s ∘ (A ⊗ λ_V) ∘ a ≡ ρ_A ⊗ V. At A = ⊤ the first triangle with T = ⊤, λ_⊤ ≡ ρ_⊤ and λ_{⊤⊗V} ≡ ⊤ ⊗ λ_V give s_{⊤,V} ≡ 1. Replace a by s_{A,T⊗V} ∘ a. The second triangle holds by naturality of s at λ_V, and the first is unchanged.
3. The third holds up to t_{A,T}, an automorphism of A ⊗ T with (A ⊗ ρ_T) ∘ a ≡ t ∘ ρ_{A⊗T}. The first triangle at V = ⊤ gives t_{⊤,T} ≡ 1, and the second at V = ⊤ gives t_{A,⊤} ≡ 1, by naturality of ρ. Replace a by a ∘ (t⁻¹_{A,T} ⊗ V). The third triangle holds by naturality of ρ, and the other two are unchanged. ∎

**The new substitution.** Let a′ be the associator of Lemma N. Read a multimap with inputs A, T, V as a map out of A ⊗ (T ⊗ V). Then for h : (T, V ▸ X) and g : (A, X ▸ Z) the composite g ∘₂ h is g after A ⊗ h, and nothing has to be chosen. For h : (A, T ▸ X) and g : (X, V ▸ Z) let the new g ∘₁ h be g after (h ⊗ V) ∘ a′⁻¹. So

> **(θ)** every new composite is the old one after an automorphism θ of the inputs. θ depends only on the shape of the tree. It is a composite of r, s and t, and natural in every input. For a list of at most two inputs, and for maps with one input, θ is 1.

Putting a point into a slot is λ or ρ, and the three laws above are the triangles.

*θ is natural in cells of every dimension.* r, s and t are cells of type ≡ or maps, made for generic objects. Their naturality at a map T → T′ is (nat). A j-cell between maps X → T is a map X ⊗ ⟦Dʲ⟧ → T, by the residuals and (tensor), so naturality at cells is naturality at this map, with X ⊗ ⟦Dʲ⟧ for the input. The equation is the one of §7 with one vertex after the map, so it is derived in K₀.

*θ at a point.* Let θ be an automorphism of S ⊗ X ⊗ T, natural in X. At a point x : ⊤ → X it is θ_⊤, an automorphism of S ⊗ T that does not depend on x, by naturality at x.

**The rules hold for the new substitution (N-4).** The terms for maps with one input, their cells, and ⊗ on maps do not change. What changes is a rule in which a multimap or a point is put into a slot of a list with at least two other inputs.

| Rule | For the new substitution |
|---|---|
| structural rules, units | f with 1 in a slot: θ is 1 for a map with one input. No change |
| (arrow): c : (S⃗, I, T⃗ ▸ A) is the same as its ends c[0], c[1] and its cell c[i] | By *θ at a point*, the new c[0], c[1] and c[i] are the old ones after the same θ_⊤. So take the old rule at the data after θ_⊤⁻¹. The same for j-cells: ⟦Dʲ⟧ is one more input, and θ_⊤ is natural in it |
| (lift) and (unit) for last structures, residuals | The universal cell is composed with a multimap g into the residual. The new composite is the old one after θ, which is natural in g. So lift the old data after θ⁻¹. Uniqueness is the same statement after θ |
| (lift) for first structures beside a list, (tensor) | The universal multimap m is put into a slot of c. The new c ∘ m is the old one after θ. So lift the old data after θ⁻¹ |
| (nat) and (con) | The type C is any type, so also one written with the new composites. The components of a morphism are composites with one map k, in a slot or at the end, and these do not change |
| families, (lift) into ⋆, descent, (img), (fill) | The lists in the definition of Fib have the two inputs (W, I), and θ is 1 there. For cells they are (W, ⟦Dʲ⟧, I), and the line on (arrow) applies |
| (coh), operation case | See below |

*The operation case.* A cell put into a slot is a map with ⟦Dʲ⟧ as a further input, so whiskerings are covered by (θ). The other cells of the operation case would need a new cell whenever its two ends are composites of trees with different shapes. **There is none in the checked part.** I listed all coherences about multimaps in the 77 files that vignette 179 imports. 431 are of type ≡, and only 7 have a directed type. Four of them move an arrow s → t along s ≡ s′ and t ≡ t′, one is the composite of two arrows between multimaps with the same list, and two are the identity and the move for arrows between points. None has a tree with two vertices. All lists have at most three inputs. In the part by hand the cells of the operation case are pastings in one hom and whiskerings. The one place that uses the operation case for trees is step 1 of Theorem T, and that is about the old substitution.

So the proof of §§4 to 4h runs with the new substitution, and gives (thin), Lemma H and the gluing over I for it. Then Lemmas R1 and R2 and Theorem C hold. The words "rigid", "no loops", "groupoid" and "Q_k" are about maps with one input, ⊗ of objects, and cells with the input I or ⟦Dʲ⟧ beside *one* other input. They do not change. So Theorem C is a statement of K₀, and Theorem T applies to the old substitution, the one of (coh). ∎

### 8.4 What to check in a reading

1. Lemma R1, step 2: the passage between the middle gap and the last gap for 2-cells with fixed ends.
2. Lemma R2, (R), step 3, and fact (ii) for the monic map P → X.
3. In the table: (arrow) by *θ at a point*, and the last two lines. The count of directed coherences can be repeated by a search for `coh` with `|>` in the files that 179 imports.
4. The Lemma (N-2): fact (E), step 4 on the left, and the table for the right. *Points 1 to 3 are read and hold; this one is open.*
