# Descent as one rule with two clauses: the text for the sheet

*2026-12-23, "Make the kernel uniform in CaTT style", at the coordinator's request, ledger S109, S115. A prepared text for sheet §7 and §11. It rests on `descent-is-effectivity.md` (read). **The rule is on the sheet with its two clauses.** §2 is read and right (`reviews/descent-one-rule-s2-check-2026-12-23.md`; and `reviews/descent-one-rule-section-2-reading-2026-12-23.md`; their precisions are written in). f ; g is f first. I = ⟦D¹⟧, c : ι₀ → ι₁ the generating cell of A ⊗ I, q : A ⊗ I → A the projection.*

## 0. Result

`descent-is-effectivity.md` leaves (effective) for cocartesian families, at ≡ and at →, and states it with a plain pushout P(h) (§7 there). There the rule at → still had a third clause, that the arrows e → h(e) are lifts. **With P(h) this clause follows from the other two** (§2). So the rule has the same two clauses at both types:

> *the glued family is a family, and its restrictions to the pieces are the given ones.*

## 1. The rule

A **gluing datum** consists of a base S, families over the pieces, and a map h over A:

| T | base | data | glued object G_T(h) → S |
|---|---|---|---|
| ≡ | S := B ⊔_A C, the pseudo pushout of j : A → B, k : A → C | F_B : Fib(B), F_C : Fib(C), h : j*E_B → k*E_C over A **with Inv(h)** | E_B ⊔_{j*E_B} E_C |
| → | S := A ⊗ I | F₀, F₁ : Fib(A), **any** h : E₀ → E₁ over A | q*E₀ ⊔_{E₀} E₁, glued at the end 1 |

```
(effective)   arity:  T ∈ {≡, →},  a gluing datum of type T
              type:   a fibration structure on G_T(h) → S;
                      Inv of the maps from the given total objects to the restrictions of G_T(h) to the pieces
```
Both rows are one pushout. The second is the first for A ⊗ I ≃ (A ⊗ I) ⊔_A A, with E_B := q*E₀, but there h need not be invertible. That is what is assumed about ⊗: a map may be glued in along the end of a cylinder.

## 2. The arrows e → h(e) are lifts

Let M : q*E₀ → G(h) be the leg, G := G_→(h). By the two clauses G → S is a cocartesian fibration with ends E₀ and E₁. Let t : E₀ → E₁ be its transport along c.

> **Proposition.** The arrows M(a, 0, e) → M(a, 1, e) = h(e) are lifts. So h ≅ t, by the comparison that they define.

*Proof.* For an object Z let 𝒞_Z be the maps E₀ → Z, with maps q*E₀ → Z as arrows. These are the sections over A of Π(E₀, Z) of `descent-is-effectivity.md` §1 and the arrows between them over the identity of A. So they compose. Let Λ : q*E₀ → G be e ↦ the lift from (a, 0) to (a, i). It is an arrow of 𝒞_G from ι₀ to t, where E₀ and E₁ are read in G.
1. *Two descriptions of maps out of G.* Let z₁ : E₁ → Z. A map F : G → Z that is z₁ on E₁ is an arrow z₀ → h ; z₁ of 𝒞_Z, namely M ; F, by the definition of G as a pushout. It is also an arrow z₀ → t ; z₁, namely Λ ; F, by Proposition 2 of that note for the fibration G. That Proposition uses no descent. Both are over the same pair (z₀, z₁): the pushout reads z₀ as M ; F at the end 0, Proposition 2 reads it as F on ι₀*G, and by the second clause these are one inclusion of E₀. So there is an equivalence β, for each z₀, from arrows z₀ → t ; z₁ to arrows z₀ → h ; z₁.
2. *β is composition with an arrow.* F is a section of the cartesian fibration Π(G, Z) → S, and on c it is an arrow σ from z₀ to z₁. By that proof σ is x followed by the lift R of c at z₁, with x = Λ ; F. Restriction along M is a map M* : Π(G, Z) → Π(q*E₀, Z) over S. It need not preserve lifts, but it preserves composites, and it is the identity at the end 0. (Π(q*E₀, Z) ≃ q*Π(E₀, Z), by limits. So an arrow of it over c goes to an arrow over q(c) = 1, and is a map q*E₀ → Z. Composition with an arrow over 1_{ι₀} and composition in 𝒞_Z are the same: gluing over A ⊗ ⟦[2]⟧ and restriction to the long edge, by (universal) at ≡.) So M ; F = M*(σ) = x ; v with v := M*(R) : t ; z₁ → h ; z₁. Hence β(x) = x ; v.
3. *v is invertible.* Take z₀ := h ; z₁. The identity is β(w) = w ; v for some w. Take z₀ := t ; z₁. Then (v ; w) ; v ≅ v = 1 ; v, so v ; w ≅ 1, since β is an equivalence.
4. Take Z := G, z₁ := the leg E₁ → G and F := 1. Then M ≅ Λ ; v. R, the cartesian lift in Π(G, G), sends a point of G to its transport to the end 1, followed by the leg, so every component of v = M*(R) lies in E₁, over the end 1. So the arrow M(a, 0, e) → h(e) is a lift followed by an invertible arrow over an identity. That is a lift, since j is stated by limits and so does not change along an invertible cell. ∎

*Why the same proof was circular with L(h).* `cells-and-ghost-disks.md` §3 has this argument for the glued object L(h) with inverted squares, and it uses (universal) for L. That is derived from the clause in question (Corollary 3 of `descent-is-effectivity.md`). For P(h) the statement needed is Proposition 2, which holds without descent.

*Checks.* In spaces, with I = ⊤, the clause on the ends fails, and the Proposition uses it to read z₀ on E₀. In Cat_ω with ×, the first clause fails when h does not preserve lifts. It should: then no transport can be h.

## 3. What moved to §11 as derived

| | From |
|---|---|
| (universal) at ≡, both variances | last structures (there already) |
| (universal) at →, both variances, for q*E₀ ⊔_{E₀} E₁ | last structures and (lift) at an arrow (`descent-is-effectivity.md` §2) |
| the arrows e → h(e) are lifts | §2 |
| (C2): q*E₀ is E₀ ⊗ I with its vertical squares inverted. So a map out of G_→(h) is also given by arrows e → h(e) | §7 there |
| (effective) for cartesian families | §5 there |
| (DESC), (DESC-maps), both variances | §4 there, and as now |

**Duality** is then a statement about derivations: the image of a derivation under the duality that reverses all cells is again one, with the image of (effective) replaced by its derived term. The choice of cocartesian is a convention.

**What went from §7:** (universal) with its canonical map and N_F(sq), the object L_→(h) with its vertical squares, the clause "m is a lift", and the sign v in the arities. The sign stays in the definition of Fib^v and in "of either variance" for N ×_P X.
