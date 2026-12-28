# Fixed families by their form: an operation gives its value once

*2026-12-28, ledger S139. Thread "Design a universe of ω-categories". Argument level, **read** by "Check kernel derivations and decidability" (`reviews/fixed-families-by-their-form-check-2026-12-28.md`): it holds, with F-1 to F-3, which are written in. The proof of the case F-1 below is new and **unread**. A proposed simplification of `structures-over-the-sort.md` §1. Reason: in the present text an operation d over w carries its value twice, as the family w and as an expression E at a generic point of the source, with a cell e : E ≡ w_s. That is the least clean part of the typing rules.*

## 0. The change

> **The check reads w itself.** An entry is d : S⃗ → X over w, with w *fixed*. There is no E and no e.

Let S := S₁ ⊗ … ⊗ Sₙ, and let X be the outer carrier over ⋆. **w : (S⃗ ▸ ⋆) is fixed** if it has one of three forms:

```
(leaf)       t ; G              t a term out of S⃗,  G a family over Γ, or El
(total)      ∫_F G              F fixed over S,  G fixed over ∫F.   The family ∫G → ∫F → S
(structure)  U_Y(Ψ) → S         S a core,  Ψ a first or last signature over S with carrier Y,
                                whose places hold totals of fixed families over S
```
In (structure) the carrier Y has a map to S. For a first Ψ this is a carrier over S, and for a last Ψ it is an entry s : Y → S. Every other entry lies over S: its sources are fibre products over S. X and S do not occur in Ψ in any other way.

- *S a core* means Core(Z), ⊤, or a fibre product of cores over Γ. This is a syntactic test (F-2). "S is a groupoid" would be a property to prove.
- *Family.* U_Y(Ψ) → S is a family without further data, since every map into a groupoid is one: arrows of S are invertible, so the lift of an arrow is e itself, moved along a cell of type ≡.
- *Recursion.* If Y lies over ⋆ too, the values of the entries of Ψ are fixed by the same three forms, with Y in the place of X (F-3).
- *Objects over Γ.* K is the total of the leaf ! ; K, with ! : S → ⊤.

*Examples.*
```
nat    S = ⊤             ℕ                                                        (leaf)
sum    (a, c)            ∫_{a ; El} (ev ; El)                                      (total) of two leaves,  ev(a, c, x) := c x
fun    Core X × Core X   ∀( W;  s : W → S;  f : ∫(a ; El) ×_S W → ∫(b ; El) over S )     (structure), with × for the functions
next   Core{a, c}        the universe over s : S, with the seed ∫_{a ; El} (ev ; El)     (structure), for a carrier over S and ⋆
```
The surface may still write `over (a, b). Fun(El_a, El_b)`. The elaborator writes the family, and the checker sees only the family.

## 1. Why it is enough

What the proofs use is that w is *preserved*: for a morphism h : (X, El) → (Y, F), with k := S⃗(h) : S → S′, one has w ≡ k ; w′.

> **Proposition.** Every fixed w is preserved.

*Proof.* By recursion on the form.
- *(leaf)* For G over Γ, the terms t of the two sides are joined by (nat) at an object over Γ. For El: t ; El ≡ t ; h ; F, and t ; h ≡ k ; t′ by (nat) at the target X.
- *(total)* Totals commute with pullback, and k lifts to ∫F → ∫F′, which is a pullback square by the case for F.
- *(structure), last.* A map W → k\*Y′ over S is a map W → Y′ over S′, so it is a structure on W over S′. An entry with source P′ ×_{S′} W is the same as one with source k\*P′ ×_S W, and k\*P′ ≡ P by the recursion. So k\*Y′ has the universal property of Y.
- *(structure), first, Y over S only.* S and S′ are groupoids, so k\* has a right adjoint k_\* on objects over S. It lifts to structures, since every entry lies over S and first structures are closed under limits. So k\* preserves first structures.
- *(structure), first, Y over S and ⋆,* as for `next`. Here k_\*Z is not a structure: at an entry over ℕ its only candidate for El is a power of ℕ (F-1). The remedy is to take El from Y′. Let Z be a structure of Ψ over S, and put
```
Z′  :=  ∀( W;  y : W → Y′;   z : S ×_{S′} W → Z over S;   e : pr ; y ; El′ ≡ z ; El_Z )
```
  A point of Z′ over s′ is a point y of Y′ over s′ and, for each s in k⁻¹(s′), a point z_s of Z with El_Z(z_s) ≡ El′(y). Its family is El′(y).
  1. *Z′ is a structure of Ψ′ over S′ and ⋆.* An entry d sends (y, z, e) to (d y, d z, and the cell w at e). This uses that the values of Ψ are fixed, so they agree on arguments with the same El. For Y full in ⋆: an arrow of Z′ is an arrow y → y₁ with arrows z_s → z_{1,s} over the same map of fibres. Z is full, so the second is determined by the first. So Z′ is full.
  2. *Existence.* (lift) for Y′ gives Y′ → Z′. Its composite with Z′ → Y′ is 1, by (unit). So it gives for each y the points z_s, that is, a morphism k\*Y′ → Z.
  3. *Uniqueness.* For two morphisms u, v : k\*Y′ → Z, take the object of the y with a cell u(y, s) ≡ v(y, s) over El for all s. It is a structure over Y′ in the same way, so Y′ has a section into it. The same with the parameters of any type C gives (unit).

  So k\*Y′ is first. For k a point s : ⊤ → S this is Lemma T-1 of `reviews/structures-over-the-sort-two-bases-check-2026-12-27.md`. The proof uses only last structures and the rules for Y′, so it holds in the syntax and in every model. ∎

*Smallness* for soundness: the fibre of w at a point is the same expression with the fibres of the places. For a first Ψ this is T-1. So the size lemma applies as before.

## 2. What is lost

An entry could have any w that has a fixed expression at a generic point. Now w has to be written in one of the three forms.

- *Over a groupoid source* I expect no loss: `reviews/universe-families-over-a-groupoid-reading-2026-12-27.md` gives, for a visible expression E at a generic point of a closed groupoid, a family with fibre E. It is read for closed S. For open S I have not checked it.
- *Over a source with arrows* the form (structure) is not available, and neither are fibrewise pullbacks F ×_H G of fixed families. For X full in ⋆ nothing is lost: a family over S whose fibres are in X at each point of Core(S) is classified by one map S → X, by fullness. For a carrier that is not full, values such as El_x × El_x over a directed X need another entry in the list. ∫_F G covers products: it is (total) with G the pullback of El. I know of no example on the list that is lost.
- *Gluing by descent* is left out. A value over a glued source S = B ⊔_A C can be given as two operations and a cell over a cell.

## 3. What it removes

- The part s.E, e in the declaration.
- The last test at a generic point in the design (§6, item 1 of `structures-over-the-sort.md`).
- A computed type: no type is written by a program that reads an expression, which is the principle by which (nat) is a rule on the sheet.

## 4. Open

| | Owner |
|---|---|
| A reading of the last case in the proof of the Proposition (Z′) | "Check kernel derivations and decidability" |
