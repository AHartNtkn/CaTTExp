# Fixed families by their form: an operation gives its value once

*2026-12-28, ledger S139. Thread "Design a universe of ω-categories". Argument level, **read** by "Check kernel derivations and decidability" (`reviews/fixed-families-by-their-form-check-2026-12-28.md`): it holds, with F-1 to F-3, which are written in. For the case of F-1 it cites `first-structures-restrict-over-groupoids.md`, which is read and holds. A proposed simplification of `structures-over-the-sort.md` §1. Reason: in the present text an operation d over w carries its value twice, as the family w and as an expression E at a generic point of the source, with a cell e : E ≡ w_s. That is the least clean part of the typing rules.*

## 0. The change

> **The check reads w itself.** An entry is d : S⃗ → X over w, with w *fixed*. There is no E and no e.

Let S := S₁ ⊗ … ⊗ Sₙ, and let X be the outer carrier over ⋆. **w : (S⃗ ▸ ⋆) is fixed** if it has one of three forms:

```
(leaf)       t ; G              t a term out of S⃗,  G a family over Γ, or El
(total)      ∫_F G              F fixed over S,  G fixed over ∫F.   The family ∫G → ∫F → S
(structure)  U_Y(Ψ) → S         S a core,  Ψ a first or last signature over S with carrier Y,
                                whose places hold totals of fixed families over S
```
In (structure) the carrier Y has a map to S. For a first Ψ this is a carrier over S, and for a last Ψ it is an entry s : Y → S. Every other entry lies over S: its sources are fibre products over S. X and S do not occur in Ψ in any other way. *[2026-12-28, S157: "lies over S" has to be read as the proof below uses it. Every entry is a map over S, and every cell lies over its identity. Fibre products as sources are not enough (`structures-over-a-base.md` §4a, `reviews/core-base-fibrewise-soundness-reading-2026-12-28.md`).]*

- *S a core* means Core(Z), ⊤, or a fibre product of cores over Γ. This is a syntactic test (F-2). "S is a groupoid" would be a property to prove.
- *Family.* U_Y(Ψ) → S is a family without further data, since every map into a groupoid is one: arrows of S are invertible, so the lift of an arrow is e itself, moved along a cell of type ≡.
- *Full.* For a carrier over S and ⋆, "full in ⋆" is read over S: the source of d is made from Y ×_S Y (R-3). Over a groupoid this loses nothing, since every arrow of Y is a vertical one moved along a cell of type ≡.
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

> **Proposition.** Every fixed w is preserved, and not only along morphisms: along every map h : X → Y with a cell El ≡ h ; F that preserves the entries which w mentions.

*Proof.* By induction on the depth of first structures over ⋆ that are nested in w, and for a given depth by recursion on the form. The general maps are needed in the proof of the Theorem cited below, for values of smaller depth (R-2 of `reviews/first-structures-restrict-over-groupoids-check-2026-12-28.md`).
- *(leaf)* For G over Γ, the terms t of the two sides are joined by (nat) at an object over Γ. For El: t ; El ≡ t ; h ; F, and t ; h ≡ k ; t′ by (nat) at the target X. This uses only the entries that occur in t.
- *(total)* Totals commute with pullback, and k lifts to ∫F → ∫F′, which is a pullback square by the case for F.
- *(structure), last.* A map W → k\*Y′ over S is a map W → Y′ over S′, so it is a structure on W over S′. An entry with source P′ ×_{S′} W is the same as one with source k\*P′ ×_S W, and k\*P′ ≡ P by the recursion. So k\*Y′ has the universal property of Y.
- *(structure), first, Y over S only.* S and S′ are groupoids, so k\* has a right adjoint k_\* on objects over S. It lifts to structures, since every entry lies over S and first structures are closed under limits. So k\* preserves first structures.
- *(structure), first, Y over S and ⋆,* as for `next`. Here k_\*Z is not a structure: at an entry over ℕ its only candidate for El is a power of ℕ (F-1). The statement is the Theorem of `first-structures-restrict-over-groupoids.md`, proved from the rules. *The idea:* pair a section of Z with a point y of Y′ that has the same value, and take El from y. This thread and "Check canonicity of the closure rule" found that proof separately. ∎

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

Nothing. The text is in the schema and in the sheet text.
