# Is (nat) true along a directed cell between morphisms?

*2026-12-23, ledger S111, at the coordinator's request. By hand, argument level, unread. Background: `ad-hoc-primitives.md` §2.3, `kernel-combination-attack.md` §3. f ; g is f first, I = ⟦D¹⟧.*

## 0. Outcome

1. **S(X) = X ⊗ A is not a counterexample.** For it the statement cannot be written, since S(k) does not exist (§1).
2. **Where the statement can be written, it is derived up to dimension 2.** If S and T are right-strong and every cell of T(B) of dimension 3 or more is invertible, then c[σ] ; T(k) ≡ S(k) ; c[τ] follows from (nat) along morphisms (§§3, 4). So no counterexample exists in an (∞,1)- or (∞,2)-category.
3. **With no bound on dimension it is open.** What is always derived is a pair of cells, one in each direction, with one of the two composites ≡ 1.

No rule needs changing. Nothing on the list of wanted results uses the statement.

## 1. The source X ⊗ A

Take the signature with a carrier X only, and c := 1 : X ⊗ A → X ⊗ A. Take the two points of B := I as morphisms h, h′ from ⊤, and k the arrow between them. Then S(k) would be a cell from 0 ⊗ A to 1 ⊗ A, that is a map A ⊗ I → I ⊗ A with these ends. At A = I it would exchange the factors of I ⊗ I. There is no such map, because it would reverse the 2-cell of the square (`kernel-combination-attack.md` §3).

So the statement fails to have a type here, and it is not false. If A is a groupoid, X ⊗ A is X × A, which is right-strong and falls under §2.

## 2. The statement

- Σ satisfies (PW), so a structure τ on B gives the pointwise structure [D, τ] on [D, B], for D a disk or a tensor of disks, and maps of shapes D′ → D give morphisms [D, τ] → [D′, τ]. Write P := [I, τ].
- S is right-strong: it has maps S(Y) ⊗ D → S(Y ⊗ D), natural in Y and D. So S acts on directed cells between maps, and respects their composites. T preserves the cotensors [D, –].
- By (nat) along k̂ : σ → P it is enough to have the statement at P, for the universal arrow ev₀ → ev₁. There it compares two arrows of maps S([I, B]) → T(B), with the same ends:
```
R  :=  c[P], read as an arrow by T([I, B]) = [I, T(B)]
L  :=  S(ev₀ → ev₁) ; c[τ]
```
The ends agree by (nat) along the morphisms ev₀, ev₁ : P → τ. **Wanted: R ≡ L.**

Think of a generic arrow k : x → y of B. Then L is c applied to the arrow k, and R is c applied to the point k of [I, B].

## 3. Cells both ways

An arrow of [I, Z] from f to g is a square: arrows p, q at the two ends and a filler f ; q ⇒ p ; g. The two maps I ⊗ I → I that take the minimum and the maximum give two arrows of [I, B],
```
K₁ : 1_x → k,   with ends (1_x, k)          K₂ : k → 1_y,   with ends (k, 1_y)
```
Both have degenerate fillers, and K₁ ; K₂ ≡ const(k) : 1_x → 1_y.

Apply c[P] to them.
- The ends of the results are c applied to the ends, by (nat) along ev₀ and ev₁: 1 or L.
- c[P](1_x) ≡ 1 and c[P](const k) ≡ const(L), by (nat) along the morphism const : τ → P.
```
c[P](K₁)   has   f = 1,  g = R,  (p, q) = (1, L),     filler   β : L ⇒ R
c[P](K₂)   has   f = R,  g = 1,  (p, q) = (L, 1),     filler   α : R ⇒ L
```
c[P](K₁) ; c[P](K₂) ≡ c[P](const k) ≡ const(L), whose filler is the unit. The filler of the composite is β ; α. So

> **Proposition 1.** There are cells α : R ⇒ L and β : L ⇒ R with **β ; α ≡ 1**.

*If the 2-cells of T(B) are invertible, this gives R ≡ L.* That is the case of (∞,1)-categories.

## 4. The other composite

Write PP for the pointwise structure on [I, [I, B]], and use Proposition 1 for the structure P in place of τ. It gives α and β between c[PP] and c[P] applied to arrows of [I, B], for the arrows K₁ and K₂. The maps I ⊗ I → I give morphisms P → PP. So by (nat) c[PP](K₁) and c[PP](K₂) are the squares made from R in the same way as K₁ and K₂ are made from k. Their fillers are units.

A 2-cell between two arrows of [I, T(B)] consists of 2-cells at the two ends and a 3-cell that relates the fillers. The direction of the 3-cell is fixed, say from (the cell at q, then the second filler) to (the first filler, then the cell at p).
- α at K₁ goes from the square with filler 1_R to the one with filler β. Its cells at p and q are 1 and α. So its 3-cell is **α ; β ⇛ 1_R**.
- β at K₂ goes from the square with filler α to the one with filler 1_R. Its cells at p and q are β and 1. So its 3-cell is **1_R ⇛ α ; β**.

> **Proposition 2.** There are 3-cells between α ; β and 1_R in both directions. If the 3-cells of T(B) are invertible, then α is invertible by (eqv), and R ≡ L.

## 5. What is left

In general the same question returns one dimension higher: are the two 3-cells of §4 inverse to each other? I expect that n − 1 rounds prove the statement when all cells above dimension n are invertible. I have written only n = 1 and n = 2. Without a bound the rounds do not end, so this method gives no term.

A counterexample, if there is one, has cells that are not invertible in every dimension. Each round pairs a cell with a one-sided inverse, so it would look like an infinite tower of retractions that never closes.
