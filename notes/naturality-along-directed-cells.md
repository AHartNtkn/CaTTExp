# Is (nat) true along a directed cell between morphisms?

*2026-12-23, ledger S111, at the coordinator's request. By hand, argument level. §§1–5 are checked (`reviews/naturality-along-directed-cells-check-2026-12-23.md`). Background: `ad-hoc-primitives.md` §2.3, `kernel-combination-attack.md` §3. f ; g is f first, I = ⟦D¹⟧.*

## 0. Outcome

1. **S(X) = X ⊗ A is not a counterexample.** For it the statement cannot be written, since S(k) does not exist (§1).
2. **Where the statement can be written, it is derived in every bounded dimension.** If S and T are right-strong and, for some n, every cell of T(B) of dimension greater than n is invertible, then c[σ] ; T(k) ≡ S(k) ; c[τ] follows from (nat) along morphisms (§§3–5 for n ≤ 3; every n: `reviews/naturality-along-directed-cells-check-2026-12-23.md` §3, unread). So no counterexample exists in an (∞,n)-category for finite n. If c is built through right-strong expressions only, no bound is needed (§4 there, unread).
3. **With no bound on dimension it is open.** What is always derived is a pair of cells, one in each direction, with one of the two composites ≡ 1. Neither coinduction nor (cells) closes the gap, and §6 names the step that fails.

No rule needs changing. Nothing on the list of wanted results uses the statement.

## 1. The source X ⊗ A

Take the signature with a carrier X only, and c := 1 : X ⊗ A → X ⊗ A. Take the two points of B := I as morphisms h, h′ from ⊤, and k the arrow between them. Then S(k) would be a cell from 0 ⊗ A to 1 ⊗ A, that is a map A ⊗ I → I ⊗ A with these ends. At A = I it would exchange the factors of I ⊗ I. There is no such map, because it would reverse the 2-cell of the square (`kernel-combination-attack.md` §3).

So the statement fails to have a type here, and it is not false. If A is a groupoid, X ⊗ A is X × A, which is right-strong and falls under §2.

## 2. The statement

- Σ satisfies (PW), so a structure τ on B gives the pointwise structure [D, τ] on [D, B], for D a disk or a tensor of disks, and maps of shapes D′ → D give morphisms [D, τ] → [D′, τ]. Write P := [I, τ].
- S is right-strong: it has maps S(Y) ⊗ D → S(Y ⊗ D), natural in Y and D, for every shape D. At D = ⊤ the map is the identity, and at D ⊗ D′ it is the one for D followed by the one for D′. All cases of (PW) satisfy this. So S acts on directed cells between maps, and respects their composites. T preserves the cotensors [D, –].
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

## 5. One dimension more

*Added the same day.* Write e := α ; β, and call the 3-cells of §4 Ω₁ : e ⇛ 1_R and Ω₂ : 1_R ⇛ e.

**Two exact equations.** α and β are cells between maps out of [I, B], so they respect the composite K₁ ; K₂ ≡ const(k). For the structure P their 3-cells there are the ones of §4:

| | at K₁ | at K₂ | pasted | at const(k), by (nat) along const |
|---|---|---|---|---|
| α | Ω₁ | unit | Ω₁ · α | unit |
| β | unit | Ω₂ | β · Ω₂ | unit |

The two units are there because α for P at K₂ is c on k(max(s′, max(s, t))), so by (nat) along max* its 3-cell comes from a shape of dimension 2. For β at K₁ it is the same with min.

So **Ω₁ · α ≡ 1 and β · Ω₂ ≡ 1**, up to β ; α ≡ 1. Hence Ω₁ · e ≡ 1 and e · Ω₂ ≡ 1.

**Ω₁ ; Ω₂.** Place Ω₁ and Ω₂ side by side, on e ; 1_R. Interchange is a coherence of type ≡ between the two orders. One order is Ω₁ ; Ω₂. The other is (e · Ω₂) ; (Ω₁ · e) ≡ 1. So Ω₁ ; Ω₂ ≡ 1, with no bound, and e is a retract of 1_R.

**Ω₂ ; Ω₁.** Take Ω₂ for the structure P at K₁. It goes from the unit to e, its values at p and q are 1 and Ω₂, and the 3-cell in e at K₁ is Ω₁. So its 4-cell is between Ω₂ ; Ω₁ and 1.

> **Proposition 3.** If the 4-cells of T(B) are invertible, then Ω₁ is invertible by (eqv). So e ≡ 1, α is invertible, and R ≡ L.

## 6. No bound on dimension: the step that fails

Each round reduces "this cell is invertible" to the same question about cells one dimension higher. With a bound the rounds stop. They can be written uniformly, for every fixed n (`reviews/naturality-along-directed-cells-check-2026-12-23.md` §3). Without a bound there are three ways one might finish.

- **Induction on ℕ.** The claim in dimension n follows from the claim in dimension n + 1. This is the wrong direction, and there is no first case.
- **(cells).** To use it, turn "α is invertible" into "the map g ↦ α ; g from arrows out of L to arrows out of R is invertible". (cells) asks that this map be invertible on cells of every dimension, up to ≡. Already in the lowest dimension it asks that every g : R → z be ≡ α ; h for some h. At g := 1_R such an h gives α a right inverse up to ≡. With β ; α ≡ 1 this makes h ≡ β, so e ≡ 1. That is the claim itself. (cells) collects facts about ≡ in each dimension, and here no dimension supplies the first one.
- **Coinduction.** Suppose the rounds were written uniformly. They would give an infinite tower: α with an inverse up to 3-cells, those with inverses up to 4-cells, and so on. **The step that fails is from such a tower to a cell of type ≡.** (eqv) takes inverses whose equations are already of type ≡, so a term uses it finitely often. No rule turns an infinite tower into ≡. In the inductive model, over which canonicity is proved, the step is false in general: the free cell with an infinite tower of inverses is not invertible there (`canonicity-new-kernel-assembled.md` §5.3).

So this method cannot give the unbounded statement in the present kernel, even if every round succeeds. That is not a proof that the statement is false or underivable. Two things remain possible.
- *A direct proof* that does not go through one-sided inverses.
- *A proof for each term c*, by recursion on c. It works when every step of c passes through right-strong expressions. It says nothing when c passes through one that is not, such as Core(X) or X ⊗ A.

I do not suggest a rule for towers. Nothing on the list of wanted results needs this statement.
