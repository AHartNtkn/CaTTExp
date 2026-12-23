# Is (nat) true along a directed cell between morphisms?

*2026-12-23, ledger S111, at the coordinator's request. By hand, argument level. Checked in `reviews/naturality-along-directed-cells-check-2026-12-23.md` (§§1–4) and `reviews/naturality-along-directed-cells-3-4-second-reading-2026-12-23.md` (§§5, 5a). The directions of the fillers in §§4 and 5 were corrected after these readings. Background: `ad-hoc-primitives.md` §2.3, `kernel-combination-attack.md` §3. f ; g is f first, I = ⟦D¹⟧.*

## 0. Outcome

1. **S(X) = X ⊗ A is not a counterexample.** For it the statement cannot be written, since S(k) does not exist (§1).
2. **Where the statement can be written, it is derived in every bounded dimension.** If S and T are right-strong and, for some n, every cell of T(B) of dimension greater than n is invertible, then c[σ] ; T(k) ≡ S(k) ; c[τ] follows from (nat) along morphisms (§§3–5). So no counterexample exists in an (∞,n)-category for finite n. If c is built through right-strong expressions only, no bound is needed (§5a).
3. **With no bound on dimension it is open.** What is always derived is a pair of cells, one in each direction, with one of the two composites ≡ 1, and the same again in each dimension for the other composite (§5). Neither coinduction nor (cells) closes the gap, and §6 names the step that fails.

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
- c\[P](1_x) ≡ 1 and c[P](const k) ≡ const(L), by (nat) along the morphism const : τ → P.
```
c[P](K₁)   has   f = 1,  g = R,  (p, q) = (1, L),     filler   β : L ⇒ R
c[P](K₂)   has   f = R,  g = 1,  (p, q) = (L, 1),     filler   α : R ⇒ L
```
c\[P](K₁) ; c\[P](K₂) ≡ c[P](const k) ≡ const(L), whose filler is the unit. The filler of the composite is β ; α. So

> **Proposition 1.** There are cells α : R ⇒ L and β : L ⇒ R with **β ; α ≡ 1**.

*If the 2-cells of T(B) are invertible, this gives R ≡ L.* That is the case of (∞,1)-categories.

## 4. The other composite

Write PP for the pointwise structure on [I, [I, B]], and use Proposition 1 for the structure P in place of τ. It gives α and β between c[PP] and c[P] applied to arrows of [I, B], for the arrows K₁ and K₂. The maps I ⊗ I → I give morphisms P → PP. So by (nat) c\[PP](K₁) and c\[PP](K₂) are the squares made from R in the same way as K₁ and K₂ are made from k. Their fillers are units.

*The direction of the fillers.* An m-cell of [I, T(B)] is a map out of Dᵐ ⊗ I. It consists of m-cells at the ends p and q, and a cell of dimension m + 1 between two composites, each made of one of these and the filler of its source or its target. By the boundary of a Gray tensor these are
```
m odd :    (filler of the source ; the cell at q)   →   (the cell at p ; filler of the target)
m even :   (filler of the source ; the cell at p)   →   (the cell at q ; filler of the target)
```
m = 1 is the square of §3. For the 2-cells here:
- α at K₁ goes from the square with filler 1_R to the one with filler β. Its cells at p and q are 1 and α. So its 3-cell is **1_R ⇛ α ; β**.
- β at K₂ goes from the square with filler α to the one with filler 1_R. Its cells at p and q are β and 1. So its 3-cell is **α ; β ⇛ 1_R**.

The cells at the other end are α or β at an identity arrow, and these are ≡ 1 by (nat) along const.

> **Proposition 2.** There are 3-cells between α ; β and 1_R in both directions. If the 3-cells of T(B) are invertible, then α is invertible by (eqv), and R ≡ L.

## 5. Every finite dimension

*Read by "Get the groupoid core by comprehension" (`reviews/naturality-along-directed-cells-3-4-second-reading-2026-12-23.md`) in an earlier form, which took the direction of the fillers to be the same for every m. With the directions of §4 the orientation that this reading asked to track (N-1) comes out by itself: every pₙ₊₁ goes from 1 and every qₙ₊₁ goes to 1.*

**Stages.** Put p₁ := α and q₁ := β. *Stage n* consists of two cells pₙ and qₙ of dimension n + 1, for every structure and stable under morphisms, and zₙ := pₙ ; qₙ, such that
- (a) qₙ ; pₙ ≡ 1. For n ≥ 2 the cells are pₙ : 1 → zₙ₋₁ and qₙ : zₙ₋₁ → 1, so zₙ : 1 → 1;
- (b) for the structure P, the filler of pₙ is a unit at one of K₁, K₂, and that of qₙ at the other. For n odd, pₙ has its unit at K₂ and qₙ at K₁. For n even it is the other way round.

*Stage 1.* (a) is Proposition 1. For (b), α for P at K₂ is c on k(max(s′, max(s, t))), where s′ is the direction in which S acts. So by (nat) along max* : P → PP it is the square of α pulled back along s′ ⊗ (s ⊗ t) ↦ s′ ⊗ max(s, t). It comes from a shape of dimension 2, so its 3-cell is a unit. For β at K₁ it is the same with min.

**The round.** Let pₙ₊₁ be the filler of pₙ for P at the one of K₁, K₂ where it is not a unit, and qₙ₊₁ that of qₙ.

1. *Type, for n odd.* pₙ is taken at K₁, whose ends are (1_x, k), so its cells at p and q are 1 and pₙ. qₙ is taken at K₂, whose ends are (k, 1_y), so its cells are qₙ and 1. The cells pₙ, qₙ have even dimension n + 1. For n ≥ 3 the filler of 1 is a unit, and that of zₙ₋₁ = pₙ₋₁ ; qₙ₋₁ is the one of its two factors that is not a unit. By (b) that is qₙ at K₁ and pₙ at K₂. So
```
pₙ₊₁ :  1  →  pₙ ; qₙ              source 1, target zₙ₋₁ with filler qₙ, cell at q
qₙ₊₁ :  pₙ ; qₙ  →  1              source zₙ₋₁ with filler pₙ, target 1, cell at p
```
   For n = 1 the source and target are R and L in place of 1 and zₙ₋₁, and this is §4.
   *For n even* pₙ is taken at K₂ and qₙ at K₁. The dimension n + 1 is odd, so the filler of the source now goes with the cell at q and the filler of the target with the cell at p. At K₂ the filler of zₙ₋₁ is qₙ, and pₙ is at p. At K₁ the filler of zₙ₋₁ is pₙ, and qₙ is at q. So the types are the same.
2. *Two equations.* pₙ respects the composite K₁ ; K₂ ≡ const(k). At const(k) its filler is a unit, by (nat) along const, and at one of K₁, K₂ too, by (b). What is left is pₙ₊₁ whiskered with pₙ after it, from pₙ to pₙ ; qₙ ; pₙ. For qₙ it is qₙ₊₁ with qₙ before it, from qₙ ; pₙ ; qₙ to qₙ. So, up to qₙ ; pₙ ≡ 1,
```
pₙ₊₁ · pₙ ≡ 1,   qₙ · qₙ₊₁ ≡ 1,        hence   pₙ₊₁ · zₙ ≡ 1   and   zₙ · qₙ₊₁ ≡ 1
```
   since zₙ begins with pₙ and ends with qₙ.
3. *(a).* Place pₙ₊₁ and qₙ₊₁ side by side. Interchange is a coherence of type ≡, and gives qₙ₊₁ ; pₙ₊₁ ≡ (pₙ₊₁ · zₙ) ; (zₙ · qₙ₊₁) ≡ 1.
4. *(b).* Let pₙ₊₁ be made at K₁. It is c on a map of cubes whose last step is min with a new variable t. For P at K₁ there is one more step, min(min(–, t), t′) = min(–, min(t, t′)). So by (nat) along min* it is pulled back from the cube of pₙ₊₁, and its filler is a unit. The other cases are the same, with max for K₂. ∎

> **Proposition 3.** With no bound on dimension, L is a retract of R by α and β, and for every n ≥ 1 the cell zₙ is a retract of 1.

> **Theorem 6.** Let S and T be right-strong, and let every cell of T(B) of dimension greater than n be invertible, for some n ≥ 1. Then R ≡ L, and so (nat) holds along directed cells between morphisms.

*Proof.* Cells between maps S([I, B]) → T(B) are maps into T(B) with one more input Dᵏ. So such a k-cell with k > n is invertible, because T(B) has the datum Inv for its universal k-cell. Go up to stage n. Its cells have dimension n + 1, so they are invertible. If n = 1, then α is invertible. If n ≥ 2, then pₙ : 1 → zₙ₋₁ is invertible, so zₙ₋₁ ≡ 1. With qₙ₋₁ ; pₙ₋₁ ≡ 1 the cell pₙ₋₁ is invertible by (eqv). Go down in this way to p₁ = α : R ⇒ L. ∎

The proof is one term for each n. It does not give a term without a bound.

## 5a. Terms built through right-strong expressions

> **Proposition 7.** Let c be built so that every expression that it passes through between S and T is right-strong, both as a source and as a target. Then R ≡ L, with no bound on dimension.

*Proof.* By induction on c.
- *An entry d of Δ.* The operation of P at d is defined as the strength of S followed by d[τ]. That is L.
- *A composite or a coherence.* Both sides are computed factor by factor. For L this is naturality of the strength.
- *A map out of a first structure μΔ′(X).* Its strength is defined by (lift). R and L are both morphisms of Δ′-structures out of μΔ′([I, B]), by the induction hypothesis for the terms in the structure. So they agree by (unit).
- *A map into a last structure ∀Δ′(X),* a limit included. Let the sources of Δ′ be right-strong. Then the strength of ∀Δ′(X) is defined by (lift) for the last structure. R and L agree after the entries of ∀Δ′, by the induction hypothesis, so they agree by (unit). ∎

So the statement holds in every dimension for ordinary constructions, such as sums and products of lists. A term that is still open has the form S → U → T with U not right-strong, for example U = X ⊗ A.

## 6. No bound on dimension: the step that fails

Each round reduces "this cell is invertible" to the same question about cells one dimension higher. With a bound the rounds stop (Theorem 6). Without a bound there are three ways one might finish.

- **Induction on ℕ.** The claim in dimension n follows from the claim in dimension n + 1. This is the wrong direction, and there is no first case.
- **(cells).** To use it, turn "α is invertible" into "the map g ↦ α ; g from arrows out of L to arrows out of R is invertible". (cells) asks that this map be invertible on cells of every dimension, up to ≡. Already in the lowest dimension it asks that every g : R → z be ≡ α ; h for some h. At g := 1_R such an h gives α a right inverse up to ≡. With β ; α ≡ 1 this makes h ≡ β, so e ≡ 1. That is the claim itself. (cells) collects facts about ≡ in each dimension, and here no dimension supplies the first one.
- **Coinduction.** The rounds of §5 give an infinite tower: α with an inverse up to 3-cells, those with inverses up to 4-cells, and so on. **The step that fails is from such a tower to a cell of type ≡.** (eqv) takes inverses whose equations are already of type ≡, so a term uses it finitely often. No rule turns an infinite tower into ≡. In the inductive model, over which canonicity is proved, the step is false in general: the free cell with an infinite tower of inverses is not invertible there (`canonicity-new-kernel-assembled.md` §5.3).

So this method cannot give the unbounded statement in the present kernel, though every round succeeds. That is not a proof that the statement is false or underivable. Two things remain possible.
- *A direct proof* that does not go through one-sided inverses.
- *A proof for each term c*, by recursion on c. It works when every step of c passes through right-strong expressions (Proposition 7). It says nothing when c passes through one that is not, such as Core(X) or X ⊗ A.

I do not suggest a rule for towers. Nothing on the list of wanted results needs this statement.
