# The truncations ‖A‖ₙ, n ≤ 0, are truncated

*Thread "Build truncation and groupoid closure constructions", 2026-12-30, ledger S94 and S74. Every step is a checked term in `checker/vignettes/186-truncations-of-an-object.ktt`. The Rocq checker accepts 439 of the 441 items. It gave no answer in 60 seconds on the other two, which are lists of sets, and accepts them with a limit of 300 seconds. Parts 1 to 5 are independently reviewed (`reviews/vignette186-truncations-2026-12-30.md`). Part 6, uniqueness, answers that review's open question and is not reviewed yet.*

This is (T-trunc) of spec §9.1 at n ≤ 0: a first structure whose signature gives its carrier the datum has the datum. The datum is not taken from a filler that the kernel assumes. It is built from the entries of the signature.

**The entries.** The sheet's datum of `trunc 0` at X is s : P₂(X) → X with s ; δ₀ ≡ 1. The second part is a cell between maps into a limit, which a first signature reads as one entry for each leg and each cell. The vignette uses two simpler entries. Let x, y be the ends of the universal parallel pair f, g : y → x over P₂(X).
```
‖A‖₀   :=  μ(X ;  i : A → X ;  c : y ≡ x ;  m : f ≡ g)
‖A‖₋₁  :=  μ(X ;  i : A → X ;  c : a ≡ b)                     a, b : X × X → X the projections
‖A‖₋₂  :=  μ(X ;  i : A → X ;  s : ⊤ → X ;  e : ! ; s ≡ 1)     the sheet's datum itself
```

> **Lemma.** An object L with cells c and m has the datum of `trunc 0`, and an object with the datum has c and m. The same at n = −1 with the one cell c.

*Proof (parts 1, 2 and 4).* By m, any two parallel arrows of L are equal: they are the image of f and g under the map to P₂(L) that they give (`gpar`). So a map into P₂(L) is determined by its two ends: the two components at the arrows are cells between parallel arrows (`gPu`, `gPe`). Put s := x. The maps s ; δ₀ and 1 have the first end x in common, and their second ends x and y agree by c. So s ; δ₀ ≡ 1 (`gd`). Conversely, in an object with the datum parallel arrows are equal and the ends of an arrow are equal (`parA`, `eqD` of vignette 185). At n = −1 the same proof has no arrows in it. For the converse, for a leg j the cell s ; δ₋₁ ; j ≡ j gives s ≡ j, so a ≡ s ≡ b. ∎

**What follows.** ‖A‖ₙ has the datum of `trunc n` for n = 0, −1, −2, for every A, and a map A → C into an object with the datum gives a map ‖A‖ₙ → C (`trec`, `t1rec`, `t2rec`). The checker finds the data by the registration of vignettes 184 and 185, also inside other objects, such as List(‖A‖₀).

**Uniqueness (part 6).** Two maps h, h′ : ‖A‖₀ → C into an object with the datum are equal if i ; h ≡ i ; h′ (`tuni`), and i ; [g] ≡ g (`tbeta`). So maps ‖A‖₀ → C are maps A → C, up to ≡. The rule (unit) asks that h preserves the entries c and m. That holds for every h, since cells of type ≡ in C are unique:
- *Two cells d, d′ : x ≡ y of an object L with c and m are equal* (`uip`), and *two cells of type ≡ between the same arrows are equal* (`uia`). This is Hedberg's argument. For arrows r, r₂ : x → y let P(r, r₂) : r ≡ r₂ be the cell that m gives. By contraction every e : r ≡ r₂ is P(r, r)⁻¹ · P(r, r₂), which does not depend on e. For points use the cell x ≡ y that c gives for the arrow |d|, and that |d| ≡ |d′|.

So the entries c and m are a property of X, like s and ε, and each pair gives the other. Two maps into a proposition are always equal (`puni`).

**The general statement.** The lemma is about any object L. So every first signature that has the entries c and m gives a set, whatever its other entries are: quotient sets, for example. That is (O-init) at n = 0.

**What is open.**
- n ≥ 1. There P₃(X) is a limit with 2-cells. The lemma should be the same one level up.

The owner is this thread (S94).
