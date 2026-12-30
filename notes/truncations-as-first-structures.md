# The truncations ‖A‖ₙ, n ≤ 1, are truncated

*Thread "Build truncation and groupoid closure constructions", 2026-12-30, ledger S94 and S74. Every step is a checked term in `checker/vignettes/186-truncations-of-an-object.ktt`. The Rocq checker accepts 439 of the 441 items. It gave no answer in 60 seconds on the other two, which are lists of sets, and accepts them with a limit of 300 seconds. Parts 1 to 5 are independently reviewed (`reviews/vignette186-truncations-2026-12-30.md`). Part 6, uniqueness, is reviewed too (`reviews/pr4605-uniqueness-2026-12-30.md`).*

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

## Level 1

*Vignette `187-the-first-truncation.ktt`. Every step is a checked term. The Rocq checker accepts 459 of the 461 items that have to be accepted, and gave no answer in 60 seconds on the other two, which are about lists of sets. The reviewer got an answer on all with a limit of 300 seconds. Independently reviewed (`reviews/pr4607-op-free-level1-2026-12-30.md`).*

At n = 1 the lemma is the same one level up. Let P₃(L) be the last object of parallel pairs a, b : f → g of 2-cells between arrows f, g : x → y. The entries are
```
‖A‖₁  :=  μ(X ;  i : A → X ;  c : f ≡ g ;  m : a ≡ b)
```
and δ₁ : [⟦D¹⟧, L] → P₃(L) sends an arrow f to (1_f, 1_f).

> **Lemma.** L has s : P₃(L) → [⟦D¹⟧, L] with s ; δ₁ ≡ 1 iff it has c and m.

*Proof.* By m, parallel 2-cells of L are equal (`gpar2`). For this one needs that the 2-cell part of a morphism between structures is conjugation by its arrow parts (`kAc`). So a map into P₃(L) is determined by its two ends and its two arrows (`P3u`). Put s := (x, y, f). Then s ; δ₁ and 1 have the same ends and the same first arrow, and their second arrows f and g agree by c (`gdP`). Conversely, δ₁ makes f and g equal and a and b equal, so s ; δ₁ ≡ 1 gives c and m (`dc1`, `dm1`). ∎

So ‖A‖₁ has the datum, and a map from A into an object with the datum extends to ‖A‖₁. Arrows of ‖A‖₁ stay directed.

*A step that the rules forbid.* The first version of `gpar2` used a coherence whose type mentions a cell given by (con). The sheet's rule (§2, operation-free) excludes that at every depth. Rocq refused it and the native checker did not: it skipped the arguments of a coherence of type ≡, which have no part in the value. The step is rewritten without (con). The review found two more places where the native checker missed an operation: a type ≡ between objects, and the type of a contracted entry. It now looks at the whole context and type before it contracts them (`op_free_head` in `check.rs`), and no other item of the vignettes changes verdict.

**What is open.**
- For limits at n = 1, the entries that the next section names under *Left*; uniqueness of maps out of ‖A‖₁, and n ≥ 2.
- The checker reads `Trunc(C, 1)` since 2026-12-30, with the P₃, C₁C and δ₁ of vignette 187 (`checker-lim-mu-retirement.md`, "Status (slice 4, and the end of `Mu`)"). The data of ‖A‖₁ (187) and of lists (201) and the step from `trunc 0` to `trunc 1` (199) are registered with `trunc-datum`, so the checker finds `Trunc(C, 1)` for these and for limits of sets (vignette 41).

The owner is this thread (S94).

## Limits at level 1

**Products** (*vignette `188-products-at-level-1.ktt`, every step a checked term; the Rocq checker accepts 450 items and refuses the one that has to fail, and gave no answer in 60 seconds on the same two about lists of sets. Independently reviewed, `reviews/pr4612-products-level1-2026-12-30.md`*). If A and E have c and m, so has A × E, and with it the datum of `trunc 1` (`dP`).

*Proof.* For an object V let B₂(V) be the free pair of parallel 2-cells a, b : y → z between maps out of V, and let be : B₂(V) → B₂(V) send b to a and the other entries to themselves.
1. If X has m, then be ; h ≡ h for every h : B₂(V) → X (`bn`). A map out of B₂(V) is given by its entries, and by m the entries at a and b add nothing (`bu`).
2. Two parallel 2-cells α, β of any X name a map h : B₂(V) → X. If be ; h ≡ h, then α ≡ β (`eq2`). The 2-cells a and b agree after be, and α and β are recovered from h because the 2-cell part of a morphism out of B₂(V) is conjugation by its arrow parts (`a3`, dual to `kAc`).
3. A map into A × E is determined by its two legs, so by 1 at both legs be ; h ≡ h for h : B₂(V) → A × E. By 2 the product has m (`mP`).
4. A 2-cell r : f → g of A × E has two legs. By c they give f ≡ g in A and in E, and two arrows into a product with equal legs are equal (`eqC` of vignette 185). So the product has c (`cP`). ∎

**Diagrams with arrows** [argued; partly checked, see below; read in the same review, which found no error and three points to cover, listed at the end]. Steps 1 and 2 hold for any X. Step 3 needs that the cells be ; h ≡ h of two legs fit with an arrow of the diagram between them.
- A limit with one more entry r : u → v, for u, v : L → B, is the object of points h of L with an arrow h ; u → h ; v. So a diagram is built from products by such steps, and it is enough to treat one of them.
- That step reduces to two statements: the cells be ; h ≡ h are natural in X, and the object of arrows [⟦D¹⟧, B] has c and m if B has.
- *The object of arrows.* An arrow f into it is a square: two arrows of B, and a 2-cell between two composites. A 2-cell f → g gives a 2-cell at each end, so by c the two arrows of f and g are equal, and by m the 2-cells are. That is c. Two parallel 2-cells into it agree at both ends by m, and what is left is a 3-cell of B between given ends. So m needs that parallel 3-cells of B are equal.
- *3-cells of B.* The free 3-cell is ⟦D¹⟧ ⊗ ⟦D²⟧ with ⟦D¹⟧ ⊗ ∂⟦D²⟧ collapsed to ∂⟦D²⟧. So a 3-cell over V is a 2-cell over V ⊗ ⟦D¹⟧ whose boundary is constant along ⟦D¹⟧, and two such 2-cells with the same boundary are equal by m at V ⊗ ⟦D¹⟧.

*Checked so far* (vignette `190-arrows-over-the-free-arrow.ktt`; independently reviewed, `reviews/pr4614-arrows-over-free-arrow-2026-12-30.md`). Let B have c and m, let I := ⟦D¹⟧, and let s, t : (V, I ▸ B).
- Two arrows s → t in the gap before I with the same values at the two ends of I are equal (`sqE`): by (arrow) at j = 1 such an arrow is given by its ends and a square, and by m the squares are equal.
- Two cells of type ≡ between the same two arrows of B are equal (`hdu`), and so are two cells s ≡ t with the same ends (`KU`).
- Two arrows c, c′ : s → t in the gap after I with the same ends are equal (`SQ`). By (arrow) at j = 0, c is a map M out of (V, I, I). At the first I, M is an arrow N between the maps that the ends of c name. N stands before the second I, and its ends are s[i] and t[i], moved. So by `sqE` the two N's are equal. The cells that move M back to s and t agree by `KU`.

*3-cells* (*vignette `191-parallel-3-cells.ktt`; the Rocq checker accepts 546 items and refuses the 4 that have to fail, and gave no answer in 60 seconds on the same two about lists of sets. Independently reviewed, `reviews/pr4616-parallel-3-cells-2026-12-30.md`*). If B has c and m, two parallel 3-cells of B are equal (`gpar3`), and so are two parallel 2-cells in the gap before I between maps (V, I ▸ B) (`gpar2M`). The second is m for the object of arrows. The proof is not the sketch above: it compares no two 2-cells over V ⊗ I, so their boundaries need not be lined up.

*Proof.* Let a, b : f → g be parallel 2-cells over V. By m there is a cell a ≡ b, and any two such cells are equal, since m gives a contraction (`u3`). Let gp : a → b be the 3-cell of this cell. It is enough that r ≡ gp for every r : a → b.
1. By (arrow) at j = 1, 2, 1 and 0, one inside the other, r is a map M out of (V, I, I, I). Let T be the object that represents (V, I). Then M is a map H out of (T, I, I), so a 2-cell X : F → G between arrows of B over T.
2. By c and m at T, X is the 2-cell of a cell F ≡ G. The cylinder of X along the arrow x₀ → x₁ of T is a 3-cell over V. By (con) on F ≡ G it is the 3-cell of a cell of type ≡ (`EE3`).
3. This cylinder is the cube of M, up to moving its ends (`cub`, one coherence).
4. By the cells `dlifti` of the four uses of (arrow), r is the cube of M with its ends moved (`g1` to `g7`). Moving or whiskering a 3-cell that comes from a cell ≡ gives another such 3-cell. So r comes from a cell a ≡ b, and r ≡ gp. ∎

*One more arrow* (*vignettes `192-the-object-of-arrows.ktt`, steps 1 and 2, and `193-one-more-arrow-in-a-limit.ktt`; the Rocq checker accepts all items of 192. Of 193 it accepts all but the last, `dLim`, which runs out of memory at 9 GB. `dLim` is the accepted `dLI` with the accepted `mR` for `mr`. Independently reviewed, `reviews/pr4618-limits-arrow-equation-2026-12-30.md`*). For u, v : L → B let L′ be the last object with a map h : L′ → L and an arrow h ; u → h ; v. If L and B have c and m, so has L′ (`cLI`, `mLI`), and with them the datum of `trunc 1` (`dLim`). The lemmas take the cell m of the object of arrows as an entry `mr`, which `dLim` fills with `mR`: with the term of `mR` in their types they are too large for the Rocq checker.

*Proof.* Let R := B/I be the object of arrows of B, and B₂(V) the free pair of parallel 2-cells, with its two ends b₀, b₁ : V → B₂(V).
1. *Cells of type ≡ over B₂(V).* A cell S ≡ T between maps B₂(V) → A is given by its values at b₀ and b₁, if A has c and m (`KB`). By (con) it is a composite of two cells of the kind `bu`, and these depend on the values at the ends only, by m and by `hdu`. The values of `bu` at the ends are the given ones (`bu0`, `bu1`).
2. *R has c and m.* An arrow into R is given by its value, an arrow before I (`vri1`, which is `ri1` of vignette 128 with the arrow in the other gap). So c is `sqE`. For m, a 2-cell x of R is read as an arrow h₂(x) over (V, I) into R (`h2` of vignette 191). Its value is an arrow over (V, I, I), given by its ends and a 2-cell before I, which is unique by `gpar2M`. So h₂(x) ≡ h₂(y) for parallel x and y, and x is read off h₂(x) (`mRr`).
3. *Arrows over B₂(V).* Two arrows F, G : S → T between maps B₂(V) → B that agree at b₀ and b₁ are equal (`uPB`). F is a map B₂(V) → R. By m of R two such maps are equal if their two arrows are, and those are equal by `sqE`. The cell S ≡ S that this leaves at each end of I is trivial, by 1.
4. *m for L′.* By `eq2` it is enough that be ; k ≡ k for k : B₂(V) → L′. A map into L′ is given by its map into L and its arrow (`LIu`). For the first this is be ; h ≡ h in L (`bn`). For the second it is an equation between two arrows over B₂(V), and they agree at b₀ and b₁, since the cell be ; h ≡ h is the canonical one there (`bnv0`, `bnv1`). So 3 applies.
5. *c for L′.* The same with be₂, which sends y and z to y and both 2-cells to its identity. be₂ ; h ≡ h holds in L by c and m, and be₂ ; k ≡ k gives that the two arrows that k names are equal (`eq1`). ∎

This settles points 1 and 2 below, and point 3 is settled by the proof for 3-cells. The object R is not needed as an assumption: step 2 shows that maps from I into a 1-truncated object form a 1-truncated object.

*An equation* (*vignette `194-an-equation-in-a-limit.ktt`; the Rocq checker accepts all its items. Read in the same review*). The same holds for the object of points h of L with a cell h ; u ≡ h ; v (`ecLI`, `emLI`, `edLI`). The proof is that of points 4 and 5, with point 1 (`KB`) in place of point 3.

*Entries of dimension 2 and above* (*vignette `198-entries-of-dimension-2-and-above.ktt`; the Rocq checker accepts its items, except `dE4`, which has no answer within 60 seconds. No independent review yet*). Let F, G : u → v be arrows between maps L → B, and s, t : F → G. The same holds for the object of points h of L with one of these: a cell h ; F ≡ h ; G (`dE1`), a 2-cell h ; F → h ; G (`dE2`), a cell h ; s ≡ h ; t (`dE3`), a 3-cell h ; s → h ; t (`dE4`).

*Proof.* Such an entry is unique, since B has c and m: cells F ≡ G are equal (`hdu`), and so are parallel 2-cells (`gpar2`), cells s ≡ t (`U3`) and parallel 3-cells (`gpar3`). So two maps into the new object are equal if their maps to L are (`mE1` to `mE4`), and be ; k ≡ k and be₂ ; k ≡ k follow from L. The value of the first cell at b₀ and b₁ is not needed here. ∎

So each entry of a diagram up to dimension 3 keeps the datum of `trunc 1`: a leg, an arrow, a 2-cell or 3-cell, and equations between arrows (of dimension 1 or 2) and between 2-cells. The entries above that are unique for the same reason, if parallel k-cells of B are equal for every k ≥ 4. That should follow from the case k = 3 at the object of arrows of B, which has c and m, again and again. This last step is argued and not written out. An entry of L′ may also stand in an inner gap or have several inputs (`reviews/pr4618-limits-arrow-equation-2026-12-30.md` §3). For those nothing is written yet.

*A whole diagram* (*`checker/src/tlimone.rs`, with the lemmas of vignette `225-limits-of-1-truncated-objects.ktt`; examples in vignette `226-limits-of-n-truncated-objects.ktt`. The Rocq checker accepts 1,465 items of the two files and those that they import, refuses the 8 that have to fail, and has no answer within 20 seconds on 5, four of them the two about lists of sets and ‖A‖₀, counted in both files, and one new, `tlNa`*). Let L be the limit of a diagram whose cells have dimension at most 3, and let every object that a cell of the diagram ends in have a datum of `trunc 1`. Then the checker builds the datum of L. It does not add one entry at a time, but treats all entries at once.

*Proof.* Let P := P₃(L), let k : B₂(P) → L be the map that the generic parallel pair names, and let E be be or be₂.
1. By `eq1` and `eq2` it is enough that E ; k ≡ k for both E.
2. Let σ be the list of the components of k. Both k and E ; k are [σ], by (unit) over the signature of L. For this, (unit) asks for a cell h_j at each entry j, between what (nat) makes of υ_j and σ_j.
3. At a leg, h_j is the cell E ; (k ; υ_j) ≡ k ; υ_j, which exists because the leg's object has c and m (`cn`, `bn`).
4. At an arrow or an equation between maps, h_j is a cell between two cells over B₂(P). They agree at b₀ and b₁, since the cell in 3 is the canonical one there. So they are equal by 3 of the proof for one more arrow.
5. At a cell of dimension 2 or 3, or an equation between cells of dimension 1 or 2, both sides are parallel cells into an object with c and m, and these are equal. ∎

*Left.* Entries of dimension 4 or more, and equations between cells of type ≡; entries in an inner gap or with several inputs; cells between maps other than a leg followed by maps, bracketed to the left (S74, thread "Add limits with 2-cells to checker").

*What the terms have to cover* (from the review):
1. With one more entry r : u → v the limit is a pullback of L and [⟦D¹⟧, B] over B × B. For c the cells over B × B have to agree too, which is m at B.
2. That be ; h ≡ h is natural is an equation between cells of type ≡. It is not needed if `eq2` is applied at the pullback itself. But then the arrow r over the free pair B₂(V) has to agree with its image under be. Both are arrows between the same maps with the same values at the two ends, so this is `SQ` with B₂(V) in place of (V, I).
3. For 3-cells: m at the source (V, I) needs an object for that list, and the way back from the 2-cell over (V, I) to ρ needs that a 2-cell over the free 3-cell is given by its value on ⟦D¹⟧ ⊗ ⟦D²⟧. The side of ⟦D¹⟧ matters, since the Gray tensor is lax.

## From level 0 to level 1 (T-cum)

*Checked terms, vignette `199-trunc-0-gives-trunc-1.ktt`; the Rocq checker accepts all its items. No independent review yet.* If A has a datum of `trunc 0`, it has the datum of `trunc 1` (`dT`).

*Proof.* In a 0-truncated A two parallel arrows over any V are equal, by the filler and by uniqueness of maps into A (`parA`). That is c. For m, let u, v : f → g be parallel 2-cells over V.
1. Read u and v as arrows uh(u), uh(v) over V ⊗ ⟦D¹⟧ (vignette 196). They are parallel, so they are equal by c at V ⊗ ⟦D¹⟧.
2. u is read off uh(u) and its values at the two ends of ⟦D¹⟧, which are identities. So u ≡ v, if the cell uh(u) ≡ uh(v) fits with the cells that say so (`uhE`; no truncation is assumed here).
3. It fits, because in A two parallel cells of type ≡ between arrows are equal (`hS`). This is Hedberg's argument: any two parallel arrows are equal by a cell, chosen for all of them. ∎

*Higher n* [argued]. The same proof goes from n to n + 1. A cell of level n + 2 over V is one of level n + 1 over V ⊗ ⟦D¹⟧ with constant ends, so parallel cells of level n + 2 are equal by the statement for n + 1, and step 3 is the same. The datum at levels n ≥ 2 has not been written out in the checker.
