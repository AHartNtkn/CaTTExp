# use₁ above level 1 in the native checker: a route through the cell after I

*Thread "Build a runnable kernel checker and dogfood proofs", 2026-12-23, and thread "Build level 3 groupoid inverses", 2026-12-30. Built and checked at every level in the last gap (`checker/src/grpd3.rs`, vignettes 74 and 210; section "One step, repeated"). Inner gaps are open, and the last section says what they need.*

## The problem

Rebuild item 2's first slice (PR 3960, `checker/src/grpd.rs`, vignette 72) derives use₁ at level 1 from the datum Inv(ev₁) of a `grpd 1` object C. The input is a cell θ : f → g in the last gap of (W⃗ ▸ C), and the derivation uses its transpose θ̂ := cutc(r; [f, g, θ]). After that slice, the corpus still reads the label for about 230 cells into a `grpd 1` variable at level 2 or 3, where the variable has the datum.

A level-2 cell θ : a ⇒ b, with a, b : f → g, has no transpose of that kind. The arrow at j = 1 makes θ a level-1 cell R between multimaps (W⃗, I ▸ C), but R sits in the gap *before* I. Its transpose along I would be a level-1 cell into C/I, and to make that cell invertible we would need C/I's own datum, which we do not have.

## The route

The sheet's "other side of I" (§11) gives a level-1 cell N in the *last* gap of (W⃗, I ▸ C) instead. Level 1 in the last gap is exactly the case the first slice already covers.

1. **Ends.** P := [f, f, 1_f] and Q := [g, g, 1_g], built by the arrow at j = 0 along a copy I₂ of I.
2. **The middle cell.** R := [P, Q; p′, q′, r′] : P → Q, by the arrow at j = 1, in the gap before I₂.
   - p′ := mv(b; κ₀(P)⁻¹, κ₀(Q)⁻¹) and q′ := mv(a; κ₁(P)⁻¹, κ₁(Q)⁻¹).
   - r′ : P[i] ; q′ → p′ ; Q[i] is θ, moved along the unit cells of P[i] and Q[i].
3. **The whole square.** M := [P, Q, R] : (W⃗, I₁, I₂ ▸ C), by the arrow at j = 0 along I₁.
4. **The cell we want.** N := M with i in the slot of I₂, a cell M[x₀ at I₂] → M[x₁ at I₂] in the last gap of (W⃗, I₁ ▸ C). It is level 1, so the first slice gives Inv(N).
5. **Back to θ.** The square M[i, i] is the total cell of M with i at both slots.
   - Read along I₁ first, it is R's cylinder, which κᵢ(R) identifies with r′, and so with θ up to moves.
   - Read along I₂ first, it is N's transposed square, the Gray cell N ⊗ i. Since N is invertible, this cell is invertible by (INV-fac), or by (OP-inv) on the planar head whose top generator is N.
   - So θ gets Inv from Inv(N), by conjugating through the moves. Each move is a coherence whose ≡ entries contract, as in the first slice.

Level 3 is the same one dimension up: (arrow) at j = 2, which PR 3956 provides, in step 2, and the level-2 case in step 4. So the construction is an induction on the level.

## Level 2 as built

`grpd2_inv` in `checker/src/grpd2.rs` follows steps 1 to 5 at any number n ≥ 1 of inputs W⃗. Vignette 74 writes the steps in the surface language (part 1), states each generic coherence the code uses at a general input J (part 2), and checks `inv_l` at level 2 for 1, 2 and 3 inputs with no label read (`--cohinv-audit`: legacy 0, part 3).

- **The moves.** Ks and Kt move θ's unit-padded form X : λ ; θ ; ρ′ along κ₀(P)⁻¹ and κ₁(Q)⁻¹. Here `mv2` is the move of a level-2 cell along ≡'s on its four ends.
- **The square.** The generic cylinder `gcyl(x, e)`, of a level-1 cell x along a cell e of the input J, is the planar head read along J. Sq2m is N ⊗ i moved along `reo`, and Inv(Sq2m) comes from the rule (`inv_coh_rule`), from Inv(N), which is use₁ at level 1.
- **The chain to θ.** Each later step is a (S-conj) step along a ≡ coherence:
  - S12 (to M[i, –][i]);
  - CYLMV (to R[i]);
  - MVI (R[i] moved along κ₀(R), κ₁(R));
  - κᵢ(R);
  - MVB (back to λ ; θ ; ρ′);
  - UNIT (to θ).
- **Inv at each step.** At each step the operation's Inv is taken by the rule, with the top cell's Inv set to the one just derived. The memo is restored afterwards, so that cells met elsewhere keep their own Inv.
- **The planar reading reads the free structure strictly.** Units and composition are strict there. So the coherences above can be checked as coherences. Since 2026-12-30 the checker computes the value of a term directly as a cell of the free Gray structure on the chain of shapes, given by its top generators (`dev_tm` in `slotcell.rs`, the same values as `gray.rs`), and no longer as a bracketed term over the chain. So composites that differ by associativity, units or whiskering with identities have one value without a clause for each. No equation between terms of the theory is added: the values are only compared by the (planar) side condition.
- **Inv at a variable stays named.** When a variable t gets its Inv from the datum (at level 1 or 2), its entries stay as c⟨t⟩ and d⟨t⟩, the names of the derivation just checked. After a substitution t := s, `renorm` reads them again at s. Without this, Inv of a let's parameter, once substituted, would not be Inv of the argument when that argument is a coherence (the rule's Inv). Vignette 74 part 4 checks this case, and vignettes 40 and 41 needed it. The names are typed only for a variable whose derivation succeeded (review H-1, `reviews/checker-use1-level2-check-2026-12-23.md`). Where the datum is in scope, no cell it covers is typed by its label, whether a variable or not (the reviewer's tightening, addendum PR 3975). If Inv of the substituted argument cannot be built, the substitution fails and the name is not kept.

After this, the corpus reads no label for cells of level 2 into a variable with the datum: 215 such reads before, 0 after. There are 446 reads from the datum in all.

## One step, repeated: every level

Above level 2 the route as first written does not work. Step 3, M := [P, Q, R] by (arrow) at j = 0, needs R to be a 1-cell, and one level up R is a 2-cell. A cube works instead, with one copy of I for each level. It needs one construction, which is repeated.

**The step.** Let θ be a cell with d pairs of ends, between maps (X⃗ ▸ C), in the gap q. Then L(θ) is a cell with d − 1 pairs of ends, between maps with one more input I, in the same gap, which is now the gap before that I:

- d = 1, θ : f → g: L(θ) := [f, g, θ], by (arrow) at j = 0.
- d = 2, θ : a → b with a, b : f → g: L(θ) : L(1_f) → L(1_g) is [L(1_f), L(1_g); p, q, r], by (arrow) at j = 1. Here p is b moved, q is a moved and r is θ moved. This is R of the route above.
- d ≥ 3, θ : m → n: L(θ) : L(m) → L(n) is [L(m), L(n); p, q, r], by (arrow) at j = d − 1. The ends p and q contain nothing new: L(m)[x₀] and L(n)[x₀] are both ≡ to one cell by their κ₀, so p := |κ₀(L(m))| ; |κ₀(L(n))|⁻¹, and q is the same with κ₁. Again r is θ moved.

**How θ is moved.** r has to have the type that (arrow) asks for. In every case it is one coherence, `mvd(levels; θ)`: at each level of the boundary of θ there are two cells of type ≡, from the ends of θ, moved by the levels below, to the ends that r must have. At d = 1 this is mv, and at d = 2 it is mv2. The levels for θ : m → n are those of m, which are those of n, with two changes:
- the top one is composed with κ₀⁻¹ or κ₁⁻¹, because the ends of L(m)[i] are L(m)[x₀] and L(m)[x₁], and not the cells they are ≡ to;
- a new one is added, from m moved to the source of r, and from n moved to its target. It goes through κᵢ(L(m)) and κᵢ(L(n)).

**The cube.** For θ at level ℓ in the last gap of (W⃗ ▸ C), M := L^ℓ(θ) is a map (W⃗, I, …, I ▸ C) with ℓ copies of I.
1. N := M with i in the last I is a cell of level 1 in the last gap, so Inv(N) is use₁ at level 1.
2. The value of N at i in the other copies of I, one after the other, has Inv by the rule each time.
3. This value is θ, up to moves: from L^k(θ) at i in all copies, to its r, by κ₀, κ₁, κᵢ, and from r to L^{k−1}(θ) at i in the copies that are left, by undoing `mvd`. For k = ℓ, …, 1 these are 2ℓ − 1 moves, since at k = ℓ there is no `mvd` to undo.

Each move compares two cells X, Y over a generic context that contracts, and the two have one value there. So Y ≡ X whiskered by coherences at each level of the boundary (`sandwich` in `psn.rs`), and Inv goes along. Nothing in the construction depends on ℓ. Level 2 still has its own code (`grpd2.rs`), because the construction of `betaC` at an arrow entry (`acbca.rs`) reads the terms that it gives. The cube also derives level 2, and only `betaC` in vignette 18 and what uses it fails with it. The construction uses no rule and no datum besides Inv(N). The checker compares the types of the two entries that come out with those of Inv(θ).

**What a generic context may contain.** The planar reading refuses an entry that is a cell between composites, unless it is contracted. This decided two things. The ≡ between two sources of r is built from whiskerings of a cell of type ≡, one level at a time (`side_eq`), and not as one coherence over the cylinder. And in the levels for r, the end of the other cell stands as a variable v with l : v ≡ p, since κ₀(L(m)) and κ₀(L(n)) end in the same cell and one context cannot contract both.

**Measured** (vignette 210, one cell W → C, without what was built before it): level 3 in 0.12 s, level 4 in 0.24 s, level 5 in 0.73 s.

**Names after a substitution.** Inv of a let's parameter is read again at the argument (`renorm`, see "Level 2 as built"). It was read again only below coherences and opaque definitions. The cube has the cell among the arguments of [p, q, r], and (con) has it in the type that it displays. So `renorm` now goes there too. With this, vignette 40 passes, where 12 of its 191 items were refused before.

## What this does not cover

**Inner gaps.** Let θ be in a gap q of (X⃗, Y⃗ ▸ C) with Y⃗ not empty, C with the `grpd_1` datum.
- *Level ℓ reduces to level 1.* The step above works in every gap, and N is then a level-1 cell in the gap before the last I, with Y⃗ after it.
- *Level 1 reduces to one cell.* Transposing X⃗ gives a cell in the first gap of (Y⃗ ▸ D), D := X⃗\C, and D has the datum, from use₁ at level 1 with several inputs. A cell in the first gap of (Y⃗ ▸ D) is the evaluation (I, I\D ▸ D) after a map Y⃗ → I\D. So all of them have Inv if that one cell has, for every D with the datum. Equivalently, the map D → I\D of constant arrows is invertible.
- *That one cell is Lemma A1*, Theorem A of `groupoid-on-the-right.md` (checked): for a groupoid D the map D → I\D is an equivalence.
- *Corrected 2026-12-30: (E′) alone does not give it.* An earlier version of this section used the proof of `reviews/components-test-check-2026-12-23.md` §3 with (E′) for its test at a point. That test is at a point ⊤ → I\D, where a cell in the first gap is one in the last. (E′) asks for the lift over K := Core(I\D), so for a cell (I, K ▸ D) to be constant along I, with K after it. This is the claim itself, at a groupoid K (`core-and-points-operations.md` §2A, item 2). The square rule for cores does not help: it says that K ⊗ I ≃ K × I, with K on the left.
- *Why no shorter way was found.* The square of i in I and an arrow of I\D would give the cell directly, since the arrows of I\D are invertible. But that needs them invertible in the *first* gap, which is the claim itself. The source clause for mix(P | Q) with the groupoid in Q has the same need.

**What has to be written as terms,** in this order, from `groupoid-on-the-right.md` and `collage-equivalence-new-kernel.md`, with T := I ⊗ U over I, U a groupoid:
1. The ends: the fibres of T over 0 and 1 are U (Lemma 1), and Core(I) ≃ ⊤ ⊔ ⊤ ((Ends), from (img) and the homs of I). Vignettes 163 to 173 have the arrows of I.
2. (COLL′) for T: T is glued from its ends and its crossing arrows H. The comparison is fully faithful by descent, and then (E′) applies. (E′) is not in the checker yet.
3. (coll) for [2] ⊗ U: its crossing arrows over 0 → 2 are the composites.
4. The reversed arrow and its two composites (Lemma 2, Proposition 3), then (eqv), which vignette 127 has for the first gap. This is Theorem A.
5. In the checker: the two reductions above, with the term of step 4 in the place of Inv(ev₁).

Written so far, from step 1: the free arrow has no arrow from its end back to its start (vignette 237, `noback`; the arrow is in the last gap). The shorter route below replaces most of this list. (S1) and (S2) of it are written. Step 1 and the first half of step 2 do not need (E′). Theorem GT′ (`grpd-k-cotensor.md` §4) is not needed: `inner-gap-without-globes.md` replaces it.

**A shorter route (2026-12-30, evening).** This is a plan at argument level, and nobody has read it yet. The terms of (S1) and (S2) are vignettes 238 and 239, and those of the main statement of (S3) are 240 to 243. In the plan no family over a glued object is built by hand, no arrow of I is computed, and (coll), (COLL′) and the arrows of [2] ⊗ U are not used.

T := I ⊗ U with ends i₀, i₁ : U → T and projections p : T → I and pr : T → U. D and U are groupoids, and c : T → D is a map with ends f := c i₀ and g := c i₁. The claim is that c, read as an arrow f → g between maps U → D (in the first gap), has a right inverse. This holds for every c, so the right inverse has one too, and c is invertible. Then (eqv) gives Theorem A.

*(S1) The core of I, up to an image.* Every point of Core(I) is *merely* one of the ends a₀, a₁: there is Core(I) → Im(⊤ ⊔ ⊤ → Core(I)) over I, where Im is the one in (fill). Proof: Im(…) → Core(I) is monic by its construction, so (img) applies to it. Its full image P ⊂ I contains the two ends and is full, so the universal property of I gives a section I → P, hence Core(I) → Core(P) ≃ Core(Im(…)). **Vignette 238** (`atend`, `atendo`).

*(S2) A test for left fibrations.* Let q : X → B have a lift of every arrow of B (last gap) from a lift of its start, and let X → X ×_B X have the same. **If q has a section over Core(B), and X → X ×_B X has one over Core(X ×_B X), then q is an equivalence.** Proof: by (cubes), as for (E′) in vignette 224. Let V be a core and Q the object of all cubes. For a map V × Q → B, the x in Q over which it has a lift have the structure of Q: the corner by the section, and the step x ↦ m(x, i) by the lifts. The statement for the diagonal gives uniqueness. **Vignette 239** (`left_eq`, `left_eq_over`).

*(S3) The ends of T.* Let E be the family over I with the fibres ∅ over a₀ and ⊤ over a₁. **If t : T has a point of E over p(t), then t ≡ i₁ pr(t).** Proof: let Π(Z) be the object of an x : I with a map from the fibre of E over x to Z. A map from [2] ⊗ U to Π(Z) over χ (0, 1 ↦ 0 and 2 ↦ 1) is given on the two copies of T. On the first it carries nothing, since the fibre is ∅. So the points of [2] ⊗ U with a point of E over χ are those of the second copy, and Lemma 1 of the groupoid note goes through: δ and σ give the claim. The same with the other variance for i₀. **Both are written:** `at1` and `at0` of vignette 243, for any U. There E is ⊤ over the end a₁, or over a₀, and the hypothesis is an arrow a₁ → p(t), or p(t) → a₀. The general statements are `end1` and `end0` (vignettes 241 and 242), and vignette 240 has the maps out of I ⊗ U and out of a pushout. Left here: the points below.
- For U = ⊤ this says that E → I is constant at a₁. So loops at a₁ are trivial, and a₁ : ⊤ → I is monic. The same for a₀. The two are disjoint by vignette 237.
- So ⊤ ⊔ ⊤ → Core(I) is monic, and (S1) gives a map Core(I) → ⊤ ⊔ ⊤ over I. Every point of Core(T) is i₀u or i₁u, by cases.

*(S4) The square.* Let R be the object of t₁, t₂ : T with pr t₁ ≡ pr t₂ and an arrow a : p t₂ → p t₁ of I. It stands for the triangle with the corners (0, 0), (1, 0), (1, 1). **There is e : R → D with e(t, i₀ pr t, a) ≡ c(t) for every a : 0 → p t, and e(t, t, a) ≡ f(pr t) for every a : p t → p t.**
- Let J₀ be the object of the points (t, i₀ pr t, a) of R, and J₁ that of the points (t, t, a). For an arrow k from a point of J₀ to one of J₁, with parts k₁ : t → t′ and k₂ : i₀ pr t → t′, let φ(k) be c(t) ≡ c(t′) ≡ c(i₀ pr t) = f(pr t) ≡ f(pr t′). These cells are c(k₁), c(k₂) and f(pr k₁), since D is a groupoid.
- Let X be the object of an r : R with a d : D, cells λ : d ≡ c(t) for every arrow of R from r to a point of J₀, cells ν : d ≡ f(pr t) for every arrow from r to a point of J₁, and the equation λ φ = ν. An arrow r → r′ restricts λ and ν and keeps d. So X → R has the lifts of (S2), and so has its diagonal.
- Over r = (t, i₀ pr t, a) the point is determined by λ at the identity, since the identity is the first arrow from r to J₀. Over (i₁u, i₁u, a) there are no arrows to J₀, by vignette 237, and ν at the identity determines it. By (S3) every point of Core(R) is of one of these two kinds: if t₂ is i₁u, then a : 1 → p t₁ moves the point of E, so t₁ is i₁u′. So X ≃ R by (S2).

*(S4′) Maps into a groupoid extend.* This takes the place of the object X of (S4), and it has no equation between cells of D. **Checked, vignettes 251 and 252.**
> Let π : J → R be a map and D a groupoid. Let Π be the object of an r : R with a map from the arrows r → π(j) to D (`PiR` of vignette 184), and t : R × D → Π the map that sends (r, d) to the constant map at d. **If t has a section over the core of Π, and there is a map a : Core(R) → J with an arrow r → π(a(r)), then t is an equivalence** (`const_eq`). So every h : J → D extends to e : R → D with e π ≡ h (`ext_core`): the point r ↦ ((r → π(j)) ↦ h(j)) of Π is constant.

- *An arrow keeps the value.* Let r → r′ be an arrow of R and v a map from the arrows w → π(j) to D. For k : r′ → π(j) there is an arrow of pairs from (r, j) to (r′, j). D is a groupoid, so v is the same at both (`arE`). It needs a second connection on V ⊗ I, from the map of an arrow to the constant map at its end (`cocon`).
- *Cubes.* There is an arrow from the start vertex of a cube to the cube, as an arrow qp ; zz → 1 of the object of all cubes (`omQ`). So a family of cubes of Π over a core is constant if its start vertices are, and two families of cubes of R × D with the same image in Π agree if they do at the start vertices. By (cubes), t is an equivalence. This takes the place of the test (S2): no lifts of arrows and no diagonal are needed.
- *What the two hypotheses need.* If the arrows from r to J have a first one, r → π(a), then a map v from them to D is constant with the value v(a). So first arrows at the points of Core(R) would give both.

*What is left of (S4)* (2026-12-30, argument level). Another thread has read this list and (S5), and found no hole. Its four points are written in below.
- *U can be taken to be a core.* A family of cubes of I\D over a core V is a map (I, Z ▸ D) with Z → V. The arrow `omQ` from the start vertices, put in the slot of Z, is an arrow of maps I ⊗ Z → D in the last gap, so it is an equality in D. So the family comes from its start vertices, a map (I, V ▸ D). By (cubes), Theorem A follows from the case that U is a core. That case is the claim at a groupoid and does not get shorter this way: with p := I ⊗ U → I × U in (S4′), a first arrow at (0, u) would be i₀u → t for every t over u, which is (cen).
- *The two parts of R.* Take J₀ = J₁ = T, with π₀(t) = (t, i₀ pr t, 0 → p t) and π₁(t) = (t, t, 1). On J₀ the map to D is c, on J₁ it is f pr. No family over I is needed here. The points of Core(R) with t₂ = i₀u are π₀(t₁), and those with t₂ = i₁u are π₁(i₁u), by `at1`. **Vignette 253** has R, π₀, π₁ and the cell φ (`phT`). It also has the equality that an arrow of D gives, with both halves of the datum (`gcA`, `gcI`, `gnE`).
- *A first structure J does not fit directly.* An earlier version glued J from J₀, J₁ and an arrow for every k : π₀(t) → π₁(t′), and applied (S4′) to it. Then first arrows have to be given over the glued object, so also from r to the middle of a glued arrow. That is a statement about the arrows into a glued object, which this plan was to avoid.
- *So the object X of (S4) stays,* with cells λ, ν and the equation λφ = ν, and the cubes of (S4′) are used for it: a cube of R lifts to X from its start vertex, by restricting λ and ν along `omQ`. No lift of arrows is needed. That the lift is unique is an equation between cells of D. The naturality of the equality that an arrow of D gives (`gcE`) in the map gives it, by contraction, and it needs the second half of the datum, |c| ≡ ev, and that ≡ cells with the same arrow are equal (vignette 218).
- *λ and ν are cells between maps out of the comma* of the arrows r → π₀(j), or r → π₁(j), and not a cell for each arrow by itself. Without the naturality, λ at an arrow other than the identity would be free, and the fibre of X would not be contractible.
- *The cases on the core.* By the last bullets of (S3), ⊤ ⊔ ⊤ → Core(I) is monic, so with (S1) every point of Core(R) is of one of the two kinds, by a map and not only merely. So no monic subobject of the r with a contractible fibre is needed.
  - At r = π₀(t) the identity is the first arrow from r to J₀, because π₀ is fully faithful: for an arrow π₀(t) → π₀(t′) the part k₂ : i₀u → i₀u′ is in the fibre over 0, which is U, so pr k₁ fixes it, and I has at most one arrow for the part a. So λ is fixed by its value at the identity. Every arrow r → π₁(t′) factors through the identity, so λφ = ν fixes ν.
  - At r = π₁(i₁u) there are no arrows to J₀, and the identity is the first arrow to J₁. **This holds only at t = i₁u.** At a general t, π₁ need not be fully faithful: two arrows t → t′ with the same images in I and in U need not agree, which is (cen). No later step may use it at another point.
  - The principle behind both, that a map from an object with a first point into a groupoid is constant at the value there, needs its own term. `const_eq` is not that statement.
- *What is used of vignettes 251 and 252:* `omQ`, `cocon`, `arE`, and the last parts of 252, which make an equivalence from a lift of cubes and its uniqueness. `const_eq` itself is not used. The uniqueness of the lift is new.

*(S4″) A form that uses (S4′) again* (2026-12-30, night; argument level, unread). It replaces X, λ, ν and the equation. The uniqueness of the lifts of X is an equation between equations of D, and here that work is done by `const_eq`.

Let q : R → Ar be any map to the free arrow a₀ → a₁ and D a groupoid. Let E₀ be the r with no arrow a₁ → q(r), and E₁ the r with no arrow q(r) → a₀ (`Lq_254` and `Hq` of vignette 254). Let G₁ be the object of the arrows r → r₁ with r₁ in E₁, over R by r, and K the part of it with r in E₀. **Let 𝒴 be E₀ and G₁ glued along K by an equality.** It is a pushout over R (vignette 240 has them), so a map 𝒴 → D is e₀ on E₀, e₁ on E₁ and a cell φ on K. The claim is that (S4′) applies to 𝒴 → R. Then maps R → D are the same as such triples. Hence the maps to compare go out of the comma over 𝒴. Vignette 257 (`CPe`) shows that two of them are equal, up to a loop of the map to R, when they agree over E₀ and over G₁ and the two agreements are the same over K.
- *Why gluing by an equality is allowed.* The earlier J could not be glued so, because its two parts have different images in R. In G₁ the image is the start r of the arrow, so the two images of K agree.
- *First arrows, x in E₀.* The first one is (x, 1) in E₀. To a point r′ of E₀ with m : x → r′ there is the arrow m itself, since E₀ is full (`aL`); for the points of E₀ this is done in vignette 255 (`frX`, `cnX`). The equality over G₁ is not made from an arrow there, and then compared with the one over E₀ on K. It is the extension of the one on K: the points of G₁ and of K under x have maps both ways, with arrows to the identities, so for maps to a groupoid an equality on K comes from one on G₁, with the given value on K (`ext1`, `ext1k` of **vignette 258**). The arrows are `frK` and `frC` there: from n : r′ → r₁ and m : x → r′ to x → r₁ in K.
- *First arrows, x in E₁.* The first one is 1 : x → x in G₁. To n : r′ → r₁ there is the arrow with the parts m : x → r′ and n m : x → r₁. There is no arrow from x to a point of E₀, by its definition, for x over a₁.
- *Why these E₀ and E₁.* The first version took the r with an arrow q(r) → a₀. Then an arrow of R between two of them lifts only if arrows to a₀ are unique. A proof of that from the arrow a₀ → r in every r needs the interchange of two whiskerings as an equality, and the checker refuses that coherence. The absence of an arrow is a map to the empty object, and two such maps are equal, so nothing on the homs of Ar is needed.
- *The core.* A point of Core(R) goes to a₀ or a₁ in Ar, by (S1) and (S3), so it is in E₀ or in E₁, by vignette 237.
- No statement that π₀ or π₁ is fully faithful is needed.

*For the triangle*, with q = p t₂: e₀ = c t₁, e₁ = c i₀ pr t₁, and φ is c t₁ ≡ c t₂ at the end r₁, by `atH`, with c t₂ ≡ c i₀ pr at the start, by `atL`. This gives e : R → D. Its value on the diagonal (t, t) is a map c′ : T → D. That c′ is f pr is the uniqueness for the map p : T → Ar: both have the values f at the two ends, and on an arrow κ from one end to the other φ is c(κ), then c(κ) backwards, then f(pr κ).

*Where this stopped* (paused by Anthony, 2026-12-31). **Vignette 259** has the glued object 𝒴 → R (`Yq`, `yq`) and the first arrows at the points of both kinds: a map v from the arrows x → 𝒴 to a groupoid is constant for x in E₀ (`yXc`), and for x in E₁ with an arrow a₁ → q(x) (`yHc`). The native checker accepts it; it has not been cross-checked with the Rocq checker. Left, in this order:
1. The hypotheses of `const_eq` (252) for 𝒴 → R: the section over Core(Π) and the arrows r → 𝒴, by cases on Core(Ar) (vignette 238 and (S3)), with `yXc` and `yHc` in the two cases. These two are stated with Pi over x; `const_eq` uses PiR over 𝒴 → R, so the equalities have to be moved from one to the other.
2. For the triangle: the triple (e₀, e₁, φ) below, with `atL` and `atH` (254), so e : R → D, and its diagonal.
3. (S5), Theorem A for U a core, then for all U by `omQ` (251).
4. The use in `checker/src` for use₁ in inner gaps.

*(S5) The right inverse.* Let y : i₀ → i₁ be the arrow of T in the first gap. In R, (y, 1) followed by (1, y) is (y, y), with the arrows a from the connections of I. After e the first is c and the third is constant at f. So the second is a right inverse of c.

What does not work: to define f ≡ g directly, or the reversed arrow by transport, needs an arrow i₀u → i₁u for a general u. That is (cen), and it cannot be had without (C1′).

**`grpd_k` for k ≥ 2.** [checker-grpd-k.md](checker-grpd-k.md).
