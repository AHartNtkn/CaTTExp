# Attacking the new kernel as a whole

*2026-12-23, ledger S111. Thread "Get the groupoid core by comprehension", at the coordinator's request: try to derive something false from combinations of the new rules. Argument level.*

## 0. Outcome

- **Nothing false was derived.**
  - I tried each of the four targets: 0 ≡ 1 in ⊤ ⊔ ⊤, an inverse of the arrow of ⟦D¹⟧, the reverse interchanger, and a stray loop on S¹.
  - I tried each of the three pairs the coordinator named, and several more combinations.
  - Each attempt fails, at a side condition named below.
- **Why combinations are less dangerous than they look.**
  - Every rule of the new kernel is argued sound in **one** model: Cat_ω, the complete, presentable (∞,ω)-categories with lax transformations (§1).
  - A combination of rules that are sound in the same model is sound in it. So a contradiction can come only from a rule whose soundness argument is wrong, or from a rule whose argument used a different model. Neither is a "combination" effect.
  - The real risk is therefore a soundness argument that does not cover all instances of its rule. I found one such place, and one gap in a determination argument.
- **Finding F1, needs a repair.** (nat) "one level up for cells" has to form S(k) for a cell k between morphisms of structures. For a linear source S(X) = X ⊗ A, with A to the right of X, there is no such cell when k is directed. Read naively, the rule would produce a map I ⊗ I → I ⊗ I that exchanges the factors, and that map does not exist (§3).
  - *Repair:* state the clause for cells of type ≡, which every former acts on (S4 of `reviews/invertible-cells-by-coherence-s6-check-2026-12-23.md`).
  - For directed cells, state it only when every A in S and T stands to the left of X, which is the orientation of the last-slot cotensor.
- **Finding F2, a gap, no counterexample.** The argument that (nat-β) determines every nat_c(h) (`ad-hoc-primitives.md` §2.3) works when S does not contain X. When S contains X it shows only that the difference of two candidates becomes trivial after restriction along S([σ]) : S(υ) → S(σ), and that map is not an epimorphism on loops. §4 gives the test case.

## 1. The common model

| Rule | Sound in | Source |
|---|---|---|
| (coh) with contraction (E) and (coh-β) | Cat_ω, given the coherence input of `pseudo-vs-gray.md` Thm 2. The strictification caveat is shared with CaTT | `reviews/invertible-cells-by-coherence-s6-check-2026-12-23.md` S1, S2 |
| (eqv), with two inverses | complete models. Cat_ω is complete | ibid. S3 |
| BREP shapes, and cones with linear or inversion sources (core, residuals, ×, ×_G) | presentable models | `reviews/wanted-results-and-core-2c-check-2026-12-23.md` C5, A3, A6 |
| Img, (img), (gen) | Cat_ω: an ω-category is its core with its homs | `core-and-points-operations.md` §2A |
| (DESC) along → and ≡, both variances, (N1) for arbitrary maps | Cat_ω, by lax straightening (Haugseng–Hebestreit–Linskens–Nuiten, arXiv:2011.08808) | `reviews/pushout-homs-s6-and-lemma0-check-2026-12-23.md` P1 |
| (C1′), (A1) | Cat_ω | spec |
| First and last structures, (nat), (nat-β) | Cat_ω, by Theorem R, argued. Last structures: accessible with colimits, so presentable | `ad-hoc-primitives.md` §2.3, `rules-from-wanted-results.md` §6.3 |

None of these needs a model that another rule excludes:
- strict models fail (eqv);
- non-presentable models fail the cone shapes;
- the r6 and Set models fail descent.

Each of these was used only as a counter-model for independence, never as a soundness model. So the kernel is consistent if Cat_ω satisfies each rule. The attempts below look for an instance where a rule's own argument does not reach.

## 2. The four targets

**0 ≡ 1 in ⊤ ⊔ ⊤.**
- *Contraction* needs a cell of type ≡ with a variable at one end. ⊤ ⊔ ⊤ has no cell of type ≡ between its two points, and a pattern with one would not contract to a pasting context.
- *(eqv)* needs an arrow 0 → 1. Hom(0, 1) ≃ ∅, because coproducts are disjoint by descent.
- *The core and |–|.* Core(⊤ ⊔ ⊤) ≃ ⊤ ⊔ ⊤ and |⊤ ⊔ ⊤| ≃ ⊤ ⊔ ⊤, since it is already a groupoid.
- *(img)* needs a monic family. ⊤ → ⊤ ⊔ ⊤ is monic, and its image is ⊤, so (img) gives nothing new.
- *Descent* supplies the code family, with fibre ⊤ over 0 and ∅ over 1. Any cell 0 ≡ 1 would transport to a map ⊤ → ∅.
- *(nat)* with Σ = (X, x, y : ⊤ → X) and h the fold ⊤ ⊔ ⊤ → ⊤ gives x ; h ≡ y ; h in ⊤, which is true.
- **Fails:** no rule produces a cell of type ≡ between distinct points without an arrow between them.

**An inverse of the arrow of ⟦D¹⟧.**
- *(eqv)* needs s : 1 → 0, and Hom(1, 0) ≃ ∅ (Theorem 2 of `descent-and-what-it-gives.md`).
- *|⟦D¹⟧|* is ⊤, but there is no map |⟦D¹⟧| → ⟦D¹⟧ over ⟦D¹⟧: the cone for Core(⟦D¹⟧) sends every arrow of W to an identity (spec draft, example).
- *(gen) at ⟦D¹⟧* gives Img(ι) ≃ ⟦D¹⟧, with ι : ⊤ ⊔ ⊤ → ⟦D¹⟧. True.
- *(N1)* glues a fibration over ⟦D¹⟧ ⊗ S along any map. It changes the total space, not the base.
- *Inversion entries* invert all k-cells of a sort X of a signature. They are entries of the signature, not of ⟦D¹⟧. The free model with them is |W|, a new object.
- **Fails:** the only ways to invert something are (eqv), which needs data, and the groupoid entries, which apply to a new sort.

**The reverse interchanger.**
- Its two sides differ in 𝔉, so the coherence rule refuses it, also over a mixed context, because contraction leaves directed cells directed (S5 of the S6 check).
- (nat) gives cells of type ≡, but only at morphisms of structures, and a directed cell is not a morphism.
- **One near miss is F1:** the clause "one level up" applied to a source X ⊗ A would need exactly a reversed exchange, I ⊗ I → I ⊗ I.

**A stray loop on S¹.**
- *w ≡ refl* is refused: it is a loop, and Lemma E⁺ needs |w| ≡ 1, which is false, since Hom(x, x) ≃ ℤ.
- *The second reading of nat* (`ad-hoc-primitives.md` §2.3) is excluded by (nat-β) when S = ⊤, for example c = x.
- *For S containing X* (c = 1_X over the circle signature) see F2: I found no stray candidate, but the argument given does not exclude one.

## 3. F1: (nat) one level up, and the side of A

*Answered 2026-12-23 (`ad-hoc-primitives.md` §2.3). "One level up" was meant for the term c: c may be a cell, and h stays a morphism. Then S acts only on maps, and no S(k) is formed. The text now says so. Cells k of type ≡ are handled by contraction. For directed k nothing is claimed, and the case with every A to the left of X is listed there as open.*

(nat) one level up: for a cell k : h ⇒ h′ between morphisms σ → τ, it gives a cell relating nat_c(h) and nat_c(h′), whose sides are c[σ] ; T(k) and S(k) ; c[τ].

- **S(k) has to be a cell.** In the kernel a cell between maps W → Z is a map W ⊗ ⟦D¹⟧ → Z, with ⟦D¹⟧ last. For S(X) = A ⊗ X, the cell S(k) is A ⊗ k : A ⊗ X ⊗ ⟦D¹⟧ → A ⊗ X′, which exists. For S(X) = X ⊗ A it would be a map (X ⊗ A) ⊗ ⟦D¹⟧ → X′ ⊗ A built from k : X ⊗ ⟦D¹⟧ → X′. That needs a map X ⊗ A ⊗ ⟦D¹⟧ → X ⊗ ⟦D¹⟧ ⊗ A.
- **Counterexample.** Put Σ := (X), with no entries, so morphisms are maps. Put X := ⊤, X′ := ⟦D¹⟧, h, h′ the two ends, k the arrow, A := ⟦D¹⟧, and let c be the identity on S(X) = X ⊗ A.
  - Then S(k) would be a map ⟦D¹⟧ ⊗ ⟦D¹⟧ → ⟦D¹⟧ ⊗ ⟦D¹⟧ that is the end inclusions on the ends.
  - On objects it is the exchange (a, i) ↦ (i, a). So it would send the 2-cell of the Gray square, which runs from one composite to the other, to a 2-cell in the opposite direction.
  - ⟦D¹⟧ ⊗ ⟦D¹⟧ has none. So no such map exists.
- **Repair.**
  - (a) State "one level up" for cells of type ≡. Every former acts on them (S4), and that is all that canonicity and the derivations in `ad-hoc-primitives.md` §2.3 use.
  - (b) For directed cells, add the condition that in S and T every parameter A of a tensor stands to the left of X. For signatures whose entries put A on both sides of X, the structures have no directed cells of the last-slot kind. Neither [I, Y] nor I\Y carries the structure, since the comparison [I, Y] ⊗ A → [I, Y ⊗ A] needs A ⊗ I → I ⊗ A.
  - The same condition applies to "cells of structures" wherever they are used, for example in BREP's higher cells.
- This is not a derivation of something false, since the kernel cannot form S(k). It is a place where the text of the rule promises a cell that cannot be built. Read as a promise, it would be unsound.

## 4. F2: what (nat-β) determines

*Answered 2026-12-23, by repair (ii) below: the lemma in `ad-hoc-primitives.md` §2.3 fixes σ in the context and varies (τ, h). For c = 1_X the loop is ℓ(h) ≡ ℓ(1_σ) ; h, which is trivial by (nat-β) at 1_σ. The section reads the earlier version, with (nat-β) at [υ] only.*

The argument in §2.3: two candidates for nat_c(h) differ by a loop ℓ(h). The loop is natural over the signature of a morphism, so it is determined by its value at (υ, υ, 1), and that value is trivial by (nat-β).

- *What naturality actually gives.* Naturality along the morphism of arrows (υ, υ, 1) → (σ, τ, h) says: S([σ]) ; ℓ(h) ≡ (trivial) ; T(…). So ℓ(h) is trivial **after restriction along S([σ]) : S(υ) → S(σ)**.
- *When that suffices.* If S does not contain X, S([σ]) is the identity and ℓ(h) is trivial. That covers the circle example of §2.3, where c = x : ⊤ → X.
- *When it does not.* If S contains X, a loop of maps S(σ) → T(τ) that vanishes on the image of S(υ) need not vanish.
- *Test case.* Σ := (X, x : ⊤ → X, w : x ≡ x), with c := 1_X : X ▸ X. A stray candidate would be a natural self-homotopy of every morphism h, as a map of carriers, that is non-trivial somewhere off the image of S¹. I found none: on a component Y ⊔ S¹ it would be a natural automorphism of the identity of Cat_ω, which is trivial. But that is a reason, not a proof.
- *Repair options.*
  - (i) Add the composition law nat_c(h ; h′) ≡ nat_c(h) pasted with nat_c(h′), and the identity law at every 1_σ, not only at [υ]. Two candidates are then compared along the factorisation h = [σ]⁻¹-free… This does not obviously close it either.
  - (ii) Prove the determination for S containing X, by applying (nat) to the signature of a morphism *with its source structure fixed*.
  - I recommend (ii), with the test case above, by the author of §2.3.

## 5. The three pairs

**Contraction with naturality of open terms.**
- *The danger:* a term c over Σ that uses contraction on an entry w : x ≡ y of Σ is determined by its value at y := x, w := refl. (nat) then asks it to be natural in morphisms that move y and w.
- *Why it fails:* a morphism h sends (x, y, w) to (x′, y′, w′) by cells of type ≡. Contraction is natural in such data, because it is the extension along a contractible context, and that extension is a section over the space of contexts (S1(a) of the S6 check).
- The only non-natural terms would branch on the object, and without universes there are none.
- A second risk is a pattern variable instantiated with a non-variable term, such as eqv(…) for c. The rule allows it, and it is sound: the instance is a genuine cell of type ≡.

**(full) with descent along an arrow.**
- *The danger:* use (N1) to glue a fibration whose total space is a full image, and then use (img) to call a non-monic family monic.
- *Why it fails:* (img) takes the monicity of G → Core(L) as data, namely Inv of the diagonal, with an inverse and cancellations of type ≡.
- For ⊤ → S¹ the diagonal is ⊤ → ΩS¹ ≃ ℤ, which has no inverse. (N1) changes no object's core, so it cannot supply the data.
- I tried Img(⊤ → S¹). It is S¹, and (img) cannot be applied to it.

**Coinductive objects with (eqv).**
- *The danger:* a last structure CoInv(Y) of arrows with coinductive inverse data, an infinite tower, from which (eqv) might produce cells of type ≡ that the model does not have. Such cells are absent in the inductive (∞,ω)-category, where coinductively invertible need not mean invertible.
- *Why it fails, in three steps:*
  1. (eqv) needs l and r of type ≡, and an element of CoInv gives them only as elements of CoInv one level up. A finite term never reaches the bottom.
  2. Corecursion builds maps **into** last structures. A map CoInv(Y) → [J, Y] would need CoInv(Y) to be a structure for the signature whose last structure is [J, Y], namely (W, a, b : W → Y, c : a ≡ b). That needs exactly the missing cell c.
  3. A signature for CoInv needs one carrier per hom level. With one sort it cannot be written at all. With a sort over the hom objects it is a last structure, and steps 1–2 apply.
- *Residual question:* which (∞,ω)-category the reference model is, the inductive one or the coinductive one. It matters only for an operation that turns coinductive invertibility into ≡, and the kernel has none. Record it in §6 of the soundness notes as a choice that no rule depends on.

## 6. Other combinations tried

| Combination | Failure point |
|---|---|
| A first structure with t, s, l, r on one loop, then (eqv), then contraction of the result | eqv(…) is a cell e : x ≡ x, which is a loop, so contraction does not apply. Lemma E⁺ needs \|e\| ≡ 1, which is false unless t ≡ 1 |
| Inversion entries over a non-pasting context, such as a loop, to invert more than intended | excluded by the clause (loop counterexample, `core-and-points-operations.md` §2C) |
| A last structure with a constant source, such as a "last pointed object" | excluded. Constant sources are not linear (`rules-from-wanted-results.md` §6.3) |
| (gen) for an object with no points (the model of `without-fibration-types.md` §3) | (gen) holds there. The model is not a counterexample, and no rule is a test at points |
| (C1′) with a groupoid on the right, through Theorem C, then (nat) | (cen) is true in Cat_ω, and (nat) gives only ≡ at morphisms |
| ≡-entries in signatures, S ≡ T between objects | refused by the condition in `invertible-cells-by-coherence.md` §4 |
| Descent in the variance opposite to the cylinder, for ΣY | gives Y^co, not a contradiction: P3 of the §6 check fixes the cylinder |

## 7. Items

| Item | Owner |
|---|---|
| F1: restrict (nat) "one level up" to cells of type ≡, or add the side condition for directed cells; the same for cells of structures | "Make the kernel uniform in CaTT style" (owner of the rule's text in `ad-hoc-primitives.md` §2.3) |
| F2: determination by (nat-β) when S contains X; test with the circle signature and c = 1_X | the same |
| The reference model: inductive or coinductive (∞,ω), recorded as a choice that no rule depends on | "Prove the whole kernel sound" |

## 8. Addendum: F2 against the coslice argument, and chapter 9 audited for F1-type defects (same day)

### 8.1 F2 does not survive

The argument now in `canonicity-new-kernel-assembled.md` §10.2 works in the coslice Σ_σ under σ. That is the right repair: the source S(A) stays in the context, so nothing is restricted along S([σ]). I ran my test case through it.

**Circle with c = 1_X.** Σ = (X, x : ⊤ → X, w : x ≡ x).
- Two candidates for nat_c(h) differ by δ(h), a loop at h, viewed as a map A → B.
- δ is a term over Σ_σ, whose carrier is B, with entries τ, h : A → B and the cells h_x, h_w. Its type is a loop at a map S(A) → T(B) with S(A) = A fixed, so it is covariant in B.
- (nat) along g : (A, σ, 1_σ) → (B, τ, h), which is h itself as a map, gives δ(h) ≡ δ(1_σ) ▹ h, up to conjugation by the same square on both sides.
- δ(1_σ) is a loop at 1_A, trivial by (nat-β) at σ.
- So δ(h) is trivial. **No stray loop.**

The argument needs two things, both now in the rule:
- (nat-β) at every structure, not only at the first or last one;
- (nat) for Σ_σ, which has an entry A → X with A over Γ and entries of type ≡. Both are allowed by the signature conditions.

So **F2 is closed.** My §4 was about the earlier argument through the first structure of Σ_mor, which the review's N1 also read.

### 8.2 Chapter 9 as merged: is any source, cone entry or core applied to a directed cell?

I read chapter 9 §9.3 (signatures, models, cones, BREP, (shape), (higher), INIT, (PW), the carrier datum), sheet §§6–7, and chapter 6 §6.9.

**F1's defect is already handled where it matters, by (PW).** The directed universal property of μΔ (INIT (higher) and (INIT-lax)) needs the pointwise model on the lax cotensor. (PW) requires right-strong sources:
- the allowed sources are X, X-free sources, ×, F ⊗ X, pseudo limits and colimits;
- X ⊗ F, X ⊗ X, [K, X] and X/P are excluded, with the counterexample Δ = (X, x, f, g, α : f ⇒ g) at I ⊗ I.

That is the same orientation obstruction as F1. So the repair for (nat) "one level up" is to **state it for directed cells under (PW), and for cells of type ≡ without a condition.** Then the five-clause rule and chapter 9 use one condition.

**Clauses that act on directed cells, and why each is fine:**

| Clause | How it reaches a directed cell | Fine because |
|---|---|---|
| k-cells of cones, apex (W, ⟦Dᵏ⟧) | the apex block is substituted, not tensored on the outside. For S(W) = (W, A) it gives (W, ⟦Dᵏ⟧, A) | this is what the limit's own universal property says at the apex W ⊗ Dᵏ. No action of S on a cell is needed |
| linear source – ⊗ A | only through the apex substitution above | as above. Representability needs only that S preserves colimits |
| N ×_P – over a fibration | the entry W → P becomes W ⊗ Dᵏ → P, a possibly directed k-cell of P | the source is a pullback along it, which is always formable. Colimits are preserved by base change along a fibration (Gepner–Heine Thm 4.7.3, as cited) |
| N ×_P – as a "natural map" S applied to N → N′ | a map, not a cell | pullback is functorial |
| the core: \|W ⊗ Dᵏ\| | apex substitution | \|W ⊗ Dᵏ\| ≃ \|W\|, so directed cells into Core(Y) are degenerate, as they must be (§6.9, Prop. N1: Core does not act on non-invertible transformations, and nothing asks it to) |
| Core(p) in (full) | p is a map | Core is functorial on maps |
| model morphisms: σ_r ▹ T(h), S(h) ◃ τ_r | whiskering a directed entry by maps | whiskering by maps is always defined |
| (DESC-lax): transport tr_i along the generating arrow | a fibration's own transport | that is what Fib provides |
| (BREP-cone), Lemma N | strong morphisms only, with cells of type ≡ | no directed cell |

**No new F1-type defect found.** One consistency item:
- **The form of the `grpd_1` datum inside |W|.** The sheet's core paragraph writes |W| := μ(X; η; the `grpd_1` datum of X) and calls it a source over the apex. The cone-source clause admits *inversions* in the form (c : u ≡ v, |c| ≡ t) over a globular Θ. Chapter 9's carrier datum is (s_X : [⟦D¹⟧, X] → X, ε_X : d_X ∘ s_X ≡ 1).
- The two are equivalent by contraction, but the source condition was checked for the inversion form (`reviews/linear-signatures-and-groupoid-clause-check-2026-12-23.md`), and (PW-mark) cites the carrier form.
- Either write |W| with the inversion pair, or add the carrier datum to the list of allowed source entries, with one line that it is the same condition: unique inverses, and cells of a colimit are composites of cells of the pieces.

| Item | Owner |
|---|---|
| F1 repair: (nat) one level up, directed cells under (PW), cells of type ≡ always | "Make the kernel uniform in CaTT style" |
| F2 | closed (§8.1) |
| The form of the `grpd_1` datum in \|W\|, sheet §8 against the cone-source clause | "Rewrite the kernel summary sheet" |

## 9. Second attack, on the sheet as it stands at 2026-12-23 03:30 ("Prove the whole kernel sound")

*The coordinator asked for this after four rules were found unsound or too weak today, each in a small case. The pieces attacked: (lift) at arrows (sheet §6, "Arrows into a limit"); operations of source A × X and N ×_P X; the core; nested structures; Fib(X) by lifts (§7); (universal) and (effective) at →; (img); (cells); (nat) against (lift) at arrows. The test objects are the ones that caught today's faults: ΣM with M = {1, x}, x ⊗ x = x, End(x) = {id, z} with z idempotent and absorbing; 1_X with a directed 2-cell; Core([I, A]); streams. Argument level. Readings are left to others.*

### 9.0 Outcome

- **Nothing false was derived.** Each attempt stops at a side condition of the sheet, or gives the value that C has. The attempts are listed in 9.1.
- **Two points of reading** have to be held fixed. If either is read the other way, a false result follows (9.2).
  - (R-1) *Inv over a parameter* means invertibility in the lax hom, naturality cells included. (prod) needs this reading, and L_→ is harmless under it.
  - (R-2) The phrase "invertibility is detected at objects" in the (prod) reading of PR 3243 is about the **cartesian** hom [A₁, Z]. In the lax hom it is false: the transformation γ on ΣM has identity components and is not invertible.

### 9.1 Attempts

| # | Combination | Small case | What happens |
|---|---|---|---|
| 1 | (lift) at arrows, last cell entry r : u → v with source X, whose ends use an earlier operation of source A × X: u := ⟨a₀ ∘ !, 1⟩ ; e, v := ⟨a₁ ∘ !, 1⟩ ; e | e : A × X → C, A = I | The arrow value of e is A × (W ⊗ I) → C, pseudo in A, by "values at S(W, ⟦D¹⟧)". κ ; u is its restriction at a₀. ∂(κ, r) is the square of the restrictions at a₀ and a₁ with sides r_f, r_{f′}. In C an arrow into U is exactly this. **Holds** |
| 2 | The same with an operation of source N ×_P X, and a cell entry whose ends go through a section s : X → N over P | N → P with directed cells in P | The arrow value of the operation has source N ×_P (W ⊗ I) along the arrow value of b : X → P. κ ; u = ⟨s_κ, 1⟩ ; d_κ is typed. **Holds.** This is the case that `fibrations-from-cells.md` §1 corrected |
| 3 | A cone whose sources are all X, read two ways: as a structure on the list (W, ⟦D¹⟧), and by the arrow clause | Δ = (a, b : X → A, r : a → b), U = [I, A] | On the list, r is a cell between multimaps (W, ⟦D¹⟧ ▸ A). That is a multimap (W, ⟦D¹⟧, ⟦D¹⟧ ▸ A), with the r-shape after the κ-shape. Its four sides are κ ; a, κ ; b, r_f and r_{f′}, which are the data of m. The direction is the sheet's interchanger with α = κ, β = r. **The two agree** |
| 4 | Arrows into the core from the arrow clause, with the datum | Core([I, A]) | The clause excludes a carrier with the datum, and rightly: a square with a non-invertible filler is no arrow into Core([I, A]). Arrows into it are \|c\| for c of type ≡, and those come from ι being monic. **Nothing stronger is derivable** |
| 5 | A cone that forces its carrier to be a groupoid without the datum | targets that are groupoids | Then U is a groupoid, and every arrow into it is \|c\| already. The clause gives no non-invertible arrow. **Holds** |
| 6 | Streams through the cone A^ℕ = ∀(e : ℕ × X → A) | arrows const_a → const_a | Str ≅ A^ℕ by (lift) both ways and uniqueness at k = 0. Arrows into A^ℕ are maps ℕ × (W ⊗ I) → A, that is all sequences (f_n). That is the value in C, and it agrees with the review of PR 3289. No clause for coinductive objects is used. **Holds** |
| 7 | A false uniqueness for cells into streams, from (lift) at k = 0 with carrier ⊤ ⊗ I | λ = (f_n) | λ is a morphism from a structure on I only if its tail is λ ∘ tl, for tl one of the three endomaps of I (the identity and the two constants). So only constant sequences, or sequences of identities, come from structures on I. (unit) for a coinductive object has only f = 1. **No false uniqueness** |
| 8 | (universal) at → for the identity fibration over ΣM ⊗ I | F = 1_S, S = ΣM ⊗ I, t = 1 | L_→(1) inverts the squares of m at the universal *vertical* arrow of ΣM over ΣM. That parameter is ≅ ΣM, through the identity arrows. Its naturality cells along a parameter arrow (w, w, unit) are degenerate 3-cells, not m(w ⊗ i). So L = ΣM ⊗ I, and Inv(L → E) holds. If the clause also inverted m(w ⊗ i), it would give ΣM × I ≅ ΣM ⊗ I, which is false, since x ⊗ i is not invertible. **Holds, under (R-1)** |
| 9 | (effective) at → over ⊤ with E₀ = ΣM | h = ! : ΣM → ⊤, and h = 1 | Every arrow is vertical. Inv over the parameter inverts x ⊗ i and, through the naturality 3-cell, z ⊗ i. So the ⊗ becomes × ((prod) at n = 2). L is the collage of h, the cocartesian fibration over I that h classifies. The transport is h. **Holds** |
| 10 | (effective) at → over A with a directed 2-cell φ, with E₀ = E₁ = 1_A | h = 1, and h any map over A | h ≅ 1, since both projections are identities. The vertical arrows are identities, so L = A ⊗ I, and its fibration structure is that of 1_{A⊗I}. **Holds** |
| 11 | Fib by lifts: a non-invertible endo-transformation as ℓ over ⊤, through the arrow clause | ΣM → ⊤, γ_x = z | P at the ⟦D¹⟧-points composes the fillers with z, and z ∘ – is not injective. So Inv(P) fails and γ is refused (sheet §7, test (b)). The arrow clause and (lift) at arrows give no other way to state P. **Holds** |
| 12 | (nat) at a morphism h, for c a lift [κ, m] built from entries of Δ | Δ containing κ and m | The targets are over Γ, so T(h) is absent. nat_c(h) is [κ, m] ≡ [κ′, m′], given κ ≡ κ′ and m ≡ m′. That is uniqueness in the arrow clause. **No new strength.** (nat) speaks only of ≡-morphisms, and F1 of §3 stays the restriction for directed cells |
| 13 | (cells) with arrows into [D, X] | [D, X] = ∀(q : W → ℕ, e : D ×_ℕ W → X) | D → ℕ is a fibration, since ℕ is a groupoid. The arrow value is D ×_ℕ (W ⊗ I) → X, so Dⁿ × I → X: pseudo, as Cell(X) = ∐ Map(Dⁿ, X) needs. **Holds** |
| 14 | (img) at a point of ΣM | g₀ : ⊤ → Core(ΣM) = ⊤ | Img = ΣM. Core(ΣM) = ⊤ ≅ G, since the only invertible object of M is 1, with End(1) = {id}. **Holds** |
| 15 | (prod) at n = 2 with a 2-cell in a factor | D² ⊗ I against D² × I | If Inv(□) were read on the components of □ only, the 3-cell z ⊗ i would not be inverted, and P(D², I) ≠ D² × I. Take a map to D³ that sends z ⊗ i to the non-invertible 3-cell. Under (R-1), the naturality 3-cell of □ along the parameter arrow (1, 1, z) of [I, D²] is z ⊗ i, and it is inverted. **Holds, under (R-1)** |
| 16 | (lift) at arrows with r : u ≡ v, where the type of m is ≡ | U the pseudo-equalizer | In C, i ⊗ j is invertible when j is (the free invertible arrow). So the square has an invertible filler, as the sheet types it. **Holds** |

### 9.2 The two readings

- **(R-1).** §4's "Inv(□)" and the `grpd_k` and vertical-square data mean invertibility of a cell between maps out of the parameter object, in the lax hom. That includes its naturality cells of every dimension. Attempts 8, 9 and 15 test it from both sides.
  - (prod) is false without it (15).
  - L_→ does not over-invert under it (8). The naturality cells along the parameter arrows of the *vertical* parameter are degenerate.
  - *In the sheet:* §4 says this at (eqv), as a consequence of the rule.
- **(R-2).** In `reviews/kernel-soundness-prod-and-pullback-check-2026-12-23.md`, the step "invertibility in [A₁, Z] is detected at objects" is about the cartesian hom, the right adjoint of A₁ × –. There it is true. It must not be quoted for lax homs, where ΣM's γ is a counterexample.

### 9.3 Items

| Item | Owner |
|---|---|
| (R-1) in sheet §4 | done, at (eqv). The rule forces this reading, since s and s′ are themselves cells between maps out of the parameter, so it is not a convention |
| (R-2), a wording note in the (prod) review | its author, "Review the conservativity reduction proof" |

## 10. Third attack: the rules of the one-form proposal (2026-12-23, "Check kernel derivations and decidability")

*At the coordinator's request, before the sheet changes. The rules attacked:
- (pairs) (`arrows-into-limits-as-shapes.md`);
- plain (lift), with (unit) at f = 1;
- (nat) by contraction (`morphisms-by-contraction.md` §2);
- the two multimap lines (ibid. §7 and `reviews/multimap-structures-contraction-check-2026-12-23.md`);
- first and last structures, (prod), (img), (cells) and (effective) at ≡ and →, with P(h).

Test objects as in §9: ΣM, I = ⟦D¹⟧, ⊤ ⊔ ⊤, Core([I, A]), the collage of h. Argument level.*

### 10.0 Outcome

- **Nothing false was derived.**
- **One finding, about wording.** The covariance test in (nat)'s side condition has to change polarity at the sources of a cone entry, and not at the sources of an operation of a first structure (10.2). Read uniformly, it admits C := (⊤ ▸ B\A), and then every map has a retraction. This is condition N3 of `decidability-new-kernel.md` §4.8, made precise.
- **One gain.** F1 of §3 does not arise in the contraction form. No rule forms S(k) for a directed cell k between morphisms (10.1, item 11).

### 10.1 Attempts

| # | Combination | Small case | What happens |
|---|---|---|---|
| 1 | (nat) by contraction aiming at ⟦D¹⟧ ≃ ⊤: Δ = (X, x, y : ⊤ → X, a : x → y), σ := υ on I, C := (τ_y → τ_x) | I | The premise would be a cell υ_y → υ_x in I, a cell 1 → 0. There is none, so nothing follows. The rule only carries along h what holds at 1_σ. **Holds** |
| 2 | 0 ≡ 1 by contraction: Δ = (X, x : ⊤ → X), σ := (⊤ ⊔ ⊤, i₀), C := (h ∘ i₀ ≡ h ∘ i₁) or (τ_x ≡ h ∘ i₁) | ⊤ ⊔ ⊤ | Both premises are i₀ ≡ i₁ at 1_σ, which is not available. With target A over Γ instead, an end of type (⊤ ▸ A) cannot use h : A → B. **Holds** |
| 3 | An automorphism used as h: σ := (⊤ ⊔ ⊤, i₀, swap) for Δ = (X, x, f : X → X), h := swap | swap | swap is a morphism σ → σ only if swap ∘ i₀ ≡ i₀, which is false. Without the point, any C that holds at 1 holds at swap. That is true, since the coslice argument gives C on every morphism. **Holds** |
| 4 | An inverse of h by contraction: Δ = (X), σ := A, C := (B ▸ A) or (⊤ ▸ B\A) | A → B any map | The first has a source in B, and the second a contravariant target. Both are refused (note §4). With C := (⊤ ▸ A\B) one gets Λ(h) only. **Holds** |
| 5 | Contraction with Fib data in C: transport the lift α of a fibration along a generic map of the total object | Fib(B → A) | α : T(B) → B has a source T(B) that mentions B, so it is refused. Fibration structures cannot be carried along arbitrary maps, which is right: they are not invariant under them. **Holds** |
| 6 | Contraction with descent in C: generic h : E₀ → B over A, C := (⊤ ▸ G_→(h)) or a cell type between maps into G_→(h) | the collage of h over ⊤ | G_→(h) = (I × E₀) ⊔_{E₀} B is covariant in B, so the target passes. Its points and cells at h are carried from h = 1, where G_→(1) ≅ I × E₀. Nothing false: the conclusion holds in the collage. The inverse maps of (effective)'s Inv entries have sources ι*G_→(h) that mention B, so they are refused. **Holds** |
| 7 | Directed cell inverted through (prod) and (pairs) | I ⊗ I, I × I | (pairs) identifies ⟦D¹ ⊗ D¹⟧ with I ⊗ I, the free lax square, with nothing inverted. (prod) inverts the mixed cell only in P(I, I). Neither speaks of the other's object. × ≃ ⊗ would need Inv of the mixed cell of I ⊗ I itself, and no rule gives that. **Holds** |
| 8 | The Dᵏ line read on both sides: (⟦D¹⟧, ⟦D¹⟧ ▸ A) as a cell in the gap after the first input, and as a cell in the gap before the second | a square in A | The first reading is a lax transformation between maps I → A, and the second an oplax one in the other direction. In Cat_ω, I ⊗ I → A is both, with the roles of the factors swapped. **Consistent** |
| 9 | (pairs) at a carrier with the `grpd_k` datum | Core([I, A]) | Arrows into Core([I, A]) from the derived clause: squares with Inv of the whole arrow, which is the description in C. A square with a non-invertible filler is not one. **Holds** (as `arrows-into-limits-as-shapes.md` §4 says) |
| 10 | (pairs) and arrows into a cone with a source N ×_P X | R-cot⁺: ∀(p : X → I, e : U ×_I X → B) | Its entries are operations, so arrows come from (lift) at W ⊗ I with no clause and no (pairs): (W ⊗ I → I, U ×_I (W ⊗ I) → B). In Cat_ω this is the adjunction q* ⊣ q_* at the object W ⊗ I over I, given exponentiability. **Holds** |
| 11 | (nat) one level up, F1's case: S(X) = X ⊗ A, a directed cell k between morphisms | I ⊗ I | Contraction carries data only along morphisms. A directed cell between morphisms is a morphism into [I, τ], which exists only if the user builds [I, τ] as a Δ-structure. For X ⊗ A with A on the right that needs [I, B] ⊗ A → [I, B ⊗ A], which exists for the cotensor I\– and not for –/I. So the false map of F1 cannot be written. **Holds, and F1's restriction is no longer a separate clause** |
| 12 | (nat) at nested structures: T(B) := μ(Y, nil, cons : B × Y → Y), and T(B) := ∀(e : B ⊗ Y → C) | List(B), B\C | The first is covariant (B in the source of a first structure's operation), and contraction gives List(h)-transport. The second is contravariant (B in the source of a cone entry). If it passed as covariant, then C := (⊤ ▸ B\A) would give a retraction of every h. **See 10.2** |
| 13 | Contraction with ends that pass through mixed types: u := ev ∘ ⟨Λ(1_B), h ∘ a⟩ | Λ(1_B) : ⊤ → B\B | The target of C is B, which is covariant. u is ≡ h ∘ a by β, so the conclusion is the one for h ∘ a. The rule's soundness asks that every term over Δ^σ be natural along morphisms. That is the same claim the old (nat) made for terms over Γ, Δ, whose carrier is also a variable (note §4). **No new strength** |
| 14 | U1 uniqueness against (unit) at f = 1 only: is a map out of μΔ determined when Δ has composite cell ends? | Δ = (X, f, g : X → X, r : f ; g → g ; f) | C := (h_X ≡ [τ]) at (υ, 1) is (unit)⁻¹, so h_X ≡ [τ] for every morphism. A map k with no morphism structure is not claimed to be [anything]. This is right: in C a map out of μΔ is a lift only with its comparison cells. **Holds** |
| 15 | (img) and (cells) under contraction: transport Img(h ∘ g) from Img(g) | g : ⊤ → Core(A) | *Corrected:* Img(g) has L as the base of its sort, and the polarity rule refuses B as a base (`reviews/polarity-of-formers-2026-12-23.md`). So C is refused, although Img is semantically covariant. Its functoriality is a derived map. **Holds (refused, safely)** |
| 16 | (effective) at ≡ under contraction with h : B ⊔_A C → D generic | ΩS¹ | Any C transported is a cell over D natural in h. ΩS¹ ≃ ℤ is about the glued object, which contraction does not change. **Holds** |

### 10.2 The covariance test

Item 12 is the only place where a plausible reading of the text gives a false result. The test that a target T is covariant in B has to read polarity as follows:
- B occurring in a *target* of an entry of μΔ′ or ∀Δ′: same polarity;
- B occurring in a *source* of an operation of a first Δ′: same polarity (List, ⊗, colimits);
- B occurring in a *source* of an entry of a last Δ′: polarity flips (residuals, cotensors A\F with A := B, function sets);
- B occurring in the base of a based sort: refused. There is no uniform semantic answer (`reviews/polarity-of-formers-2026-12-23.md` §0).
A uniform rule such as "B in any source is positive" or "only the outer target counts" admits C := (⊤ ▸ B\A). With p := Λ(1_A) at 1_A, it gives an element of B\A for every h : A → B, so a retraction of every map. In ΣM ⊗ I that is a retraction of ι₀, which does not exist. **The sheet text for (nat) should state these four cases.** This replaces the general wording of N3 in `decidability-new-kernel.md` §4.8.

### 10.3 Items

| Item | Owner |
|---|---|
| State the polarity rule of 10.2 in (nat)'s side condition | "Make the kernel uniform in CaTT style" (sheet text) |
| Drop F1's separate restriction once (nat) is in the contraction form (item 11) | the same |

## 11. Fourth attack: (unit) by contraction, with (nat), (coh′) and (tensor) (2026-12-23)

*At the request of "Make the kernel uniform in CaTT style". The rule: for τ fixed and h : υ → τ generic (first) or τ → υ (last), p : C[[τ]] gives p⟦h⟧ : C, with p⟦[τ]⟧ ≡ p, for any C (`morphisms-by-contraction.md` §8, "(unit) by contraction"). The sheet's (nat) with the polarity rule is PR 3515. Argument level.*

**Outcome: nothing false derived, and no side condition on C is needed** (rows 1, 10–12: there is no generic object, so C is any family over a contractible space). Two points of text are needed, U-1 and U-2 of `decidability-new-kernel.md` §4.9. Both are already true on the sheet and only need to be cited.

| # | Attempt | What happens |
|---|---|---|
| 1 | "Any C" with objects that mention h: C := (⊤ ▸ G_→(h_X)), (⊤ ▸ Img(h_X ∘ g)), (⊤ ▸ (h_X-dependent residual)) | There is no generic object, only the generic morphism, over a contractible space. Transport along a cell of type ≡ is defined for every family (it is (coh′) along k(h) : [τ] ≡ h, which item 2 of the note derives). So objects that mention h are harmless. **Holds** |
| 2 | A morphism used where it is not one: h := a map not over t, in a based first Δ = (X, z : ⊤ → X, p : X → A), with A having two points | The generic h is a morphism over t, and its cell to ! is part of it (sheet: "morphisms are over t"). A map that sends z to the other point is not over t, so it is not an instance. If the rule forgot t, the space would not be contractible, and C := (h_X ∘ z ≡ a₀) would be carried to a₁. **Holds, given U-2** |
| 3 | `grpd_k` on the carrier of a last Δ: Core(Y), h : τ → υ for τ on a non-groupoid W | (lift) needs τ with the datum. So the h are morphisms from structures whose carrier has it, and the space of maps W → Core(Y) over Y is contractible for groupoid W. The cells of h at the datum's entries are cells over a property, so they do not change the space. **Holds** |
| 4 | Lax limits: Δ = (W; a, b : W → A, r : a → b), h : τ → [I, A] | Morphisms have cells of type ≡ at a, b and r. The space of pseudo morphisms into the lax limit is contractible, so the rule never speaks of directed cells between morphisms. **Holds** |
| 5 | (unit) with (nat): carry p⟦h⟧ along a second, directed morphism | (nat) needs C covariant in its generic B. p⟦h⟧ : C, with C over the h of (unit) only, so nothing new. The two contractions commute up to determination, since both agree at ([τ], 1). **Holds** |
| 6 | (unit) with (coh′): two cells k, k′ : [τ] ≡ h of morphisms | Item 3 of the note: both are ≡ to the canonical one by determination, at every level. So no loop is chosen. This is the defect the rule was made for (the loop E of item 4). **Holds** |
| 7 | (unit) at ⊗ with sides (tensor): f : (L, U ⊗ V, R ▸ A) with κ : f ∘ m ≡ σ_m | ⊗ with sides is derived by currying, so its (unit) is (unit) at U ⊗ V → L\A/R. C is carried along the currying equivalence, which is moving by (coh′). The space of such f is contractible by the tensor's universal property. **Holds** |
| 8 | A counting attack: C := (⊤ ▸ ℕ), p := 0. Is p⟦h⟧ a new number for some h? | Determination (item 1) gives p⟦h⟧ ≡ p, since C does not mention h. **Holds** |
| 9 | ⟦D¹⟧ ≃ ⊤ through (unit) at the Dᵏ line: h ranges over f : (⟦D¹⟧ ▸ A) with κ : f\|_{D¹} ≡ α | The space is contractible by the Dᵏ line, and C is carried along ≡ only. Nothing identifies the two ends of I. **Holds** |
| 10 | Types that mention h contravariantly: C := (k ∘ h_X ≡ k′) for k : B-side maps, or C := (⊤ ▸ (Img(h_X))\\A) | C is a family over the space of morphisms, and no object varies. Transport along k(h) : [τ] ≡ h is (coh′) for every family, including contravariant ones. **Holds, and no polarity condition is needed** |
| 11 | Fibration data over h: C := the type of the lift α of a Fib datum on h_X : U → B (source T(h_X)), or the Inv(P) entry | In (nat) these are refused, since their source mentions h. Here they are carried along ≡, which is right: a fibration structure on [τ] gives one on every h ≡ [τ]. **Holds** |
| 12 | Groupoid data over h: C := Inv(ev_k) for an object built from h_X | carried along ≡. Being a groupoid is invariant under equivalence. **Holds** |
| 13 | Both variances: h : υ → τ (first) and h : τ → υ (last), with τ having nested structures in its sources (List, ⊗) | The morphism type uses S(h) := 1⟨h⟩ by (nat) for the nested S. That is covariant by the grammar, so it is typed. The space is contractible in both cases. **Holds** |
