# Reading of §§16 and 17 of `sketched-rows-written-out.md` (C23, C16, D23, D16, D13, C20, C10)

*2026-12-23, "Get the groupoid core by comprehension", at the coordinator's request. §§18 and 19 are read by "Rewrite the kernel summary sheet". I read each step against today's sheet and each statement against its source. The sources are Street ([arXiv:1112.0094](https://arxiv.org/abs/1112.0094)), Pstrągowski ([arXiv:1411.6691](https://arxiv.org/abs/1411.6691)) and Buckley ([arXiv:1212.6283](https://arxiv.org/abs/1212.6283)).*

## Verdict

**Propositions 39, 40 and 42 to 46 and Theorem 41 hold.** I found no error. There are four small points, P39-1, P41-1, P45-1 and P46-1, and all are written into the note in the same PR. They are a missing sentence and three citations or precisions. The two places I was asked to press, Theorem 41 step 2 and the family R of Proposition 46, both go through.

## Proposition 39 (Street's adjunction cores)

- *Against the source.* Street's core (Definition 1) is a pair of object functions with a family of isomorphisms π, and no naturality. His Theorem 2 says that a core extends to an adjunction, uniquely, iff (3.1) or (3.2) commutes.
  - (3.1) says π(g f) = U_{AB}(g) · π(f), with U_{AB}(g) := π(g α_A). That is (N).
  - (3.2) is the dual, which the note names.
- *What the note adds.* U and F are maps of cores, and π lies over Core(X) × Core(A). That is the univalent reading, and it is needed for "U g = the given U on isomorphisms".
- *The proof is correct.* U 1 = 1, and U(h g) = U h · U g by (N) at f = g α_a. On isomorphisms it is the given U, and then (N) is naturality in a.
- **P39-1.** One sentence was missing: the F given by Theorem A agrees on isomorphisms with the given F. That holds because π is natural over Core(X). Without it, "extends" is not shown. Written in.

## Proposition 40

I recomputed it:
- e e = e, by naturality of η and ε and one use of εf · fη = 1.
- (e f) · η = η, so ε′f · fη′ = 1.
- u′ε′ · η′u′ = r e i = 1, using the interchange of r with ε and of i with η.
- An invertible idempotent is 1.

Correct.

## Theorem 41 (biadjunctions become coherent)

- *Against the literature.* This is Gurski's strictification (Gurski, *Biequivalences in tricategories*, TAC 2012), in the form that Pstrągowski states for dual pairs (Theorem 2.7 there). If one swallowtail equation holds, so does the other, and for any first cusp cell there is exactly one second one with both. The theorem is the same statement for a 1-cell f of any 3-category. **P41-1.** The row gave no source. These two are now cited.
- *Φ is an equivalence.* ΨΦ ≅ 1 by s, and ΦΨ ≅ 1 by t, each after an interchanger.
- *Step 1.* Φ(εf · fη) = gεf · gfη · η and Φ(1_f) ≅ η. The target cell (t f) ∘ (gfη · η ≅ ηgf · η) has this source and target. Φ is fully faithful, so it has exactly one preimage, which is invertible. "Φ(s′) is this cell" is the first swallowtail equation, written in Φ's form.
- *Step 2, which I was asked to press.*
  - With p = g and q = 1_a, Φ(ε · fgε · fηg) = gε · gfgε · gfηg · ηg. The interchanger ηg · T ≅ gfT · ηg, for T = gε · ηg, gives the identification with T T.
  - Under it, Φ(ε · f t) = gε · gft · ηg goes to T t, by the naturality of the interchanger in the 3-cell t.
  - Φ(ε · s′g ∘ interchange) is Φ(s′)g after gε, which is (t f g) ∘ (interchange). By step 1 it goes to t T.
  - Then t ∗ t = t ∘ (T t) = t ∘ (t T) is the interchange law in the hom 2-category Hom(a, x), and t is invertible.
  - Both cells are taken to T T by the *same* identification, so faithfulness of Φ applies. The step is correct.
- *Step 3.* g is locally an equivalence, and so is composition with ηp, so Φ is an equivalence. Its essential surjectivity at 1_g gives ε and t. ε is an equivalence because g reflects them. Then s is the preimage from step 1. Correct.
- *The remark for higher cells.* Each choice is a fibre of an equivalence, so the data form a contractible groupoid. Together with Theorem 1 of `last-literature-rows.md`, which I read earlier, that gives the higher coherences.

## Proposition 42 (two forms of coinductive invertibility)

- *Left to right* is immediate.
- *Right to left.* P is the largest system of ω-equivalences, which the note takes as "all maps from E".
  - The cell (g then d) → 1 is r after l after the inverse of r, all whiskered, and all in P by Propositions 3a and 3b.
  - So P itself is a two-sided system, coinductively, and "merely" is right because of the choices.
- *The remark that the data differ is right.* It is the difference between quasi-inverses and bi-invertible maps (HoTT book §§4.2–4.3).

## Proposition 43 (homs of a functor category)

- *The lax case.* The definition of the lax end is chosen so that maps into it are maps A → [ΣZ, C] with ends f and g. The content is the step through the two residuals of ⊗: a map ΣZ → [A, C] with fixed ends is a map A → [ΣZ, C], on the side that belongs to [A, C]. Correct.
- *The case of × and an (∞,1)-category C.* This is Gepner, Haugseng and Nikolaus, *Lax colimits and free fibrations in ∞-categories*, Proposition 5.1: natural transformations as an end over the twisted arrow category. The note derives it from §11.3 and Theorem 11 of `literature-rows-written-out.md`. Correct.

## Proposition 44 (the comma as a functor of lax triangles)

The directions check out:
- φ_x : f′(a x) → f x, then h, then ψ_y : g y → g′(b y), gives an object of f′ ↓ g′.
- M is covariant in both slots, and pasting is composition in Hom_𝔹(Z, C).
- With (lift) and Theorem A in the other variance, this gives the functor.
- The closing remark, that triangles with φ and ψ the other way do not act, is right: the composite would not typecheck.

## Theorem 45 (framed bicategories)

- *The squares of a conjoint.* By Lemma 4 of `objects-from-their-squares.md`, a square f → f′ over (v, w) is a cell f · j w → j v · f′. So the squares of a conjoint are the cells 1_x → jv · v^\* and v^\* · jv → 1_y, in arrow order. That is a unit and a counit with jv the left adjoint, and the two laws of a conjoint are the triangle equations. Correct.
- **P45-1, against the literature.** This is Shulman's comparison of framed bicategories with Wood's proarrow equipments (*Framed bicategories and monoidal fibrations*, [arXiv:0706.1286](https://arxiv.org/abs/0706.1286), Appendix C). There j is bijective on objects. Here it hits every object merely, which is the univalent form of the same thing. The row gave no source, and it is now cited with this difference stated.

## Proposition 46 (fibred bicategories)

- *Variance, which I computed directly.* Take F : B → 2Cat, covariant in arrows and in 2-cells.
  - In its Grothendieck construction, an arrow (e, f) → (e₁, …) is a g : F(f)e → e₁, and a cell over β : f ⇒ f′ is g ⇒ g′ ∘ F(β)_e. So cells lift with a given *target*: the homs are *cartesian* fibrations, and the arrows have cocartesian lifts. That is (a) and (b).
  - Buckley's Definition 3.1.5 has cartesian arrows and local fibrations. It classifies B^{coop} → Bicat, his Theorem 3.3.12. That is the variance the note gives for the source, so the two agree.
- *From Fib⁺.* β_! comes from α as a functor on T E. The cells over β of the form g′ ∘ β_! are exactly the cartesian ones. Whiskering keeps them, by functoriality of α and naturality of β_!. Correct.
- *The family R, which I was asked to press.*
  - The action of (n, b, σ) at (m, k) is the cartesian lift, with target m n, of kσ : k b f₀ ⇒ k f pn = p(m n). It exists by (b). That it is functorial in (T E)ᵒᵖ, and covariant in e₁, needs cartesian cells to be closed under whiskering on *both* sides, which is (c), and under composition, which (b) gives.
  - The homs are 1-categories, so the choice of lifts coheres with no further data. R is a family whose fibres are categories, and Theorem A of `pointwise-kan-extension.md` holds "for any family" (its §2).
- **P46-1.** R((e, f), e₁) ≃ E(f_! e, e₁) needs "cocartesian" in (a) in its 2-dimensional sense. That means an equivalence of hom-*categories* E(f_! e, e₁) ≃ E(e, e₁) ×_{B(pe, pe₁)} B(x, pe₁), not only a bijection on arrows. That is the sheet's definition by homs, so the proof is right. But Buckley needs this separately, and a reader coming from 1-categories would not. Written in as one sentence.
- *The last statement* is Theorem 2 of `directed-classifier.md`. Its homs are Fun(F_k, F_{k′}), which are 1-categories. Correct.
