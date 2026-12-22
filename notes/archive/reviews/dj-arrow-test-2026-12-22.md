# Review: (L-inv) as the arrow test (`dj-over-l.md` §16.8)

Independent check, 2026-12-22, of §16.8 (PR 1262).

**Verdict: correct at sketch level, with four fixes.**
- J1: the order of the tensor.
- J2: step 1 is Lemma A itself, generalised from I to Dʲ, after reducing W to globes. It is not a transpose, and Cor. 2.3.24 covers only W = D¹.
- J3: step 3's identification is right, but the induction hypothesis must also cover the boundary generators and the whiskered components.
- J4: the base case n = 1 needs its own argument.

## J1 (order)

The n-cells of the lax functor object [W, Z] are maps **Dⁿ ⊗ W** → Z, with the parameter first. This is the right adjoint of – ⊗ W, which is the transpose used in (L-inv): Dⁿ ⊗ W → Dⁿ_inv ⊗ W. They are not maps W ⊗ Dⁿ → Z, which would be the other cotensor (O / L in round 2's notation). The Gray tensor is not symmetric, so fix the order in step 1.

## J2 (step 1 is Lemma A, generalised)

- **Reduce W to globes.** W ≃ colim Dʲ (cellular, or over Θ/W), so [W, Z] ≃ lim [Dʲ, Z]. Homs of a limit are limits of homs, and by step 2 invertibility in a limit is detected on the factors. So it is enough to take W = Dʲ.
- **The hom formula for W = Dʲ.** Hom_{[Dʲ, Z]}(F, G) is the pullback of the boundary data with the connecting factor [Dʲ, Hom_Z(F s, G t)], where s and t are the source and target vertices of the top generator ω.
  - For j = 1 this is exactly Lemma A (§12.1) and Cor. 2.3.24's oplax line.
  - For j ≥ 2 the proof is Lemma A's. Steiner's rule gives ∂^α(σx ⊗ ω) ∋ σx ⊗ ∂^{(−1)^{|x|+1} α} ω, so every ω-boundary flips under suspension. That holds for an atom ω of any dimension, so Lemma A's Steiner argument goes through with ⟦D¹⟧ replaced by Dʲ.
- **Wording.** Say "Lemma A, with I replaced by Dʲ (same proof)", not "the transpose of Lemma A". Cite Cor. 2.3.24 only for j = 1.
- **Dimension check.** An (n−1)-cell of [Dʲ, H] with H = Hom_Z(Fs, Gt) has top mixed cell of dimension (n − 1) + j in H, i.e. n + j in Z. That is the dimension of c ⊗ ω.

## J3 (step 3's identification): right, with a fuller hypothesis

- **The top mixed cell.** The image of c in the ω-factor is an (n−1)-cell c̃ of [Dʲ, H]. Its mixed cell with the top generator of Dʲ is c ⊗ ω. This is Lemma A's correspondence σx ⊗ e ↔ x ⊗ e, with e replaced by ω.
- **The lower data of c̃.** For the induction hypothesis to apply to c̃, c̃ also needs:
  - *components at the vertices of Dʲ* that are whiskerings of c's components by F and G of ω's boundary, e.g. c_t ∘ F(·) and G(·) ∘ c_s. Whiskering preserves invertibility, so these are invertible by (i).
  - *mixed cells with the boundary generators ω′ ⊂ ∂ω* that are whiskerings of the c ⊗ ω′. These are invertible by (ii).

  So (i) and (ii) for c give (i) and (ii) for c̃. State this explicitly: as written, step 3 mentions only the top mixed cell.
- **The converse.** If c is invertible, its images in all factors are invertible by step 2. So c̃ is invertible, and by induction its mixed cells are, c ⊗ ω among them.

## J4 (base case)

"c is invertible iff it is invertible as an (n−1)-cell of Hom(F, G)" needs n ≥ 2. A 1-cell c : F → G is an *object* of Hom(F, G), where invertibility is not defined. The base case n = 1 is round 2's square argument (Response 2 §2):
- an inverse square has invertible sides;
- transporting along the sides reduces it to a filler with identity sides;
- the inverse equations for the square are then those for the filler.

In house this is a direct computation on Lemma A's pullback at n = 1. Run the induction from n ≥ 2 on top of it.

## Disposition

J1–J4 go to the author thread. With them, (L-inv) is in house modulo Lemma A for Dʲ, which has the same proof as Lemma A. P-cart and C2 then rest only on the cone-collage G-tot (§16.7).
