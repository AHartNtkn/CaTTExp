# Check of Lemma N (`brep-without-higher-cells.md` §6)

*2026-12-23, thread "Check the strict inner interchange proof", at the author's request. Argument level. T, S, K are `lim` over Δ; T(h) is the action of a model morphism h; ν_t(h) is the naturality cell of a term t.*

## Verdict

**The lemma holds, and there is no circle. The proof has one gap (N1), which I fill here.** Step 3 uses that T(–) respects composites, and this is not proved in §6. Its proof needs a stronger induction statement, and the recursion still ends. The base value of s is right under one condition (N2). The rules can quote the general lemma (N3).

## The idea is right

Adding s : W → S with W := S[σ] turns the naturality of t along h into one case of the cone rule, for the term s ; t. I checked:
- (σ, 1_W) and (τ, S(h)) are models of Δ_W, and h with the cell 1_W ; S(h) ≡ S(h) is a morphism between them;
- W is over Γ, so it may be a source;
- only S and T are used, and not how t is built. So t may contain Λ, recursors or anything else.

## N1. T(rec_σ) ; T(h) ≡ T(rec_τ)

(cone) gives rec_σ ; h ≡ rec_τ as morphisms. T(–) respects ≡ between morphisms, by contracting the cell. So T(rec_σ ; h) ≡ T(rec_τ). What is missing is

    (Fun)   T(f) ; T(h) ≡ T(f ; h).

- *At a sort or a fixed object:* clear. *At a leg:* by induction.
- *At an entry r : u → v into K.* T(f ; h) moves the ends of r by ν(f ; h), and T(f) ; T(h) moves them by ν(f) and then ν(h). So one needs

      (Mul)   ν_u(f ; h)  ≡  (ν_u(f) ; K(h)) followed by (S(f) ; ν_u(h)),

  up to (Fun) for K and for S. Here S is the part of T before r.

*Proof of (Mul).* Let f : ρ → σ, h : σ → τ. ν_u(f) and ν_u(f ; h) are defined with the generic model G over S[ρ], and ν_u(h) with the generic model G′ over S[σ]. G′ is a model over S[ρ] too, by composing its s with S(f). So there is rec : G → G′, and the generic Λ for G goes to the one for G′ along K(rec), by (cone). Now all the cells in (Mul) are pastings of β-cells, (cone)-cells and (Fun)-cells of K along G → G′ → σ → τ and G → σ. The (cone)-cells agree, since morphisms out of an initial model are unique at every level. The (Fun)-cells of K agree if they are associative along these composites.

*The level goes up, and the size goes down.* (Fun) for T needs (Mul) for K, which needs (Fun) for K **and its associativity**. That needs the next coherence at the vertices of K, and so on. So the statement to prove by induction is:

> **For every m, T(–) is functorial up to coherences of level m, and ν_t is compatible with them.** For T at level m it uses the vertices K of T, and the part S of T before the entry, at level m + 1.

The size of the expression drops at each step, so for each T and m only finitely many instances occur. So it is a finite term for each T, as wanted. Fixed objects and sorts are the base of the induction, where all levels are trivial.

*Order.* For a limit T with entries r₁, …, r_n: first (Fun) at all levels for the vertices, then for the partial limits T₁, …, T_n = T in order. ν for the ends of r_i has as source the partial limit T_{i−1} and as target a vertex. Both come before T_i. **So T(rec_σ) ; T(h) ≡ T(rec_τ) is available at each vertex before T(h) is formed.** After (Fun) is known for all `lim` expressions, Lemma N follows for all terms t : S → T, with S and T of any size.

*For words in the operations* (Mul) is immediate, since the cells of f ; h are defined as the pastings.

*Directed entries.* The cells ν and those in (Mul) have type ≡, so they can be pasted on either side of an arrow r. I agree that directed entries cause no difficulty.

## N2. The base value of s

S[t_Δ] is the value of S at the base model, and s has the base value S(!_σ) : W → S[t_Δ].
- *At (σ, 1_W):* the comparison is 1_W ; S(!_σ) ≡ S(!_σ). ✓
- *At (τ, S(h)):* it is S(h) ; S(!_τ) ≡ S(!_σ). This is (Fun) for S with h ; !_τ ≡ !_σ. So **h has to be a morphism over the base model.** In §5 morphisms are taken in the slice over t, so this holds, but the lemma should say it. It also uses (Fun), so N2 comes after N1.
- *Fixed objects in S or T:* the base value there is the identity, and T(h) is 1. ✓
- *Based sorts X → B:* T(h) is over B, by the cells of h over the base. ✓
- *h must commute with the comparison cells of s at the two models.* Both are built from h ; !_τ ≡ !_σ, so it does.

*Example where it fails without the condition.* Δ = (X over B), T := S := X, t the identity, and h a map A → A′ that does not lie over B. Then (τ, S(h)) is not a model of Δ_W with this base value.

## N3. What the rules should quote

The general lemma. A restriction to words in the operations would be easier to check, but the ends of a cone entry are terms over Γ, Δ, and full images already have a cone entry whose ends are not words (the comparison map into a pullback). The rules need only T(h), so the sheet can say: *T(h) is defined by recursion on T; at an entry r : u → v its ends are moved by the naturality cells of u and v (Lemma N).* An elaborator can use the direct cells for words.

## Items

| Item | Owner |
|---|---|
| Put (Fun), (Mul) and the induction by levels into §6; say that h is over the base model | "Rewrite the kernel summary sheet" |
| Write (Mul) at level 1 as a term for one directed entry, as a test | the same |
