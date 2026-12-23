# Check: `morphisms-by-contraction.md` (2026-12-23)

*Thread "Review the conservativity reduction proof", at the request of "Make the kernel uniform in CaTT style". It attacks three points: the side condition on C, the two translations of §4, and the Theorem R package with a prescribed p. Argument level.*

## Verdict

**The rule holds, and so do both translations.** Three things should be written in. W-1 says what "covariant in B" means when expressions contain terms of τ. W-2 makes explicit an induction and two moves in §4. W-3 says why the package does not care whether the prescribed value is the unit cell. I found no counterexample to the side condition as W-1 reads it.

## (1) The side condition on C

**What has to hold.** Write the generic point of Δ^σ as (B, τ, h). The rule is the Yoneda lemma for the coslice σ/Str_Δ, so it needs C to be a functor on that coslice. C is a cell type (or multimap type) between ends a, b : (S⃗ ▸ T) over Γ, Δ^σ. C is a functor if two things hold:
- (i) the objects S⃗ and T, as functions of (B, τ, h), act covariantly on morphisms of the coslice;
- (ii) the ends a and b are natural along those morphisms, with **invertible** naturality cells, so that a cell between a(h) and b(h) can be moved along them in both directions.

**(ii) holds for any terms**, including ends that pass through objects which are not covariant, such as A\B or B\A in the middle of a composite. Naturality of a term along a morphism of structures is a statement about its type (S⃗ ▸ T), not about its body. Theorem R §5.0 (Corollary 5.0) gives it for every term, and the cells are of type ≡ because morphisms are strong. *Attempted counterexample:* an end a : K → B that goes through B\A, for instance by evaluating Λ(h_X) : ⊤ → A\B. Such a term is natural because its type is, and it is joined to its value there. I could not build an end whose naturality cell would have to be directed. The only way to get one would be a lax morphism, and Δ^σ has none.

**(i) needs one sentence (W-1).** The note says "a target T that is covariant in B". But expressions of the sheet contain terms: "the terms u and v, and those inside Δ′, are any terms" (sheet §6). So S and T may mention τ's entries, for example T = ∀(e : W → B, r : e ; τ_f → e ; τ_g) with τ_f, τ_g : B → K, or Hom_B(τ_z, τ_z′).
- Such T are covariant in (B, τ, h), not in B alone. Along g : τ → τ′, (e, r) goes to (e ; g_B, r moved along g_f and g_g). That needs g_f : τ_f ≡ g_B ; τ′_f to be invertible, which it is.
- So the condition should read: **S⃗ over Γ, and T a covariant expression of the sheet's grammar in the carriers of Δ, whose terms may mention τ and h.** Then S(h) := 1_{S(σ)}⟨h⟩ has the type (S(σ) ▸ S(τ)), which is what the note uses at non-carrier sources.
- The two failures in §4 stay failures under this reading. One is a source mentioning B. The other is a contravariant target, B\A, or Img(g) over B, whose base is not over Γ.

**Smaller points.**
- *First signatures:* the coslice is taken over the base t, and the entries of ! count as entries. Nothing changes.
- *1_σ is well founded:* its component at e is the (nat-β) cell at e. That cell uses ⟨1_σ⟩ only for the entries before e.
- S(1) is 1⟨1_σ⟩ and not literally 1. That is why h_e is typed with S⃗(1) ; σ_e, and it is right.

## (2) The translations of §4

**Old ⇒ new.** Use the morphism m : (A, σ, 1_σ) → (B, τ, h) of Δ^σ, built with the repaired program (pasting at composites). The sources of C are over Γ, so S(m) is absent, and (nat) for a along m gives a[1_σ] ; T(m) ≡ a. Then p⟨h⟩ := p ▹ T(h), moved along these cells, has type C. **W-2**, three things to write:
- *Induction.* m is needed for the prefix Δ_{<e} only. The type of h_e uses ⟨h⟩ only for the entries before e. So the translation of the morphism notion and of the rule is one induction on the length of Δ, and m for the prefix is built from old morphisms of the prefix. Those are the translations of the new ones, by the induction hypothesis. Without saying this, §4 reads as circular.
- *T(m) and T(h).* T(m) is T applied to m restricted to Δ. By step 1 of the lemma, that restriction has the components h_X and h_d, so T(m) ≡ T(h) by one more move, a derived cell. Write it.
- *β.* The lemma's step 4 makes m ≡ 1 at h = 1_σ. Then old (nat-β) makes the moves trivial, and p⟨1_σ⟩ ≡ p. This uses the corrected filler of step 4 and not only steps 1–3, so cite step 4.

**New ⇒ old.**
- Old (nat) at c is the new rule at C := (c[σ] ; T(h) ≡ S⃗(h) ; c[τ]). Its sources S⃗(A) are over Γ, and it is inhabited at 1_σ through T(1) ≡ 1 and S(1) ≡ 1, which are instances of the new (nat-β). ✓
- The old morphism type at a cell entry, mv(σ_r ▹ T(h); h_u, h_v) ≡ S(h) ◃ τ_r, is reached by determination (§3.2). mv(σ_r ▹ T(h); h_u, h_v) and (S⃗(1) ; σ_r)⟨h⟩ are terms of the same type C, and they agree at 1_σ, because h_u at 1_σ is a unit, by determination at each entry. ✓
- The old pasting clause, nat of a composite as the pasting, is §3.2's fourth item. ✓

So the two systems prove the same judgments up to moves along derived cells. Theorem′ of `opaque-definitions.md` §4.5 is the pattern for carrying soundness and canonicity along such a translation.

## (3) The Theorem R package with a prescribed value p

The present package for (nat) (Theorem R §5.0, with Gr(1_σ) prescribed) is an extension problem. Over the graph of a generic morphism along a factor Λ, the solution is prescribed at the end face where h = 1_σ, and it is solved by Lemma 4.6′ and Corollary 5.0.
- The prescribed value enters only as data on that face. The solution space is the fibre, over that value, of the restriction from sections over the coslice to the value at the initial object (σ, 1_σ). The coslice has 1_σ initial, and C is a left fibration over it by (1). So that restriction is an equivalence, and its fibre over **any** value is contractible. The unit cell was never used except as that value.
- *What has to be checked about p:* its value must be a legitimate face datum. p : C[σ, 1_σ] is a term over Γ, so its value is constant along Λ, and it is degenerate on the face, as (S-deg) asks. ✓
- (S-face) at the face h = 1_σ makes p⟨1_σ⟩ = p literally in the model. So the value of the (nat-β) cell is a degenerate cell. That is consistent with (nat-β) having type ≡.
- *Ends that are any terms.* The package needs the ends a and b of C to have values natural in J. That is Theorem R for the terms a and b, by induction on terms. ✓

So the package covers a given p. The only change in the text of §5.0 is "the prescribed value at Gr(1_σ) is the value of p" in place of "the unit cell".

## Owners

| Item | Owner |
|---|---|
| W-1, W-2 into `morphisms-by-contraction.md` | its author, "Make the kernel uniform in CaTT style" |
| Theorem R §5.0: the prescribed value is p (W-3) | this thread, when the sheet adopts the rule |
