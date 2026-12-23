# Effective quotients, the Yoneda lemma and Kan extensions, from the new fibrations

*2026-12-23, "Extend classifiers and fibration colimits". Argument level, unchecked. Fibrations are (E, p, α, a, Inv(α·ρ)). Maps "preserving transport" are those h with Inv(c_h), where c_h := α′ · Th · ρ (`reviews/cocart-as-comma-algebras-check-2026-12-23.md` §3). Descent is (DESC-po) and (DESC-lax). (U1) is §1 of `universality-new-kernel.md`.*

> **§§2–3 checked** (`reviews/yoneda-kan-check-2026-12-23.md`): right for maps. For cells the homs must be the pseudo ones, since both statements are false for lax cells (Y1, K1). Two steps to write out (Y2, K2). **All four points are applied below.**

## 0. Answers

| Row | Answer |
|---|---|
| Quotients of sets are effective | **Yes, for every equivalence relation**, without (DESC-trunc): the family is built together with the quotient, one stage at a time, by descent at ≡ and recursion on ℕ (`descent-and-what-it-gives.md` §4.10, checked in `reviews/homs-of-glued-objects-check-2026-12-23.md` and `reviews/u1-and-effective-quotients-check-2026-12-23.md` §3). My earlier "general: no" is withdrawn; §1 below is kept as the decidable special case. |
| The Yoneda lemma | **Yes, with no descent.** It is the free-algebra property of a ↓ C, from the data alone (§2) |
| Left Kan extension is the Kan extension | **Yes, modulo one unwinding** (§3). It uses (U1) at the cartesian variance and localisation as a finite pushout, and nothing at index dimension ≥ 2 |

## 1. Quotients

Let A be a set, R ⇉ A an equivalence relation with propositional fibres, C := coeq(R ⇉ A), and Q := ‖C‖₀.

*What descent gives.*
- (DESC-po) over C glues the family x ↦ R(x, –). The transport along r : x ~ y is the equivalence R(x, –) ≅ R(y, –) given by symmetry and transitivity.
- (U) at index dimension 1 gives its total space.

But the homs of C are free words in R (`descent-and-what-it-gives.md` §3, Theorem 2), so effectiveness is false for C itself. The statement is about Q.

*What is missing.*

> **(DESC-trunc)** A fibration over C whose fibres are n-types extends to ‖C‖_{n+1}, uniquely.

Applied with n = −1 to x ↦ R(x, –), it gives a family over Q. Encode–decode then gives q x ≡ q y ⇒ R(x, y).
- *Sound* in Cat_ω and in every ∞-topos model: n-truncated maps into X are classified by an (n+1)-truncated object, so they factor through ‖X‖_{n+1}.
- *Finite arity:* C, a numeral n, F : Fib(C), and the evidence that its fibres are `trunc n`.
- *Not derivable from (DESC-po) and (DESC-lax)* as far as I can see. ‖C‖_{n+1} is not a finite gluing of C, because its entry fills every loop, so the source depends on C. Its universal property gives maps out into truncated objects, and a fibration is not such a map (there is no universe). This is the same diagnosis as `descent-and-what-it-gives.md` §4.
- *Why the obvious route fails.* For propositional fibres, transport along every loop is the identity (a prop has one endomap), so the family "kills" exactly what truncation kills. Turning that into an extension needs a descent statement along the truncation map, like (DESC-loc) for localisations. Truncation collapses cells. It does not invert them, so (DESC-loc) does not apply as stated.

**Update:** (DESC-trunc) is not needed for quotients. `descent-and-what-it-gives.md` §3.10 proves effectiveness for every equivalence relation from (DESC-po), by stages over ℕ (checked, `reviews/homs-of-glued-objects-check-2026-12-23.md`). The paragraph below is superseded.

**So:** decidable relations (which covers ℚ) need nothing. A general R needs (DESC-trunc) as a third descent operation. That is only worth adding if a wanted result needs a non-decidable R, the reals as Cauchy sequences being the example in `descent-and-what-it-gives.md` §4. I propose no rule.

## 2. The Yoneda lemma

Let C be an object and a : ⊤ → C. Put T := the lax comma monad over C, so a ↓ C = T(a), with algebra μ.

> **Yoneda.** For every fibration (E, α, a_E, Inv) over C, restriction along η : ⊤ → a ↓ C,
>
>     Map^pres_{/C}(a ↓ C, E) → E_a,    φ ↦ φ η,
>
> is an equivalence. Its inverse is g ↦ α ∘ T g.

*Proof.*
- *The hom (Y1).* Map^pres_{/C}(a ↓ C, E) is the object whose W-points are preserving maps W × (a ↓ C) → E over C, with the **cartesian** product W × (a ↓ C) = T(W × ⊤ → C). It is a sub-object of the pseudo hom. With lax cells (W ⊗ (a ↓ C)) the statement is false: over ⟦D¹⟧ with fibre ⊤ over 0, a lax cell can carry a 2-cell that restriction to E_a forgets (check Y1). So the lemma is stated for every parameter: for every X → C, composition with η gives an equivalence between preserving maps T(X) → E over C and all maps X → E over C.
- (T(A), μ) is an algebra in the repaired sense: μ η ≅ 1, and μ·ρ is invertible. Both are cells between squares in the lax comma that have the same components, so (lift) and (unit) at an arrow into a limit give them (sheet §6; `reviews/wanted-rows-against-present-rules-2026-12-23.md` §4).
- α T g η = α η g ≅ g, by naturality of η and the unit a_E.
- *α ∘ Tg preserves transport (Y2).* T²g commutes with ρ, so c_{α∘Tg} is c_α := αTα · ρ_{TE} at T²g, the comparison of α ∘ Tα with α ∘ μ. It is invertible by the lemma αTα ≡ αμ (`reviews/descent-from-algebras-check-2026-12-23.md` §2: it is inverse to α applied to (ℓ_f, 1, 1), from Inv(α·ρ) alone).
- Conversely, for φ preserving transport, Inv(c_φ) gives α ∘ Tφ ≅ φ ∘ μ. So α T(φ η) = α Tφ Tη ≅ φ μ Tη ≅ φ, since μ Tη ≅ 1 is again a coherence of the comma.
- Both comparisons are invertible cells natural in their arguments, so this is an equivalence of objects. At a parameter W it is the statement for X = W × ⊤, as above. ∎

*Uses:* the data of a fibration, the coherence rule, and nothing from descent. For *all* maps out of a ↓ C the statement is false. "Preserving transport" is what Yoneda needs, as in Gepner–Heine (2607.18418, Thm 4.5.6, Fun^cocart(Env a, E) ≃ E_a). The row "**T**, already to state it" in `wanted-results.md` is therefore answered by fibrations as data. The ability to state it is what was missing, and the data provide it.

## 3. Left Kan extension

> **2026-12-23, the construction to use.** The text below inverts W on V ⊗ I, and its step 3 (K2) then uses (C2)⁻, so descent at →. The following form needs no descent. It is by "Find unbiased rules for the kernel" (`reviews/kan-families-without-descent-check-2026-12-23.md` §2), read by "Verify the repaired inner interchange proof", holds.
>
> Let V₀ := T_A E, with points (e, u : p e → a′), over B by f a′. Let w₀ : V₀ ⊗ I → T_B(E) be the arrow (e, f u) → (u_! e, 1), over B by the projection. **L is the pushout of T_B(E) ← T_B(V₀ ⊗ I) → T_B(V₀)**, along the map of fibrations that extends w₀ and along T_B of the projection.
> 1. L is a fibration and the pushout in Fib(B), by Proposition B of `lost-results-still-wanted.md`.
> 2. By 1 and Yoneda, maps of fibrations W ⊗ L → F over B are a map g : W ⊗ E → F over B, a map W ⊗ V₀ → F over B, and a cell of type ≡ between their restrictions to W ⊗ V₀ ⊗ I. The first restriction is the comparison c_g up to an invertible cell (§3.1 at v = 1).
> 3. So the last two items say that c_g, as an arrow between maps out of W ⊗ V₀, is the constant one on its source up to ≡. By (eqv) this is Inv(c_g), a property. So maps W ⊗ L → F are the maps W ⊗ E → f*F of fibrations over A. ∎

*The first form, with V ⊗ I:*

Let f : A → B, and let E → A be a fibration.

*The object.*
- L := (E ×_B [I, B]) [W⁻¹], the free fibration on E → B, localised at W, the family of cells (ℓ^E_u, 1) : (e, g ∘ f u) → (u_! e, g) that compare E's own transport with the comma's.
- The localisation is a finite pushout along V ⊗ I → V (`pushout-homs-operation.md` §1).

*The claim.* L is a fibration over B, and preserving maps L → F over B correspond to preserving maps E → f*F over A.

1. *Free part.* By §2 with a parameter, preserving maps T_B(E) → F over B are the same as maps E → F over B, which are the same as maps E → f*F over A.
2. *Localisation.* A preserving φ : T_B(E) → F inverts W iff the corresponding g : E → f*F preserves transport. This is written out in §3.1.
3. *L is a fibration.* α_L must come from μ. Maps out of L ×_B [I, B] are computed by (U1) at the cartesian variance: L ×_B [I, B] → L is the base change of the source map [I, B] → B, which is a cartesian fibration, and L is a pushout. So L ×_B [I, B] is the corresponding pushout, and μ descends because it respects W, which is associativity in the comma. *Precisely (K2):* the middle corner of that pushout is (V ⊗ I) ×_V P with P := V ×_B [I, B], not P ⊗ I. (V ⊗ I) ×_V P → P is the localisation at the I-direction, by (U1)⁻ for V ⊗ I → V. μ sends (w_{u,v}, v′) to w_{u, v′v}, which L inverts, so (V ⊗ I) ×_V P → T_B(E) → L factors uniquely through P. Details in `reviews/yoneda-kan-check-2026-12-23.md` K2. The unit and Inv(α_L · ρ) are inherited.

*Uses:* §2, (U1)⁻, localisation as a finite pushout. Nothing at index dimension ≥ 2, so the expensive part of `universality-new-kernel.md` is not needed here either. That confirms the verdict there.

### 3.1 The unwinding: φ_g inverts W iff Inv(c_g)

**Notation.**
- g : E → F is a map over B, equivalently E → f*F over A.
- φ_g := α_F ∘ T_B(g) : T_B(E) → F is its free extension. It preserves transport by the lemma αTα ≡ αμ (Y2, §2).
- For a cell u : pe → a′ of A and v : f a′ → b of B, W has the component w_{u,v} : (e, v ∘ fu) → (u_!e, v) in T_B(E). Its E-part is ℓ^E_u, its B-part is 1_b, and its comma cell is the identity. W is the whole family over V := E ×_A [I, A] ×_A f*[I, B].
- c_g := α_F · Tg · ρ_E : α_F ∘ T_A(g) ⇒ g ∘ α_E is the comparison. Its component at (e, u) is the factor (fu)_!(g e) → g(u_! e) of g ℓ^E_u through ℓ^F_{fu}.

**Computation.**
- In T_B(F), the cell (g ℓ^E_u, 1_b, 1) : (g e, v ∘ fu) → (g u_!e, v) is μ applied to the T²_B(F)-cell whose inner part is t := (g ℓ^E_u, 1, 1) : (g e, fu) → (g u_!e, 1) and whose outer part is v.
- So φ_g(w_{u,v}) = α_F μ(t, v) ≅ α_F(T α_F)(t, v), by the invertible cell α_F μ ≅ α_F T α_F (`cocart-as-comma-algebras.md` §2.3; in the repaired data this is α_F · ρ conjugated by a).
- That equals α_F(α_F(t), v) = v_!(α_F(t)).
- And α_F(t), composed with a_F, is c_g at (e, u), since t = T_B(g)(ρ_E(e, u)).

So φ_g(w_{u,v}) ≅ v_!(c_g(e, u)), naturally in (e, u, v), with the identification a whiskering of fixed invertible cells.

**(⇐)** If c_g is invertible, then so is v_!(c_g(e, u)) = α_F(c_g(e, u), 1_v), because α_F is a map. So φ_g inverts W.

**(⇒)** If φ_g inverts W as a family over V, restrict along v = 1, i.e. along T_A(E) → V. This gives Inv(1_!·c_g), and 1_! ≅ 1 by a_F, so Inv(c_g). ∎

**Passing to L.**
- Preserving maps out of L correspond to preserving maps out of T_B(E) that invert W. For cells the homs are the pseudo ones, as in §2 (K1): a cell out of L is a cell out of T_B(E) between W-inverting maps *whose square along W is invertible*. With lax cells the statement is false (T = ⟦D¹⟧, V a point: a lax cell between constant maps is two arrows with a 2-cell; a cell out of L = ⊤ is one arrow).
- Invertibility of such a cell is reflected, because its inverse is again a cell between W-inverting maps.
- With §3 steps 1 and 3 this gives f_! ⊣ f* on fibrations with preserving maps: Lan_f E = L. ∎
