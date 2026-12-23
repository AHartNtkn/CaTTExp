# Morphisms of structures by contraction: no program for their type

*2026-12-23, "Make the kernel uniform in CaTT style". Question of "Prove SUB's binder laws", from the Rocq port: the clause for h_u at a composite needs a chain of coherences in dimension ≥ 2, so a naturality engine in the trusted text. Can h_u be nat_u(h) in every case? Argument level. §§1–5 are **read** (`reviews/morphisms-by-contraction-check-2026-12-23.md`; decidability: `decidability-new-kernel.md` §4.8) and on the sheet. §7 is read too (`reviews/multimap-structures-contraction-check-2026-12-23.md`, with its addition U1: outside the two lines (unit) is stated at f = 1 only) and on the sheet. Soundness: `reviews/morphisms-by-contraction-soundness-2026-12-23.md`.*

*A second reading of §§0–5 (`reviews/morphisms-by-contraction-reading-2026-12-23.md`) agrees, and adds P1: composition of morphisms, p⟨f ; g⟩ ≡ p⟨f⟩⟨g⟩ and S(f ; g) ≡ S(f) ; S(g) are not written here. They follow by one induction on the entries, through determination over Δ^τ. The sheet uses them in "nat_c(f ; h) is the composite", in "Change of structure" and in Lemma U. Owner: this thread.*

## 0. Answer

1. **Not with the rules as they stand.** The pasting clause is what makes nat_d(h) ≡ h_d provable (`reviews/theorem-r-new-packages-check-2026-12-23.md` §6). With h_u := nat_u(h) at composites the gap found there returns, also if h_u stays h_d at entries (§1).
2. **The clause and the whole program can go if (nat) is stated in the form of the coherence rule** (§2): a morphism h out of σ may be *contracted* to 1_σ, as a cell c : u ≡ y is contracted to refl_u. Then h_u, mv, the recursion for T(h) and the recursion for the unit cell all leave the trusted text.
3. The new form has the strength of the old one (§4). (nat) and (nat-β) are instances of it, and that (nat-β) determines nat is one more instance.

## 1. Why nat_u(h) alone does not do

Let Σ = (X, s : X → X), and let h : σ → τ have the component k : σ_s ; h ≡ h ; τ_s. Is nat_s(h) ≡ k? The proof applies (nat) along the morphism m : 1_σ → h of structures of Σ_σ = (X, t : X → X, g : A → X, k : σ_s ; g ≡ g ; t). The component of m at the entry k compares two cells whose end g ; t was moved along m. By the pasting clause that move is k itself, and m exists. If the move is nat_{g;t}(m), then m exists only if nat_{g;t}(m) ≡ k up to units, which is the question again, for the composite g ; t in place of s. "h_d at an entry" does not help, because g ; t is not an entry.

I know no countermodel, and in the intended models the statement is true. But without it, uniqueness of [σ] at the entries is not available. So one would have to add nat_c(h) ≡ t for every candidate t that is right at 1_σ. §2 has this as a case.

## 2. The rule

Let Δ be a signature over Γ and σ a structure of Δ over Γ, with carriers A. Write **Δ^σ** for the entries (B, τ : Δ[B], h : σ → τ), a generic morphism out of σ. Let C be a type over Γ, Δ^σ, of multimaps or of cells (→ or ≡) of any dimension between multimaps, **with all sources over Γ and a target T that is a covariant expression in the carriers B, whose terms may mention τ and h**.
```
(nat)      p : C[σ, 1_σ]           ⟹    p⟨h⟩ : C                 for the generic morphism, and so for every h : σ → τ
(nat-β)                            ⟹    p⟨1_σ⟩ ≡ p
```
In words: *to give a cell for every morphism out of σ, give it at the identity.* This is (coh′) and (coh-β), with the pair (τ, h) contracted to (σ, 1_σ) in place of (y, c) to (u, refl_u). The side condition is new: contraction along a cell of type ≡ allows any C, and contraction along a map needs C to be covariant. The ends of C are any terms.

*Three precisions* (from `decidability-new-kernel.md` §4.8, which finds the rule decidable, with unique types).
- C is displayed in the term, like the type of a coherence. The type of p does not say which occurrences of A and σ become B and τ.
- S⃗(1) below is the substitution instance S⃗(h)[1_σ], which is 1_{S(A)}⟨1_σ⟩ and not an identity, except at a carrier.
- The target T is an expression of the grammar of sheet §6 in the carriers B, or a linear expression N ×_P X. The terms in it may mention τ and h, as for ∀(e : W → B, r : e ; τ_f → e ; τ_g), which is covariant in (B, τ, h) because g_f is invertible for a morphism g. The test is syntactic.

**Morphisms.** h : σ → τ has a map h_X : A → B for each carrier, and for each entry e with sources S⃗, *operation or cell, of any dimension*, one cell
```
h_e : (S⃗(1) ; σ_e)⟨h⟩ ≡ S⃗(h) ; τ_e
```
where ⟨h⟩ is the rule for the entries before e. S(h) := h_X at a carrier, S(h) := 1_{S(A)}⟨h⟩ : S(A) → S(B) at any other covariant expression, and at an object over Γ nothing is composed. For cells, S(h) ; τ_e is the whiskering S(h) ◃ τ_e.

*Typing.* 
- At an operation, C is (S⃗(A) ▸ T(B)).
- At a cell r : u → v, C is S⃗(h) ; u[τ] → S⃗(h) ; v[τ], over the entries before r. The sources S⃗(A) are over Γ and the target is T(B). At 1_σ this is the type of S⃗(1) ; σ_r. So **(S⃗(1) ; σ_r)⟨h⟩ already has the ends of S⃗(h) ; τ_r. Nothing has to be moved,** whatever u and v are, and no h_u or h_v occurs. For r : u ≡ v it is the same with ≡.

**The identity 1_σ** has 1_A at the carriers, and at e the cell (S⃗(1) ; σ_e)⟨1_σ⟩ ≡ S⃗(1) ; σ_e, which is (nat-β). No unit cell has to be computed.

**It is well founded.** The type of h_e uses the rule, 1_σ and S(h) for the entries before e only. So one recurses on the length of Δ, and never on the terms u, v or on S and T. The checker substitutes (σ, 1_σ) in C and compares with the type of p syntactically.

*Example, dimension 2.* Δ = (X, f, g : X → X, r : f ; g → g ; f). For h the entries f, g give h_f : (1 ; σ_f)⟨h⟩ ≡ h ; τ_f and h_g. Then h_r : (1 ; σ_r)⟨h⟩ ≡ h ; τ_r, both of type h ; (τ_f ; τ_g) → h ; (τ_g ; τ_f). The old clause needed one coherence for each argument here, and for horizontal composites in dimension 2 an interchange for each.

## 3. What follows

1. **The old (nat).** For c : (S⃗ ▸ T) over Γ, Δ, take C := (c[σ] ; T(h) ≡ S⃗(h) ; c[τ]). At 1_σ it is inhabited by a unit coherence contracted along T(1) ≡ 1 and S(1) ≡ 1, which are (nat-β). For a cell c take C := ((S⃗(1) ; c[σ])⟨h⟩ ≡ S⃗(h) ; c[τ]), at 1_σ by (nat-β). The old (nat-β) is (nat-β) here.
2. **Determination.** Let t, t′ : C over Δ^σ with q : t[1_σ] ≡ t′[1_σ]. Then t ≡ t′, by the rule at the type t ≡ t′, which has the same sources and target. *In particular:*
   - 1_A⟨h⟩ ≡ h_X at a carrier, so the convention for S(h) there is harmless;
   - p⟨h⟩ ≡ p ; T(h) for p : (S⃗ ▸ T(A)), since both are p at 1_σ. So h_d gives the usual σ_d ; T(h) ≡ S⃗(h) ; τ_d, and conversely;
   - nat_d(h) ≡ h_d;
   - nat of a composite is the pasting of the nat of its parts, for every way to write that pasting. So the old h_u is a derived cell, and so is every chain of interchanges;
   - the old T(h), the lift [–] of the structure moved along h, is joined to 1_{T(A)}⟨h⟩.
3. **Opaque definitions.** The type of a morphism no longer reads the form of u. So it commutes literally with unfolding, and the transports ϑ of `opaque-definitions.md` §4.5 are not needed.
4. **Arrows into a limit** (while that clause is there). The faces are f ; υ_r⟨p⟩ and f′ ; υ_r⟨p⟩, where p : υ|Δ₀ → υ₀ is the morphism of cones that forgets r. They have the ends f ; p ; u[υ₀] and f ; p ; v[υ₀]. So h_u and h_v go there too.

## 4. Strength and soundness

**The new rule from the old.** Let m : (A, σ, 1_σ) → (B, τ, h) be the morphism of structures of the signature Δ^σ, constructed in `reviews/theorem-r-new-packages-check-2026-12-23.md` §6 by means of the old program. For an end a of C, (nat) for a along m gives nat_a(m) : a[1_σ] ; T(h) ≡ a, since the sources of C do not move. So p⟨h⟩ := p ▹ T(h), moved along these cells in all lower dimensions, has type C. At h = 1_σ, (nat-β) makes all moves trivial, so it is p. This is a derived term with its β, by step 4 of that lemma, which makes m ≡ 1 at h = 1_σ. T(m) ≡ T(h) is one more derived move, since m has the components h_X and h_d there (step 1). *It is one induction on the length of Δ:* the type of h_e uses the rule only for the entries before e, so m is needed for that prefix only, and it is built from old morphisms, which are the translations of the new ones by the induction hypothesis. By §3 the old rule follows from the new one. The two notions of morphism differ entry by entry by a move along a derived cell. **So the two systems prove the same, up to these moves,** and soundness, Theorem R and canonicity carry over along the translation.

**Directly.** In 𝒱 the pairs (τ, h) form the coslice σ/Str_Δ, with 1_σ initial. Every term over Δ^σ is natural along morphisms of structures, so C is a functor from the coslice to spaces, because its sources are fixed and its target is covariant. p⟨h⟩ is C applied to the one map 1_σ → h, at p. For h = 1_σ that is the identity. This is the Yoneda lemma. The package for Theorem R is the present one for (nat), with a prescribed value at 1_σ.

**The side condition is needed.** If a source mentions B, then C := (B ▸ A) and p := 1_A would give a retraction of every map h. If the target is contravariant, C := (⊤ ▸ B\A) gives the same.

## 5. Judgment by standard 14

- *The definition was at fault.* The type of a morphism was computed by following the term u, because each side was moved separately. With σ_e carried along h as a whole there is nothing to follow.
- *It is no addition.* Two rules are replaced by two of the same strength, and one program leaves the trusted base: the case split for h_u, the recursion for T(h), the recursion for the unit cell, and mv in the type of a morphism.
- *Uniformity.* The kernel then has one idea for coherence and for naturality: a generic arrow is contracted to an identity, and the term there is the one that was given.

## 6. Two remarks

- *Morphisms are pseudo.* The rule needs h_e to be of type ≡. For lax morphisms it is false (`reviews/morphisms-by-contraction-soundness-2026-12-23.md` §2.2).
- *Covariance is semantic.* By induction on the grammar, a covariant expression is a functor on the structures: carriers, μ, ∀, N ×_P X, and residuals by objects over Γ (same note, C-1).

## 7. Structures in multimaps

The sheet allows a structure in multimaps in two cases, for a first Δ with side inputs L, R and for a cone on a list W⃗. There it speaks of "the values that u and v take", of ends "moved along coherences", and it restricts u and v to composites, coherences and lifts. That is the same program again. **It goes if the two cases are restricted to signatures whose cells have no composite ends:**
```
Δ = Dᵏ  (first):             k-cells between multimaps (X⃗, Y⃗ ▸ A), in the gap after X⃗    =    multimaps (X⃗, ⟦Dᵏ⟧, Y⃗ ▸ A)
Δ a cone of operations:      [σ] : (W₁, …, Wₙ ▸ ∀Δ)  from the multimaps  σ_d  with W₁, …, Wₙ in place of X
```
In the first line the ends of each entry are earlier entries. So the cells of [σ] are moved by mv along the cells at the two ends, one coherence for each. In the second line there are no ends. The second line contains the residuals.

**The general cases are derived.**
1. *⊗ with side inputs.* A multimap (L, U, V, R ▸ A) is a map from V to a residual, and so on: by the second line for A\C and C/A it curries to (U, V ▸ L\A/R). By (lift) for U ⊗ V = μ(X, m : (U, V ▸ X)) without sides it is a map U ⊗ V → L\A/R, and evaluation gives (L, U ⊗ V, R ▸ A).
2. *First, with sides.* Let σ be a structure of Δ in the multimaps (L, –, R ▸ A), and H := L\A/R. An operation (S⃗ ▸ X) has the value (L, S⃗, R ▸ A), which curries to (S⃗ ▸ H). A k-cell between such multimaps is a multimap (L, S⃗, ⟦Dᵏ⟧, R ▸ A) by the first line, curries to (S⃗, ⟦Dᵏ⟧ ▸ H), and is a k-cell between multimaps (S⃗ ▸ H) by the first line again. So σ is a structure on H, entry by entry. Then [σ] : U → H by (lift) without sides, and evaluation gives (L, U, R ▸ A). (unit) is uniqueness of morphisms into H.
3. *Last, on a list with cells.* Let W := W₁ ⊗ … ⊗ Wₙ. A k-cell between multimaps (L, W⃗, R ▸ T) is a multimap (L, W⃗, ⟦Dᵏ⟧, R ▸ T) by the first line, so by step 1 a multimap (L, W, ⟦Dᵏ⟧, R ▸ T), so a k-cell between multimaps (L, W, R ▸ T). So a structure on the list is a structure on W. (lift) gives W → U, and the universal multimap of W gives (W⃗ ▸ U).

In 2 and 3 the ends of an entry r : u → v are u and v at the curried structure, which is a substitution and no program. So **u and v can be any terms**, and the restriction to composites and coherences goes.

*No circle.* Step 1 uses the second line and (lift) without sides. Steps 2 and 3 use step 1 and the first line. The earlier objection was that the case with sides cannot be derived by currying because currying a k-cell needs (shape), which is that case at Dᵏ (`sheet-as-one-design.md` §2). That is right, and it shows that Dᵏ is the only case needed.

*What it says.* The first line is what ⟦Dᵏ⟧ as an input means, for every k in one form. The second line says that a last structure is one for multimaps too. By steps 2 and 3 the sheet's present clause has the same strength.
