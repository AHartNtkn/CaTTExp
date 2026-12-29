# Morphisms of structures by contraction: no program for their type

*2026-12-23, "Make the kernel uniform in CaTT style". Question of "Prove SUB's binder laws", from the Rocq port: the clause for h_u at a composite needs a chain of coherences in dimension ≥ 2, so a naturality engine in the trusted text. Can h_u be nat_u(h) in every case? Argument level. §§1–5 are **read** (`reviews/morphisms-by-contraction-check-2026-12-23.md`; decidability: `decidability-new-kernel.md` §4.8) and on the sheet. §7 is read too (`reviews/multimap-structures-contraction-check-2026-12-23.md`, with its addition U1: outside the two lines (unit) is stated at f = 1 only) and on the sheet. Soundness: `reviews/morphisms-by-contraction-soundness-2026-12-23.md`.*

*A second reading of §§0–5 (`reviews/morphisms-by-contraction-reading-2026-12-23.md`) agrees. Its addition P1, composition of morphisms, is §8, written by "Settle the kernel mark judgment", argument level, read (`reviews/morphisms-composition-check-2026-12-23.md`).*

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
where ⟨h⟩ is the rule for the entries before e (in S(h), for the initial part that the signature records with S: `rules-typed-at-every-signature.md` §5). S(h) := h_X at a carrier, S(h) := 1_{S(A)}⟨h⟩ : S(A) → S(B) at any other covariant expression, and at an object over Γ nothing is composed. For cells, S(h) ; τ_e is the whiskering S(h) ◃ τ_e. The rule in S(h) is taken over the shortest initial part of Δ that has all entries S mentions, so S(h) does not depend on e.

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
Δ a cone of operations:      [σ] : (W₁, …, Wₙ ▸ ∀Δ)  from the multimaps  σ_d  with W₁, …, Wₙ in place of X        (on the sheet now only A\C and C/A, S121)
```
In the first line the ends of each entry are earlier entries. So the cells of [σ] are moved by mv along the cells at the two ends, one coherence for each. In the second line there are no ends. The second line contains the residuals.

**The general cases are derived.**
1. *⊗ with side inputs.* A multimap (L, U, V, R ▸ A) is a map from V to a residual, and so on: by the second line for A\C and C/A it curries to (U, V ▸ L\A/R). By (lift) for U ⊗ V = μ(X, m : (U, V ▸ X)) without sides it is a map U ⊗ V → L\A/R, and evaluation gives (L, U ⊗ V, R ▸ A).
2. *First, with sides.* Let σ be a structure of Δ in the multimaps (L, –, R ▸ A), and H := L\A/R. An operation (S⃗ ▸ X) has the value (L, S⃗, R ▸ A), which curries to (S⃗ ▸ H). A k-cell between such multimaps is a multimap (L, S⃗, ⟦Dᵏ⟧, R ▸ A) by the first line, curries to (S⃗, ⟦Dᵏ⟧ ▸ H), and is a k-cell between multimaps (S⃗ ▸ H) by the first line again. So σ is a structure on H, entry by entry. Then [σ] : U → H by (lift) without sides, and evaluation gives (L, U, R ▸ A). (unit) is uniqueness of morphisms into H.
3. *Last, on a list with cells.* Let W := W₁ ⊗ … ⊗ Wₙ. A k-cell between multimaps (L, W⃗, R ▸ T) is a multimap (L, W⃗, ⟦Dᵏ⟧, R ▸ T) by the first line, so by step 1 a multimap (L, W, ⟦Dᵏ⟧, R ▸ T), so a k-cell between multimaps (L, W, R ▸ T). So a structure on the list is a structure on W. (lift) gives W → U, and the universal multimap of W gives (W⃗ ▸ U).

In 2 and 3 the ends of an entry r : u → v are u and v at the curried structure, which is a substitution and no program. So **u and v can be any terms**, and the restriction to composites and coherences goes.

*No circle.* Step 1 uses the second line and (lift) without sides. Steps 2 and 3 use step 1 and the first line. The earlier objection was that the case with sides cannot be derived by currying because currying a k-cell needs (shape), which is that case at Dᵏ (`sheet-as-one-design.md` §2). That is right, and it shows that Dᵏ is the only case needed.

*What it says.* The first line is what ⟦Dᵏ⟧ as an input means, for every k in one form. The second line says that a last structure is one for multimaps too. By steps 2 and 3 the sheet's present clause has the same strength.

## 8. Composition of morphisms

*Added by "Settle the kernel mark judgment" (P1 of `reviews/morphisms-by-contraction-reading-2026-12-23.md`). Argument level, read and holds (`reviews/morphisms-composition-check-2026-12-23.md`, with its precisions O-1 to O-5 written in by the reader).*

The sheet uses composites of morphisms in three places: "nat_c(f ; h) is the composite of nat_c(f) and nat_c(h)" (§11, Determination), "Change of structure" ([σ] ; h ≡ [τ]), and Lemma U (`ad-hoc-primitives.md` §2.3). With the type of §2, composition is not a definition by a program on terms. It is proved together with two statements about the rule.

**Two tools.** Both are instances of the rule.
- *Determination up to moves.* Let t : a → b and t′ : a′ → b′ be cells over Δ^τ, with cells k_a : a ≡ a′ and k_b : b ≡ b′ over Δ^τ. If mv(t; k_a, k_b) ≡ t′ at g = 1_τ, then mv(t; k_a, k_b) ≡ t′ at every g. This is the rule at the type mv(t; k_a, k_b) ≡ t′, whose ends are any terms (§2).
- *Moving along a cell of morphisms.* For a cell ℓ : f ≡ f′ of morphisms σ → τ and p : C[σ, 1_σ], p⟨f′⟩ ≡ mv_ℓ(p⟨f⟩). Here mv_ℓ is transport along ℓ by (coh′) in the type C[τ, –]. It moves the ends of C, and also the target if that mentions h. The statement holds at (f, refl), and the list (f′, ℓ) is made of pairs (y, c : w ≡ y). So it holds at every point of the list, by the remark in Lemma U (`ad-hoc-primitives.md` §2.3, step 2).

**The statement.** Let f : σ → τ and g : τ → ρ, with σ and τ in the context and (ρ, g) generic over Δ^τ. By induction on the entries of Δ, for each prefix Δ_{≤e}:
- **(a)** f ; g is a morphism, with (f ; g)_X := f_X ; g_X at a carrier.
- **(b)** p⟨f ; g⟩ ≡ (p⟨f⟩)′⟨g⟩ for every C over Δ_{<e}^σ and p : C[σ, 1_σ]. The outer ⟨g⟩ is the rule over Δ_{<e}^τ at the type C_f[ρ, g] := C[ρ, f ; g]. At g = 1_τ its type is C[τ, f ; 1_τ], so (p⟨f⟩)′ is p⟨f⟩ moved there along ℓ : f ≡ f ; 1_τ, which is (c′) below.
- **(c)** S(f ; g) ≡ S(f) ; S(g) for every covariant S, and **(c′)** f ; 1_τ ≡ f, as morphisms on Δ_{≤e}.

*Proof.*
1. *(c) on the prefix.* S(f ; g) and S(f) ; S(g) are terms of type (S(A) ▸ S(C)) over Δ_{<e}^τ. At g = 1_τ, S(f ; 1_τ) ≡ S(f) by moving along (c′), and S(f) ; S(1_τ) ≡ S(f) by (nat-β). Determination gives (c). By (nat-β) the cell (c) at g = 1_τ is this chosen one.
2. *(b) on the prefix.* Both sides are terms of type C_f over Δ_{<e}^τ. At g = 1_τ, (p⟨f⟩)′⟨1_τ⟩ ≡ (p⟨f⟩)′ by (nat-β). And p⟨f ; 1_τ⟩ ≡ (p⟨f⟩)′ by moving along the cell (c′). Determination over Δ^τ gives (b).
3. *(a) at e.* (f ; g)_e must have the type (S⃗(1) ; σ_e)⟨f ; g⟩ ≡ S⃗(f ; g) ; ρ_e. It is the chain
   ```
   (S⃗(1) ; σ_e)⟨f ; g⟩  ≡  mv( ((S⃗(1) ; σ_e)⟨f⟩)′⟨g⟩ )         (b) on Δ_{<e}
                        ≡  mv( (S⃗(f) ; τ_e)′⟨g⟩ )               f_e, moved under ⟨g⟩ by (coh′)
                        ≡  mv( S⃗(f) ; (S⃗(1) ; τ_e)⟨g⟩ )         determination up to moves, over Δ_{<e}^τ
                        ≡  mv( S⃗(f) ; S⃗(g) ; ρ_e )              g_e
                        ≡  S⃗(f ; g) ; ρ_e                       (c) on Δ_{<e}
   ```
   In the third step both sides are cells over Δ_{<e}^τ. At g = 1_τ, both are S⃗(f) ; τ_e moved by coherences, by (nat-β). This uses that (c) at 1_τ is the cell chosen in step 1.
4. *(c′) at e.* At a carrier it is f_X ; 1 ≡ f_X. At an entry it compares the chain of step 3 at g = 1_τ with f_e, moved along (c′) on the prefix. There lines 1, 3, 4 and 5 are the cells given by (nat-β), and line 2 is f_e. (nat-β) is natural in the term, by contraction. So the chain is f_e so moved. ∎

Steps 1 to 3 use the statements only for the entries before e, and step 4 also uses (a) at e, so the induction is well founded. After the last entry, steps 1 and 2 are done once more and give (b) and (c) over the whole of Δ. As in §2, it recurses on the length of Δ, never on the terms u, v, S or T.

**Cell entries with composite ends.** This is the case that the old program handled with h_u, and the case that started the note. Let r : u → v be a cell entry, with u and v composites of earlier entries, of terms over Γ, and of coherences. At a cell entry the chain of step 3 reads as follows. Its terms are cells between cells:
- the left end is (S⃗(1) ; σ_r)⟨f ; g⟩, from S⃗(f ; g) ; u[ρ] to S⃗(f ; g) ; v[ρ];
- the right end is S⃗(f ; g) ◃ ρ_r, with the same ends;
- the middle terms have the ends S⃗(f) ; S⃗(g) ; u[ρ] and S⃗(f) ; S⃗(g) ; v[ρ]. The mv in each line moves these along (c) for S⃗, whiskered by u[ρ] and v[ρ].

So **u and v occur only as the substituted terms u[ρ] and v[ρ]**. The chain never splits u or v into parts. Their ends may pass through objects that are not covariant, as in a composite through A\B. The steps compare cells over Δ_{<r}^τ of the same type, so this changes nothing.

*Example, dimension 2.* Take Δ = (X, f₀, g₀ : X → X, r : f₀ ; g₀ → g₀ ; f₀), as in §2. The old type of (f ; g)_r pasted h_{f₀ ; g₀}(f ; g), itself a pasting of four cells with an interchange, against h_{g₀ ; f₀}(f ; g). The chain above has five steps, none of which depends on the form of f₀ ; g₀. Steps 1 and 5 are about S⃗ = X, where S(f ; g) = f_X ; g_X syntactically, so (c) is a unit there.

**Consequences.**
- *nat_c(f ; h) is the composite of nat_c(f) and nat_c(h).* The old proof applies unchanged, with (c) for S⃗ and T: fix f : σ → τ, vary h out of τ, and the two cells agree at h = 1_τ.
- *Change of structure.* [σ] ; h is a morphism by (a), so the uniqueness of morphisms out of υ (first) gives [σ] ; h ≡ [τ]. The case of last structures is the same.
- *Uniqueness.* The cells k(h) : [τ] ≡ h are now item 2 of §9, and no longer Lemma U's. They are cells between morphisms. They are moved by the second tool, and composed by (a) and (c′).



## 8a. Signatures with carriers over a base

*Added 2026-12-28 by "Check kernel derivations and decidability" (B-1 of `reviews/sheet-hypotheses-audit-2026-12-28.md`). Argument level, **read** (`reviews/morphisms-over-a-base-reading-2026-12-28.md`): the statements hold; its M-1 to M-5 are written in below. §§2 to 9 were written for unbased signatures. Since then a carrier may lie over an object B or over ⋆^v, and a term of ⋆ may be U(Ψ) over Core(Z) (sheet §§6, 8). The statements of §8, and those of §§3 and 9 that rest on them, are used for all signatures (sheet §11). The new entries are these.*

The induction of §8 uses three things about an entry e: the type of h_e, (b) and (c) on the prefix, and determination at a type that (nat) allows. It does not use that e is a first or a last entry. So it is enough to check, for each new kind of entry, that its component has the form of §2 and that the types used in step 3 are allowed in (nat).

- **p : X → B, for B an object over Γ.** The component is h_p : σ_p ≡ h_X ; τ_p. This is the form of an operation whose target is over Γ, with T(h) left out. Steps 1 to 4 apply as written. The type in step 3 has its sources over Γ and its target B over Γ.
- **o_d : d ; p ≡ w and o_r : r ▹ p ≡ ω, over an object.** These are cell entries with composite ends, the case treated at the end of §8. w and ω are terms over the earlier entries, so they occur only substituted.
- **El, over ⋆^v.** The component is an equivalence El_σ ≡ h_X ; El_τ over σ_X, that is, a map E_σ → σ_X ×_{τ_X} E_τ of total objects with inverse data (E is ⊤ ↓ X at ⋆⁺ and X ↓ ⊤ at ⋆⁻). Put (f ; g)_El := El_σ ≡ f_X ; El_τ ≡ f_X ; g_X ; El_ρ, with the second step g_El after base change along f_X, followed by the cell of pullbacks (f_X ; g_X) ; El ≡ f_X ; (g_X ; El).
  - (b) and (c) are needed at the type of this cell. Determination there is Lemma F below; alternatively, the source of the map of total objects is over Γ and its target is covariant, and inverse data are a property. *(M-1 of the reading.)*
  - (c′) at El: the component of 1_τ at El is base change along 1, and (c′) is the unit law of base change, (f ; 1)^* ≡ f^*, together with (nat-β). *(M-3.)*
  - The lifts of El are a property. Any two elements are joined, so they get no component and no case.
- **The cells o over ⋆, and entries from a total object.** These are cell entries, or operations, whose sources include total objects W_u of terms of ⋆. For w = t ; G the object W is covariant, W(h) = 1_W⟨h⟩, and (c) is step 1 of §8. For w = U(Ψ), W(h) is κ_w(h) : w[σ] ≡ S(h) ; w[τ], given by (nat), followed by the projection (sheet §6). Then (c) needs κ_w(f ; g) ≡ κ_w(f) · f^*κ_w(g). This is determination at a type of cells ≡ between terms of ⋆, so Lemma F. At g = 1_τ it is the cell chosen in step 1, which step 3 uses. *(M-4.)* After that the case is that of a cell entry or an operation. The target of o is E, covariant at both signs. Inverse data are a property, as for El.
- **Ψ over Core(Z).** Ψ is a signature in the objects over Core(Z) (sheet §8). An object over Core(Z) is one with an entry p into an object over Γ, and every operation and cell of Ψ has its cell over the projection. So this is the first case of this list with B := Core(Z), for a first and for a last Ψ, and (nat) is the kernel's own. A place Y ×_{Core(Z)} K is an extension X.N at a groupoid. If the carrier lies over ⋆ too, add the case El. *(M-5.)*
- **Cells of a cone that lie in ⋆, in last signatures** (M-2). In N ↓ X with P := ⋆, and so in E, the cell r : u → v or u ≡ v is between families over W. It is a map or a cell between total objects with a cell over the source, and its component has a part for each: they are the components of two entries between total objects (`rules-typed-at-every-signature.md` §4.6, corrected 2026-12-29, S165). So (c) is the case of a cell entry in §8, with W_u(f ; g) ≡ W_u(f) ; W_u(g), which is step 1 there, or M-4 at W_u = U(Ψ). Determination is shown there.
- **Cells of dimension ≥ 2 over ⋆.** A directed one is an arrow with the source (S⃗, Dʲ), and S(h) is left out at Dʲ. The entries ≡ for its boundary, and entries ≡ between cells ≡, are cells between maps into E. Composite ends occur only substituted, as in §8.

> **Lemma F** (from the reading; no new strength). Let w, w′ be terms of ⋆ over Δ^σ, or such terms after a map, with sources over Γ. Let C be w → w′, w ≡ w′, or a type of cells ≡ of any dimension over one of these. Then (nat), (nat-β) and determination hold at C, derived from the present clause of the sheet.

*Proof.* Let w₀ := w[A, σ, 1_σ], a family over Γ. The present clause at w₀ ≡ w gives c_w := refl⟨h⟩ : w₀ ≡ w, with c_w ≡ refl at 1_σ by (nat-β), and the same for w′. For p : w₀ → w₀′ put p⟨h⟩ := c_w⁻¹ · p · c_{w′}, which is ≡ p at 1_σ. For t, t′ : C put t₀ := c_w · t · c_{w′}⁻¹, and t₀′ in the same way. These are maps w₀ → w₀′ over S⃗, so multimaps between total objects over Γ, where (nat) applies as it stands. So t₀ ≡ t₀′ if they agree at 1_σ, and then t ≡ t′. The cell that says that t₀ ≡ t₀′ lies over S⃗ has its target over Γ too. Higher cells ≡ go the same way. At ⋆⁻ the maps go from w₀′ to w₀. ∎

*On the sheet since 2026-12-28:* the type of h_r (M-2) needs the condition on C to say "C may also be a type w → w′ or w ≡ w′, or a type of cells ≡ between such cells, with sources over Γ, …". By Lemma F this adds no strength. *Since 2026-12-29* only w ≡ w′ and cells ≡ over it are on the sheet. The type w → w′ is no longer needed (S165), and Lemma F derives it.

So (a), (b), (c) and (c′) hold for every signature of the sheet. With them, the consequences at the end of §8 (nat_c(f ; h), change of structure, uniqueness) and determination (§3) hold as stated in sheet §11.

## 9. (unit) by contraction [in the spec; the same form was found independently by "Ask researchers for the smallest kernel"; ledger S117]

*The defect* (`reviews/kernel-summary-newcomer-reading-2026-12-23.md` §2). [υ] ≡ 1_υ is a cell between two morphisms. At a carrier it is [υ]_X ≡ 1. At another entry e the cells [υ]_e and (1_υ)_e have different ends, so a cell between morphisms has to be defined first, by recursion on Δ. If only the carriers are stated, the cell there may be the right one followed by a loop, and nothing decides which.

**The rule.** Let τ be a structure of Δ over Γ. Write h for a generic morphism h : υ → τ if Δ is first, and h : τ → υ if Δ is last. Let C be any type over Γ, h, of multimaps or of cells between them.
```
(unit)     p : C[[τ]]              ⟹    p⦃h⦄ : C          for every such h
(unit-β)                           ⟹    p⦃[τ]⦄ ≡ p
```
In words: *to give something for every morphism between τ and υ, give it for the lift.* It is contraction once more. (coh′) contracts (y, c : u ≡ y) to (u, refl), (nat) contracts (τ, h : σ → τ) to (σ, 1_σ), and (unit) contracts h to [τ], with τ fixed. There is no condition on C, as for (coh′).

*Why the obvious analogue is too weak.* "What is given at 1_υ is given at [υ]" speaks of one fixed morphism, so it has no β: for C := ℕ nothing compares the new number with the given one. With h generic there is a place where p was given, namely h = [τ], and (unit-β) speaks about it.

**What it gives.**
1. *Determination.* If t, t′ : C agree at [τ], they agree at every h. In particular p⦃h⦄ ≡ p if C does not mention h.
2. *The cells of [τ] ≡ h.* At a carrier, k_X(h) := refl⦃h⦄ : [τ]_X ≡ h_X, with C := ([τ]_X ≡ h_X). At an entry e, [τ]_e⦃h⦄ has the type of h_e, and [τ]_e⦃h⦄ ≡ h_e by the rule, since at h = [τ] it is (unit-β). At h := 1_υ this is [υ] ≡ 1_υ, at every entry.
3. *These cells fit.* Let tr(h) be [τ]_e moved along the k_d(h) for the entries d before e, however the move is written. Then tr(h) ≡ [τ]_e⦃h⦄ by determination, since at h = [τ] all k_d are ≡ refl by (unit-β) and the move is trivial by (coh-β). (The type of [τ]_e contains a term ⟨[τ]⟩, which goes to ⟨h⟩ by the second tool of §8.) So there is a cell between the morphisms [τ] and h in the sense of any definition by recursion on Δ. The definition is then a matter of the library.
4. *The loop.* For Δ = (X, x, E : 1_X ≡ 1_X) the cell k_X(1_υ) followed by E does not satisfy item 3 at x. So it is not the cell of the rule, and the loop is decided.
5. *(uniq) for limits.* Let f, g : W → ∀Φ and θ : f ; π ≡ g ; π. With τ := f ; π, f is a morphism τ → υ with trivial cells and g is one with the cells θ. Put u := k(f)⁻¹ · k(g) : f ≡ g. Then u ▹ π ≡ θ by item 3 for f and for g.
6. *The way back.* The rule goes from [τ] to h. Let h₀ be one morphism and q : C[h₀]. That q comes from some p : C[[τ]] is not an instance, because q depends on h₀ and the rule has no later variables, unlike (coh′). It is derived. If objects F(h) in C mention h, then 1_{F([τ])}⦃h⦄ : F([τ]) → F(h) and the same in the other direction are inverse to each other by determination, and q is composed with them at h₀. The ends of C are moved along the cells t([τ])⦃h₀⦄ ≡ t(h₀), one dimension after the other. (`reviews/unit-by-contraction-attack-2026-12-23.md` §4.)
7. *Every level.* C may itself be a type of cells of type ≡ between data of h. So two cells between data of morphisms are joined as soon as they are joined at [τ].

*(unit-β) cannot be dropped.* With C := (b ≡ b) on the circle, refl⦃h⦄ would be a closed loop that no rule decides.

**Strength.** *From the rule to the universal property:* items 2 and 3. *Back:* let k be a cell [τ] ≡ h of morphisms, with components at all entries. Contract k_X and then the k_e, in the order of Δ, by (coh′), moving p along the (coh-β) cells of the earlier contractions. This gives p⦃h⦄, and at h = [τ], with k ≡ the identity cell of [τ], (coh-β) gives p back. So the rule says that the morphisms between υ and τ form a contractible space, and no more. That is what "first" and "last" mean. *One path is enough* (`conjectures/answered/kernel-assumptions-2026-12-23.md` §1, read in `reviews/kernel-assumptions-sections-1-2-check-2026-12-23.md` §1). Let k(h) be any path from [τ] to h, one cell for each entry over the earlier ones, with nothing said about k([τ]). Then p moved along k([τ])⁻¹ · k(h) is p⦃h⦄, and at h = [τ] the loop cancels, so (unit-β) holds. So a model, or a proof about all rules, may give k in place of the transport for every C. The older proof of this from [υ] ≡ 1_υ, by (nat) at c := [–] and Lemma U (`ad-hoc-primitives.md` §2.3), is superseded by items 2, 3 and 7.

*Soundness.* In the model the space M of these morphisms is contractible, C is a family over M, and p⦃h⦄ is p transported along the path from [τ] to h. At h = [τ] that is p. For Theorem R this is an extension problem with p as the value on a face, over a contractible base, natural in J because υ, τ and M are.

*Decidability.* Δ, τ, C and p are displayed. The checker substitutes [τ] for h in C and compares with the type of p. The type of h is that of a morphism (§2).

**Inputs beside the carrier (§7).** A multimap f with cells κ_e like those of [α] or [σ] takes the place of h: f : (X⃗, ⟦Dᵏ⟧, Y⃗ ▸ A) with κ : f|_{Dᵏ} ≡ α, or f : (W⃗ ▸ ∀Δ) with κ_d : f ; υ_d ≡ σ_d. (unit) and (unit-β) are stated for these h too. Then [f|_{Dᵏ}] ≡ f and [f ; υ] ≡ f are item 2 at κ := refl.
