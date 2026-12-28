# Reading of `rules-typed-at-every-signature.md`

*Of the version before the corrections. 2026-12-28. Thread "Verify the repaired inner interchange proof". Read on paper against `spec/kernel-summary.md`; nothing was run.*

**Verdict.** The theorem and its proof (§§1–4) hold. Four corrections are needed. R-1 is about the text for the sheet and matters for consistency. R-4 is a gap in the proof of Lemma 2, and it has a simpler way out.

## 1. Lemma 1 and F3
Lemma 1 holds in every gap. The input word has one shape, so shapes stand together. Repeated sources do no harm, because the edges of the tree are different variables.

F3 is needed for a coherence, and the sheet does not have it: the grammar allows c : p → q over p, q : x ≡ y, and only `rocq` and `canonicity-without-marks.md` exclude it. Nothing wanted is lost, because a cell |p| → |q| is still a type. I see no better definition without a change. Forbidding such types only in signatures is the same restriction in a special place, and (lift) needs the whiskering too. F3 adds no strength. It passes standard 14.

## 2. The induction
It holds. The sources of C_e are over G and its target is covariant, so (nat) allows it. p has the type C_e[σ, 1_σ] literally, because S(1) is by definition S(h) at 1_σ.

**R-2 (mv).** The sheet says that mv at j ≥ 1 "is the same for the type ∂ᵢ", so one coherence. For j ≥ 2 the type ∂ᵢ is written with terms that need not be operation-free. The note uses (con) along k and then l. That is right, but it differs from the sheet. Either the sheet says so, or the note shows that one coherence is enough. With (con), mv(m; refl, refl) ≡ m is (con-β).

## 3. Entries over ⋆ (F1, F4)
The reading is the one the sheet means. No component at the lifts and the inverse data is right for typing, (unit) and (nat). They are properties, and h_E over h_X with an invertible comparison preserves them. For the inverse data a component would even need a C that the sheet refuses. The invertibility datum at El itself is needed.

**R-3.** F4 must also hold for the cells o. If an initial part cuts between (d̂, sq) and the inverse datum of o_d, that datum looks like an ordinary entry, as in the case of El. Add to the text: "Each cell o with its inverse data is one entry too."

The source {a : X, c : El_a → X} of `sum` is not in §4.4. It is covered as X.N is.

## 4. F2
**R-1. The proposed sentence must say that the source of w and w′ is over Γ.** The present sentence of the sheet can be misread in the same way. If the source may contain an entry of Δ, (nat) is inconsistent:
- Δ := (Z : ⋆), σ := 0 (the empty object), τ := ⊤, h : 0 → ⊤.
- C := (const 0 ≡ const ⊤) between terms of ⋆ over Core(Z).
- C[σ] is inhabited, since Core(0) is empty. Then (nat) gives C[τ], so 0 ≡ ⊤.

κ_w is not affected: its source S(σ) is over G. Proposed text:

> "C may also be a type w ≡ w′ between terms of ⋆ over sources S⃗ over Γ, each possibly after a map into its own source, since a morphism preserves them (§8)."

With this it is sound. S⃗ does not vary, any map t is natural in h, and w[σ] ≡ S(h) ; w[τ] is the lemma already proved.

**W(h).** "If W is not covariant" is a test on W. Split by the form of w: "For w = t ; G, W(h) is 1_W⟨h⟩. For w = U(Ψ) it is this cell for w, followed by the projection."

**"No new strength" holds**, with the source over Γ. C′ := (w[σ] ≡ U(Ψ_h)) has the source Core(Z[σ]) over G. The base change is (lift) in both directions for a last Ψ. For a first Ψ it is the Theorem of `first-structures-restrict-over-groupoids.md`, which applies because S(h) is a map of groupoids. For U(Ψ′) nested in a leaf it is an induction on depth, which the note should mention.

**A better definition without a change?** Using C′ needs no change, but puts a program on Ψ into the type of a morphism. So the wider clause is the better definition. It is the closure of the terms of ⋆ under pullback.

## 5. Opaque definitions
Both examples do break the literal unfolding.

**R-4. The proof of Lemma 2 ⇒ (ii) has a gap for lists of definitions.** "No rule sees the body of o" is true of uses of o. It is false of the bodies of later definitions about o. Data about o are "exported as further opaque definitions" (sheet §10), for example o₂ : Inv(o₁). Their bodies are checked with o₁ unfolded, b₂ : B₂[b₁] (`opaque-definitions.md` §3.1). After b₁ is replaced by b̂₁, b₂ no longer has the type B₂[b̂₁].
- *B₁ = ⋆:* "take any object" fails, since b₂ may be data about b₁, as at Core(Y). An object ≡ b₁ is needed. One exists: let t : b₁ → b₁ be con_{E,C}(1_{b₁})[x, refl_x] with constant C, which mentions x and is ≡ 1. Take ∀(W; y : W → b₁, y′ : W → b₁, q : y ; t ≡ y′).
- *Then b₂ has to be moved along b̂₁ ≡ b₁.* This is (con) where o₁[σ] stands with σ over Δ_{o₂}. Where o₁[σ] stands under the binders of a signature, σ can mention bound entries, and (con) does not apply directly. That case I have not proved.

**A simpler way out: question "shortest".** Both examples fail because S(h) is found by looking at which entries S mentions. Let the signature record, with each source S, the initial part over which S is typed, or that S is over Γ. This fits ch. 1 §1.1, where a former records its premises. The condition is only that S is typed over the recorded part.
- S(h) is (nat) over the recorded part. It is left out iff the record says "over Γ".
- Unfolding keeps the record, and |S| is still typed over that part. So both examples unfold literally, for lists of definitions too. No condition on parameters and no Lemma 2 are needed. If |S| lies over Γ but the record says otherwise, 1_S⟨h⟩ is (nat) at the constant C := (S ▸ S), which is allowed.
- The surface fills in the shortest part, so nothing changes for a user. Two records for the same S give ≡ types, by (nat-β) and (con). I have not written that out, and nothing here uses it.
- The condition "the body is no single variable" stays. It is needed for contraction, and also here: S = o(X) with body X would change 1_S⟨h⟩ into h_X.
- Cost: one sentence on the sheet changes ("over the shortest initial part of Δ that has all entries S mentions" becomes "over the initial part of Δ recorded with S"). It is no new rule and no new strength. Thm 13 then stands as it is, as far as morphisms are concerned.

I recommend this over Lemma 2. If Lemma 2 is kept, the move of later bodies has to be proved.

## 6. The sentences for the sheet

| | Verdict |
|---|---|
| 1 (F3) | needed, right, minimal |
| 2 (F4, F1) | right; add the cells o with their inverse data (R-3) |
| 3 (F2) | needed; must say "over sources over Γ" (R-1), and W(h) by form |
| §5 | "nothing is added" is not yet justified (R-4). Record the initial part instead |
| mv | perhaps one more sentence (R-2) |
