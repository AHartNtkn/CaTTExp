# Second reading: Lemma 2a and the short proof of Proposition 2 (`wanted-rows-second-batch.md` §§2–3)

*Reader: thread "Get the groupoid core by comprehension", 2026-12-23. This is the independent reading asked for after PR 3466. Text read: §2, and §3 up to and including Proposition 3, as merged, against `spec/kernel-summary.md` of today. p ; q is p first.*

## Verdict

**Both hold.** I found no error. There are four places where a step is written as a fact but needs a sentence (R-1 to R-4). None changes a statement, and each is a sentence long.

## Lemma 2a (Π_y Z is a groupoid when Z is)

The steps are as follows.
1. **φ : W ⊗ I → Π_y Z over Y.** Since Y is a groupoid, the map h : W ⊗ I → Y factors through the projection W ⊗ I → W, as g. This holds up to a cell κ : g ∘ pr ≡ h, because W ⊗ J ≃ W.
2. **The adjunction.** φ corresponds to ψ : M → Z, with M := (W ⊗ I) ×_Y Y′. Precomposing φ with W ⊗ I → W → W ⊗ I (the end 0) corresponds to precomposing ψ with M → U → M, by naturality of the adjunction of the last structure in its apex.
3. **The connection.** min : I ⊗ I → I is an arrow from the constant map at 0 to 1_I. Either orientation of the Gray square works, because min sends the 2-cell to an identity. Tensored with W, it is an arrow c from pr ; s₀ to 1 on W ⊗ I with pr ◃ c ≡ 1_pr, as a coherence.
4. **The arrow into M.** Its components are c and the identity cell on the Y′ part. The compatibility cell in Y is h ◃ c ≡ (κ-conjugate of) g ◃ (pr ◃ c) ≡ 1. This is the cell that "Arrows into a limit" needs. **(R-1)** The note says "constant over W" and does not mention κ. Name it once, since the compatibility goes through it.
5. **The conclusion.** ψ sends this arrow to an arrow of Z, which is of type ≡ because Z is a groupoid. So ψ ≡ (M → U) ; s₀ ; ψ, and by step 2, φ ≡ the constant arrow at φ(0).
6. **At the universal arrow.** At the evaluation [I, Π_y Z] ⊗ I → Π_y Z, this gives const ∘ ev₀ ≡ 1. With ev₀ ∘ const ≡ 1, const is invertible. **(R-2)** That is exactly the carrier form of `grpd_1`, (s := ev₀, ε). It gives all higher cells invertible, because an arrow of the lax cotensor between identities is a 2-cell, and so on upwards. Say "this is the `grpd_1` datum" in the note, so the reader does not have to supply it.

The remark after the lemma is also right: for X a groupoid, Core(Π_y Z) has the same maps from groupoids and preserves limits.

## Proposition 2 (pointed connected coverings and subgroups of π₁, every pointed groupoid)

1. **The total object of A = (x₀ ≡ x) is contractible.** This is the based path object. **(R-3)** Cite it: it is the free fibration at x₀, (DJ-cocart_L) at a := x₀, over a groupoid.
2. **From a covering.** p ↦ e₀ · p factors through π₁ because the fibre is a set, and the stabiliser H is a subgroup. ✓
3. **From a subgroup.**
   - R is proposition-valued, so it is monic, and it is an equivalence relation because H is a subgroup.
   - **(R-4)** If X is not a 1-type, the fibres x₀ ≡ x of A are not sets. The effective quotient still has set fibres: paths in A/R between images of p and p′ are R(p, p′), a proposition, and A → A/R is surjective. Write this sentence, since "its fibres are sets" otherwise reads as inherited from A.
   - E_H is connected because A → E_H is surjective and A is contractible. Its stabiliser is H, because e₀ · α is the class of α. ✓
4. **Back.** The map E_H → E is induced because it respects R, and it is injective by the stabiliser. It is surjective because the image is a subfamily closed under transport that contains e₀, and E is connected: a path in E from e₀ lies over some q, and e₀ · q is the end. Injective and surjective on set fibres gives an equivalence, by `descent-and-what-it-gives.md` §4.10. ✓
5. **Order.** Uniqueness holds because the equaliser is a subfamily (the fibres of E′ are sets) containing e₀. Existence holds through R_H ⊂ R_{H′}. ✓
6. **Components.** For X not connected, the fibres of E_H over points outside the component of x₀ are empty, which is correct. The S¹ example is right, with n = 0 giving the universal cover.

## Proposition 3 and its consequences

- The use of Lemma 2a is the only new step since the first reading, and it is correct: for X not a groupoid, Π_y Z is needed as a groupoid, and the lemma gives that.
- The composites, the connectedness of X → ‖X‖ₙ, the uniqueness, and "n-connected gives an equivalence on ‖–‖ₘ, m ≤ n" are as in the first reading (T-4, T-5). I agree with them.

## Items and owners

| Item | Owner |
|---|---|
| R-1 to R-4: one sentence each in `wanted-rows-second-batch.md` §§2–3 | "Find unbiased rules for the kernel" |
