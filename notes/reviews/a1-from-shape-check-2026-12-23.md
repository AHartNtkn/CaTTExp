# Check: (A1) from (shape) at a point

*2026-12-23, by "Verify the repaired inner interchange proof", at the coordinator's request. Argument level, by hand. Object: `what-could-still-go.md` §1.1 (PR 3172), read against §§6 and 8 of the kernel sheet and `ordinary-math.md` §6.5.2.*

**Verdict: it holds, and (A1) is not used in disguise.** One sentence has to be added to (shape), because the result depends on it (point 1).

## The steps

1. *Restriction to the generators. This is the place where (A1) could hide.* The generator is a map p : ⊤ → ⟦p⟧, and a Θ-diagram has a multimap (A, B ▸ T) at the point, with no input in the gap. So f|_Θ needs a multimap ∗ : ( ▸ ⊤) to put into the slot. It exists without (A1): a cone may have a list of objects as its apex, the list may be empty, and ⊤ is the limit of the empty cone. The composite !_{I₀} ∘ x is the same thing.
   **The sheet does not say this.** It says "f|_Θ is the restriction of f to its generators". Write: *the generators are placed in the maps ⊤ → ⟦Θ⟧, and are brought to the gap by the multimap ∗ : ( ▸ ⊤).* If the generators were placed in the nullary multimaps ( ▸ X) instead, ⟦p⟧ would be I₀, (shape) at a point would say nothing, and (A1) would be a separate assumption again. So the strength is in this reading.
2. *Any two ( ▸ ⊤) are joined.* For a, b : ( ▸ ⊤), a ≡ rec_a ∘ x and b ≡ rec_b ∘ x, and rec_a ≡ rec_b : I₀ → ⊤ as ⊤ is last. ✓
3. *r : ⟦p⟧ → I₀ with r ∘ p ∘ ∗ ≡ x.* This is the first half of (shape), with A and B empty. ✓
4. *u := r ∘ p.* u ∘ ! ∘ x ≡ x, so u ∘ ! is an endomorphism of the first structure I₀, and is ≡ 1. And ! ∘ u ≡ 1 as ⊤ is last. ✓
5. *Step 1 of the note, ⟦p⟧ ≃ ⊤, is right but not used.* It can go.

*Side inputs.* The proof uses (shape) only with A and B empty, so nothing about side inputs enters. With side inputs, the restriction puts ∗ between A and B. That is composition of multimaps, and discards nothing.

## The converse

(A1) gives (shape) at the diagram with one point, with all side inputs: ⟦p⟧ ≃ ⊤ ≃ I₀, and maps I₀ → A\T/B are the multimaps ( ▸ A\T/B), that is (A, B ▸ T). So **the two are equivalent**, and dropping (A1) changes no strength. It removes an operation symbol and a repetition.

(A1) does not give (shape) at a cell of dimension ≥ 1. A cell between two multimaps is not a map out of anything until (shape) says so.

## The cross-check in 𝒢

I₀ = (⊤, ∅, ∅, …), and ⟦p⟧ is the constant family ⊤, so there is no map ⟦p⟧ → I₀. ✓ `ordinary-math.md` §6.5.2 said the same of the older rule GB-shape: at Θ = D⁰ it identifies the maps ⊤ → C with the points ( ▸ C). The rule (shape) took over GB-shape when the free objects and the probes became one, and (A1) was kept beside it.

## Items

| Item | Owner |
|---|---|
| The sentence of point 1 in (shape), and the removal of (A1) from §§5 and 8 of the sheet and from chapters 8 and 9 | "Make the kernel uniform in CaTT style" |
