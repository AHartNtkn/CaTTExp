# Final reading of the spec without marks (PR 2690)

*2026-12-23, ledger S101, thread "Find what was smuggled into the kernel", at the author's request. Read on the branch at 97071759: spec chapter 3; chapter 6 §§6.8, 6.10; chapter 8 §§8.0, 8.1; chapter 9 §9.3 down to the carrier datum; the kernel sheet; the changed lines of the other chapters; `gaps-and-invertible-cells.md`. By hand, argument level. The rest of chapter 9 was read only where it changed, and the longest changed lines there only in part.*

**Verdict: no objection to the merge, once G1 and G2 are in the text.** Nothing was smuggled in. The new reading of (path) at every gap adds no strength: for the witness `data` it is derivable from (path) at the last gap (§2). G1 says what the rule means there, and G2 prevents a misreading that would collapse the kernel. G3 to G6 are wording and can follow.

## 1. The earlier repairs

| | In the spec | |
|---|---|---|
| R1, R3, R5 | §3.9 and sheet §7: the guard at cell clauses, the stages, no ≡ over a fibration type, the displayed e, the width of the move | in |
| R2 | §9.3 *Labels*, §3.2, sheet §§4, 6: labels, no entry of type ≡ or of a fibration type; an omitted base part counts | in |
| R4 | `kernel-without-marks-rules.md` §5 | in. The condition on `mix` in motives went in both kernels together, as the theorem needs (`core-at-label-mix-check-2026-12-23.md`) |
| R6 | §3.2, §8.1: "the one label that a side condition reads" | in |
| R7 | §3.2, sheet §7: D(t ≡ u) := (Dt ≡ Du), with D(path) the derived inverse | in |
| R8 | §6.10, *Reading of terms* | in |

*Primitive inputs of invertibility.* They are the five witnesses, the labelled entries, and the Inv clauses of FULL and of the fibration types. Each was in the draft that I checked. One witness is gone, `glb`. The list under `cmp` is narrower than the draft's: it now names its exclusions (λ_c, the filler of (tr-lift) at k = 0, the counit), and those are the cells that are not invertible in general.

## 2. (path) at every gap

*Sound* in both models, for the reason given: L ⊗ E¹ ⊗ R ≃ L ⊗ R for the walking invertible arrow E¹.

*What was already there.* |c|_g at any gap needs only (ind) with a multimap type as motive, which the draft had. So moving a cell *out of* a ≡-cell to any gap is not new. What is new is making a ≡-cell from an arrow in an inner gap.

> **Claim.** Let θ : a →_g b be an arrow (L, ⟦D¹⟧, R ▸ Z), and let its currying θ̂ : (L, ⟦D¹⟧ ▸ Z/R), an arrow in the last gap, have inverse data. Then (path) at the last gap, (ind) and the β of the right row give c : a ≡ b with |c|_g ≡ θ.

*Argument.* Let U(x) := e^r ∘ ⟪x, R⟫, from multimaps into Z/R to multimaps into Z with R added.
1. (path) at θ̂ gives p : â ≡ b̂ with |p| ≡ θ̂, where â and b̂ are the ends of θ̂.
2. (ind) on p gives U(p) : U(â) ≡ U(b̂). It also gives |U(p)|_g ≡ U(|p|): at refl both sides are the identity of U(â) in gap g, up to a coherence. So |U(p)|_g ≡ U(θ̂).
3. β of the right row gives U(θ̂) ≡ θ, as multimaps (L, ⟦D¹⟧, R ▸ Z). Take the motive "x ↦ (c : x₀ ≡ x₁, d : |c|_g ≡ x)" over multimaps x of that type, with x₀, x₁ the faces of x. Move the element of step 2 along β by (ind). ∎

So for `data` the wider rule is a convenience. The other witnesses: `coh` in an inner gap exists only through (CEN), which gives the coherence of the same ends in the last gap as well. `cmp`, `lift` and `const` are about cells that the rules produce in their native gap. (CEN) is not needed for `data`.

**G1 (needed: say what `data` means at an inner gap).** The rule asks for l : s ; t ≡ 1_b with s, t in gap g. No composite of two directed arrows in an inner gap is a term of the kernel, because (SLOT-coh) takes directed cells in last slots only. So as written the premise cannot be stated there. §8.1 also has a second definition two sentences later: a cell is `inv` iff its full currying is. *Repair:* say that at an inner gap the composites in `data` are those of the curried arrows, or state `data` for arrows in the last gap only and give the other gaps by the claim above. Then "Inv_g(θ) has an element iff Inv of the full currying has one" is a lemma, by the claim, and not a second definition.

**G2 (needed: two types over one pair of cells).** An arrow α : f →_g f′ between multimaps (L, R ▸ Z) is also a multimap (L, ⟦D¹⟧, R ▸ Z). So for two such arrows with the same ends there are two types:
- α ≡ β over the arrow type f →_g f′, with the ends fixed;
- α ≡ β over the multimap type (L, ⟦D¹⟧, R ▸ Z), with the ends free.

Both are sound, and they differ. In S¹ the loop l and the identity 1 are joined in the second sense, since [⟦D¹⟧, S¹] ≃ S¹ is connected. They are not joined in the first, since ΩS¹ ≃ ℤ. A checker or a reader that takes one for the other gets l ≡ 1. The grammar displays B, so the rules are right. The text of §8.1 speaks of "t ≡ u at parallel multimaps" and "moving between gaps" without saying which. *Repair:* one sentence in §3.2 or §8.1 with this example; that Inv(θ) for θ : a → b is over the arrow type of θ; and that only an arrow between multimaps changes its gap freely, while a higher cell keeps the gap of its boundary until the boundary is moved.

## 3. The three points of `gaps-and-invertible-cells.md` §3

1. *Lemma 1 at k: right.* With f := k* : Z/Y → Z/Y₁, the arrow λ is natural: (f/⟦D¹⟧) ; λ₁ ≡ λ ; f, by β of the right row and the slot action. Then (α ; f/⟦D¹⟧) ⊗ λ₁, α ⊗ ((f/⟦D¹⟧) ; λ₁), α ⊗ (λ ; f) and (α ⊗ λ) ; f are joined by (coh) and that cell. The definition of the square has the right order: m is the composite X ⊗ D¹ ⊗ D¹ → (Z′/D¹) ⊗ D¹ → Z′, with α in the first slot. And it is built from primitive formers only, so (CONN), (C1′) and the label `mix` no longer rest on a derived row.
2. *`data` at a middle gap: sound,* since currying R puts the slot last. See G1 for the statement.
3. *An identity in a gap leaves no trace: right.* It is a restricted along the collapse ⟦D¹⟧ → ⟦D⁰⟧ in its slot, so the device sends it to the identity on the node a. **G3 (wording).** Proposition 4 asks that the heads of A be bare. A bare head has no cells in its context, so a labelled cell in an inner gap can hardly occur in such a type. The useful statement is the one of `hr-without-a-rule.md` §2.8, where heads of the `inv` form at cell variables are allowed, and chapter 8 quotes it that way. (CEN) stays a rule in either case, so nothing depends on this.

## 4. Smaller points

- **G4 (sheet §4).** The list of where a term of type ≡ can come from omits inst(e; δ). The clause of CC is "for every χ, Inv(…)", so its cells come from an instance.
- **G5 (§3.9).** The outline of Dist says "Inv(the comparison of χ with the lift)". The sheet and chapter 9 say at every point of W, with a clause for the naturality cells. For a lax family there is no lift of the whole family by ℓ. The outline should say "at each point".
- **G6 (chapter 1, sheet §2).** "Operation-free" lists what is excluded. A list of what is allowed is safer now that there are new term formers: variables, coherences, and closed constants. (SLOT-coh) is already stated that way. A projection of an opaque element of a fibration type, for instance, is neither an operation symbol nor a binding former. It is closed, so I see no accepted type that it changes.
- *§9.3, The carrier datum, Status.* The exception for Lemma D item 3 can go for the absolute datum (`grpd-items-under-equiv-check-2026-12-23.md`). Its owner is "Derive groupoid marks from the core".

## 5. Items

| Item | Owner |
|---|---|
| G1, G2 before the merge; G3–G6 | "Decide whether the kernel needs marks" |
| The claim of §2 [argued here]: a reader | the coordinator assigns one |
| Re-reading of S92–S100 after the merge | "Find what was smuggled into the kernel" |
