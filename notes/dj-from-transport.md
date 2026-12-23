# Directed J from transport along lax cells, at every level

*2026-12-23, thread "Find unbiased rules for the kernel", ledger S95 (b) and S58. [argued, checked with a repair]*

> **Checked 2026-12-23 (`reviews/dj-from-transport-check-2026-12-23.md`).** (DJ-uni) holds. In (DJ-sec), (c3) does not hold in a hom fibration, so "N_λ(φ̃) is `inv`" needs Lemma N of the check in place of (c1) and (c3). J1 and J3 there are also to be added.

## 0. Result

`dj-over-l.md` proves DJ_L at full height by a sketch (§12.4) in which a map is shown to be an equivalence by coinduction on homs. As a kernel derivation that would be a cyclic certificate concluding `inv`, which is false in C (`inv-certificates-uses.md`). Here is a derivation that uses no induction through homs. It uses the rules (FIB-tr), (tr-mark) and (tr-lift) of spec §9.2 and the derived (tr-cc), and nothing else about fibrations except the closure of distinguished families that is listed in §1.

Fix a : ⊤ → C and write X := a ↓ C, π : X → C. Let φ : a! ⇒ π be the comma cell, a cell between maps X → C, and ι := (a, 1_a) : ⊤ → X, so φι ≅ 1_a. Let q : E → C be `cocart`.

> **(DJ-sec).** For e : ⊤ → E over a there are a map h : X → E over C with hι ≅ e, and a distinguished λ : e! ⇒ h over φ.
>
> **(DJ-uni).** Let h, h′ : X → E be maps over C such that hφ̃ is distinguished (φ̃ is defined in §1). For every ρ : hι ⇒ h′ι over a, the type of pairs
>
>     κ : h ⇒ h′ over C,    s : κ ∘ hφ̃ ≅ h′φ̃ ∘ ρ!  over the identity
>
> has (LIFT) at every level: it has an element, and any two parallel cells of it are joined. Moreover κι ≅ ρ. If ρ is `inv` and h′φ̃ is distinguished, κ is `inv`.

The hypothesis of (DJ-uni) is one property of one cell. A map that preserves distinguished families satisfies it (§1), and so does the h of (DJ-sec) (§2).

## 1. The universal cell

φ̃ : ι! ⇒ 1_X is the cell of maps X → X given by the universal property of the comma: its part in C is φ, and its filler is a coherence. So πφ̃ ≅ φ, and φ̃ι ≅ 1.

**(a) The naturality cell N_φ(φ̃) is `inv`.** It compares φ ∘ a!φ̃ with πφ̃ ∘ φι!, and up to units it is the filler of φ̃, by the computation cell of the comma.

**(b) φ̃ is distinguished** for π. This is the criterion of DJ-cocart_L at every level (`former-certificates.md` §5, *dist*): a cell of a comma is distinguished iff its filler is `inv`. The filler of φ̃ is a coherence, and those of its naturality cells come from (a) by restriction.

**Closure used.** Each item is finite, or an instance of a finished certificate:
- (c1) a distinguished family restricted along any map W′ → W is distinguished, and so are its naturality cells, in the hom fibration (the clauses of `dist`, `reviews/fixed-marks-kernel-check-2026-12-23.md`, W2);
- (c2) `inv` families are distinguished (W2 there), and a composite of a distinguished family with an `inv` one is distinguished;
- (c3) *a distinguished family χ : s ⇒ T over an `inv` cell c is `inv`.* By (CYL-ind) on c, take c = 1. Then 1_s is also distinguished, by (c2), and (tr-cc) gives an `inv` cell v : T ⇒ s with v ∘ χ ≅ 1. So χ ≅ v⁻ is `inv`. In a hom fibration, use the D-image, or the same statement at v = −.

## 2. (DJ-sec)

Apply (FIB-tr) to φ, over the base X. Put h := pr₁ ∘ tr_φ ∘ (1_X, e!) and λ := λ_φ ▹ (1_X, e!) : e! ⇒ h. λ lies over φ and is distinguished, by (tr-mark) and (c1).

*hι ≅ e.* λι : e ⇒ hι is distinguished over φι ≅ 1, so it is `inv` by (c3).

*hφ̃ is distinguished.* Take the naturality cell of λ at φ̃:

    N_λ(φ̃) :  between  λ ∘ e!φ̃  and  hφ̃ ∘ λι!.

- e!φ̃ ≅ 1, because it factors through ⊤.
- N_λ(φ̃) is distinguished in the hom fibration, by (c1). It lies over N_φ(φ̃), which is `inv` by (a). By (c3) it is `inv`.
- So hφ̃ ∘ λι! ≅ λ. Since λι is `inv`, hφ̃ ≅ λ ∘ (λι!)⁻, and this is distinguished by (c2). ∎

This is the fact that `dj-over-l.md` §5.1 calls "h is strongly cocartesian", in the instance that (DJ-uni) needs. The long argument there works with the lax left adjoint ℓ and its counit. Here the naturality cell of λ is distinguished by the rule (tr-mark), and that is the whole point.

## 3. (DJ-uni)

χ := hφ̃ : hι! ⇒ h is a distinguished cell over φ, between maps X → E. Apply (tr-lift) at s := hι!, T := h, T′ := h′:

    (LIFT) for   (– ∘ χ) :  cells h ⇒ h′ over C   →   cells hι! ⇒ h′ over φ.

- *Existence.* θ := h′φ̃ ∘ ρ! is a cell hι! ⇒ h′ over φ. The filler at k = 0 is (κ, s).
- *Uniqueness, at every level.* The pairs (κ, s) are the fibre of – ∘ χ over θ. Two parallel cells of it are joined by the fillers at k ≥ 1.
- *κι ≅ ρ.* Restrict s along ι. Both φ̃ι are ≅ 1.
- *κ `inv`.* If ρ is `inv` and h′φ̃ is distinguished, θ is distinguished by (c2). Then (tr-cc) says that the filler κ is `inv`. ∎

**The k-cells.** Let κ, κ′ : h ⇒ h′ over C come with s, s′ for ρ, ρ′, and let σ : ρ ⇒ ρ′. Then s, h′φ̃ ◃ σ! and s′⁻ compose to a cell κ ∘ χ ⇒ κ′ ∘ χ over the identity, and (tr-lift) at k = 1 lifts it to κ ⇒ κ′, uniquely as before. Higher cells go the same way, each by one use of (tr-lift) at the next k. No marked cotensor and no hom of E is used.

**The datum s and the property "pseudo".** Spec §9.4 asks that the square of κ against φ̃ is pseudo, that is, that N_κ(φ̃) : κ ∘ hφ̃ ~ h′φ̃ ∘ κι! is `inv`. The two forms agree:
- If N_κ(φ̃) is `inv`, then (κ, N_κ(φ̃)) is a pair for ρ := κι.
- Conversely let s be given. The naturality at φ̃ of the two sides of s agree up to the `inv` cells N_s(φ̃). On the right it is N_{h′φ̃}(φ̃) with constants. On the left it is a pasting of N_κ(φ̃), whiskered by hφ̃ι! ≅ 1, with N_{hφ̃}(φ̃). The cells N_{hφ̃}(φ̃) and N_{h′φ̃}(φ̃) are the images of N_φ̃(φ̃), which is `inv`, because its part in C is N_φ(φ̃) and its filler is a coherence. So N_κ(φ̃) is `inv` by cancellation.

## 4. The counterexample to weaker hypotheses

Over D² there are h₀, h₁ : 0 ↓ D² → E that agree at ι and preserve cocartesian 1-cells, with no cell h₀ ⇒ h₁ that extends the identity (`dj-over-l.md` §4.2). This does not contradict §3, because h₀φ̃ is not distinguished. Its naturality cell at the vertical arrow (1, α) lies over α, and it would have to be the lift of α, which forces h₀(1, α) = α_!. The example has h₀(1, α) < α_!.

## 5. What this changes

- S95 (b): DJ_L at full height needs no Inv template. So no argument that we use needs one, and the condition (No Inv templates) costs no theorem that we have.
- `dj-over-l.md` §12.4 (the equivalence r_d) and the citation of Gepner–Heine for DJ_L become cross-checks.
- Encode–decode (spec §9.4) uses (DJ-sec), and (DJ-uni) at an `inv` ρ. For it, the hypothesis is that hφ̃ and h′φ̃ are distinguished, for maps X → X over C that preserve distinguished families.

This derivation rests on (tr-lift), which is a primitive rule and is stronger than (CF-1), (CF-hom) and (CF-wh). So it is a derivation in the present kernel, and not a new proof of DJ from the older rules.

## 6. What a check should look at

1. (a) and (b): that N_φ(φ̃) is the filler of φ̃ up to units, and that the naturality cells of φ̃ have `inv` fillers at every level.
2. (c3) in a hom fibration, which is a fibration over the base E × E: that (tr-cc) is available there at the opposite variance.
3. In §2, that the naturality family of λ at the generic arrow φ̃ : X ⊗ ⟦D¹⟧ → X is covered by the clause of `dist` about naturality cells.
4. In §3, that "complete evidence" (spec §9.2) is met by the evidence for hφ̃ in §2.
