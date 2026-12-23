# Directed J from transport along lax cells, at every level

*2026-12-23, thread "Find unbiased rules for the kernel", ledger S95 (b) and S58. [argued, checked with a repair]*

> **Checked 2026-12-23** (`reviews/dj-from-transport-check-2026-12-23.md`). (DJ-uni) holds. The gap found in (DJ-sec) is repaired by Lemma N (§1.1), and J1 and J3 are in the text. Lemma N, with its pasting identity, was read a second time in `reviews/fib-tr-ghf-dist-closure-lemma-n-check-2026-12-23.md` §§3–4 and holds. So directed J is derived at every level, at argument level.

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
- (c3) *a distinguished family χ : s ⇒ T over an `inv` cell c is `inv`.* T lies over the end of c, so move it back along c: this gives T° over the start of c and an `inv` cell m : T° ⇒ T over c. By (c2), m⁻ ∘ χ is distinguished over an identity. So is 1_s, and (tr-cc) gives an `inv` cell v : T° ⇒ s with v ∘ m⁻ ∘ χ ≅ 1. So χ is `inv`. *This is for an absolute fibration.* In a hom fibration, which is a fibration over E × E, `dist` tests naturality only along vertical arrows, and the statement is false for general families (the review, §2). Lemma N takes its place.

### 1.1 Lemma N

> **Lemma N.** Let λ : f ⇒ g be a `dist` family between maps W → E, over c. Let z : a ⇒ b be a cell between maps V → W such that N_c(z) is `inv`, as a family over V. Then N_λ(z), between gz ∘ λa and λb ∘ fz, is `inv` as a family over V.

*Proof* (from the review, §3). Show that N_λ(z) is `dist` for the terminal fibration, and use (tr-cc) with the identity over ⊤. The evidence is a certificate with one template and its dual. The template is the Lemma itself over a generic base T, with λ and z vertical over T and the conclusion `dist` over T.
- *Components.* At a point v, N_λ(z_v) is distinguished in the hom fibration, over an `inv` cell. A distinguished arrow d : e → e′ over an `inv` u is `inv`: the universal property of d at (1_e, u⁻) gives r with r d ≅ 1, and its uniqueness half gives d r ≅ 1 (`reviews/fib-tr-ghf-dist-closure-lemma-n-check-2026-12-23.md` §3).
- *Naturality.* Let β be the generic vertical arrow of V and z_β := N_z(β). The naturality cell of N_λ(z) at β is N_{N_λ}(z_β), by (P) below. N_λ is `dist` over T₁ := E ×_T E, by the naturality clause of λ, and N_{N_c}(z_β) is `inv`, by (P) for c. So this is an instance of the dual template. ∎

> **(P)** N_{N_λ(z)}, at the generic arrow β of V, and N_{N_λ}(z_β) are the same cell, up to `inv` comparisons.

*Proof.* Write I for ⟦D¹⟧ and U₁ := [I, U] for an object U, with evaluation ev_U : U₁ ⊗ I → U. A cell between maps U → E is a map U ⊗ I → E, and an arrow of maps U → W is a map U ⊗ I → W. For λ : W ⊗ I → E the naturality cell, before it is written as a globe, is
```
N_λ := λ ∘ (ev_W ⊗ I) : W₁ ⊗ I ⊗ I → E,     N_λ at y : U ⊗ I → W  is  N_λ ∘ (ŷ ⊗ I ⊗ I),  ŷ : U → W₁ the transpose of y.
```
So N_λ(z) ≅ λ ∘ (z ⊗ I), since ev_W ∘ (ẑ ⊗ I) ≅ z.
- *Left side.* It is N_λ(z) restricted along ev_V, that is λ ∘ (z ⊗ I) ∘ (ev_V ⊗ I ⊗ I) ≅ λ ∘ (ζ ⊗ I), with ζ := z ∘ (ev_V ⊗ I) : V₁ ⊗ I ⊗ I → W.
- *Right side.* ζ is the cell z_β = N_z(β). Its transpose in the last factor I is a map ζ̂ : V₁ ⊗ I → W₁, an arrow of maps V₁ → W₁. The value of N_λ at this arrow is N_λ ∘ (ζ̂ ⊗ I ⊗ I) = λ ∘ ((ev_W ∘ (ζ̂ ⊗ I)) ⊗ I) ≅ λ ∘ (ζ ⊗ I).

The two sides are the same map on V₁ ⊗ I ⊗ I ⊗ I. The comparisons used are the β of the lax cotensor, functoriality of ⊗ and associativity of ⊗, all `inv`. Writing the cubes as globes adds the same whiskers on both sides, because it is done on the factors I ⊗ I ⊗ I alone. ∎

## 2. (DJ-sec)

Apply (FIB-tr) to φ, over the base X. Put h := pr₁ ∘ tr_φ ∘ (1_X, e!) and λ := λ_φ ▹ (1_X, e!) : e! ⇒ h. λ lies over φ and is distinguished, by (tr-mark) and (c1).

*hι ≅ e.* λι : e ⇒ hι is distinguished over φι ≅ 1, so it is `inv` by (c3).

*hφ̃ is distinguished.* Take the naturality cell of λ at φ̃:

    N_λ(φ̃) :  between  λ ∘ e!φ̃  and  hφ̃ ∘ λι!.

- e!φ̃ ≅ 1, because it factors through ⊤.
- N_φ(φ̃) is `inv` by (a). So N_λ(φ̃) is `inv`, by Lemma N at z := φ̃ and c := φ.
- So hφ̃ ∘ λι! ≅ λ. Since λι is `inv`, hφ̃ ≅ λ ∘ (λι!)⁻, and this is distinguished by (c2). ∎

This is the fact that `dj-over-l.md` §5.1 calls "h is strongly cocartesian", in the instance that (DJ-uni) needs. The long argument there works with the lax left adjoint ℓ and its counit. Here the naturality cell of λ is distinguished by the rule (tr-mark), and that is the whole point.

*h preserves distinguished families* (J3 of the review). This is what spec §9.4 asks. Let τ : x ⇒ y be a family in X whose filler is `inv`.
- N_φ̃(τ) is `inv`, since its part in C is that filler. So hτ ∘ hφ̃x ≅ hφ̃y, and hφ̃x and hφ̃y are distinguished.
- Let λ′ : hx ⇒ T be the lift of hx over πτ. Then λ′ ∘ hφ̃x is distinguished, so hφ̃y ≅ w ∘ λ′ ∘ hφ̃x with w `inv`, by (tr-cc).
- By uniqueness of lifts through hφ̃x, hτ ≅ w ∘ λ′, which is distinguished by (c2). ∎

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

## 6. What is still to be read

The four points listed here before were checked. (a), (b), the naturality at φ̃ and the complete evidence are right, and (c3) in a hom fibration was wrong. Lemma N and `former-certificates.md` §§8.1–8.4 were read in `reviews/fib-tr-ghf-dist-closure-lemma-n-check-2026-12-23.md` and hold. That review argues (P) with the cube λ ∘ (z ⊗ I) restricted along β, which is the same comparison as in §1.1. Nothing is open here.
