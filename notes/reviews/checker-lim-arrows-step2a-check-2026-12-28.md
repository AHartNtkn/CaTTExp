# Review of PR 4159: tcut, directed 2-cells out of T (slice 2, step 2a)

I reviewed the PR head against origin/main (three-dot diff), built it in a worktree, and ran the corpus.

**Verdict: passes. There is one nit (G-1) and one note for step 2.** Plan point 2's orientation is right.

## What was run

- **Corpus:** passes.
- **Vignette 80 with `--cohinv-audit`:** 0 reads.
- **My probes:**

| Probe | Result |
|---|---|
| s : b →[2] c, the last gap written out | checks |
| nullary T, m : (▸ X) | checks |
| s : b →[0] c | refused |
| s : b →[1] c | refused |
| inv_l(tcut(s)) with s inv | refused (see the note below) |

## 1. The head ac_tunit_n

Its context is:

- V⃗, J, Z, T0, R : *;
- u : (V⃗ ▸ T0), g : T0 → R, e : (R, J ▸ Z), z : (▸ J);
- mp : (V⃗ ▸ R) with gb : g ∘ u ≡ mp;
- A : (V⃗, J ▸ Z) with rc : e ∘ (mp, 1) ≡ A;
- b : (V⃗ ▸ Z) with ke : A ∘ (1⃗, z) ≡ b.

Each ≡ entry contracts its variable right end: gb contracts mp, rc contracts A, and ke contracts b. What remains (V⃗, J, Z, T0, R, u, g, e, z) is a bare planar pasting context of objects and nodes.

The type is ((e ∘ (g, 1)) ∘ (1, z)) ∘ u ≡ b. After contraction, b is (e ∘ (g ∘ u, 1)) ∘ (1⃗, z). Both sides have the same planar image, which is u under g, plugged into e's first input with z in J, and both use every variable. So this is a (SLOT-coh) instance with ≡, and the statement is the one in the comment.

The instance's arguments line up with the context. J is I's carrier, z is x_ε, e is evr, b is the end, and ke is (arrow)'s κ_ε.

## 2. Where κ_ε comes from

κ_ε is (unit) of T at C := ([τ] ≡ k_X), with τ := (Z, b or c) and the morphism k := (h0, det_m(k) ; H), where h0 := M ∘ (1, x_ε). H's three hypotheses are each built by a rule:

- gb is (lift) of T at m, after det, using `Lift(1)` and `cone_det_at`;
- rc is the residual's own cell `Res(Cell(R))`, the rescell rule;
- ke is (arrow)'s κ_ε, `ArrK0` or `ArrK1`.

`infer` checks the morphism's cell against `sig_mor_ty`, and refl closes (unit) at the lift. tcut reads no label and makes no assumption, and the audit is clean.

## 3. Direction, and gaps other than the last

tcut(s) := mv(M[i], κ₀, κ₁), with κ_ε := esym(unit) : M[x_ε] ≡ [T; Z, end]. Because A ∘ (1, x₀) = b, the result goes [T; Z, b] → [T; Z, c]. The reverse is refused (vignette 80's first control).

`cell_parts` accepts a `Gap` type, so tcut does get handed a cell in an inner gap. It is refused only by accident: (arrow) puts I in the cell's gap, `cutc(r; …)` then curries the wrong input, and (lift) refuses the model. The messages for gaps 0 and 1 show this:

```
cutc(r; dlift(…)) has type lst(U0, U) -> (Z/V), expected lst(U, V) -> (Z/U0)
```

**G-1 (nit).** Refuse a cell outside the last gap before building anything, with a message that names the gap. The outcome is correct today. But the refusal depends on the residual's typing, and the message points at the wrong thing.

## 4. Vignette 80's controls

| Control | Refused because |
|---|---|
| the direction is the cell's | the type mismatch b→c against c→b |
| a cell of type ≡ | "tcut: expected an arrow type, got an ≡-type" |

Both fail for the reasons they name.

## Note for step 2: Inv of tcut

tcut(s) is not invertible when s is: `inv_l(tcut(s))` with s inv is refused by (DES), because M[i] has no Inv. That is not a bug in this PR. But step 2 will use tcut for the cones' arrow components, so Inv of Λ on cells into an arrow cone with invertible components will need Inv(Cut(s)) from Inv(s). The old former gives it by (LAM-inv).

Either derive it (Inv of A from Inv(s) by (arrow), then through cutc, the lift and evr), or add it to the "LamC (cone)" read that slice 6 already owns.

## Plan point 2: the orientation is right

Take the lax Gray boundary ∂^ε(c ⊗ e) = ∂^ε c ⊗ e ∪ c ⊗ ∂^{(−1)^d ε} e with c = i (d = 1) and e = i′. The square I ⊗ I′ (I first) then has

- source: (i′ at x₀) ; (i at x₁′);
- target: (i at x₀′) ; (i′ at x₁).

Now give the multimap the list (W, I, I′), where I is the modification's interval and I′ the arrow's. Its values are:

| Edge | Value |
|---|---|
| i′ at x₀ | c_f |
| i at x₁′ | m_x ▹ θ |
| i at x₀′ | m_y |
| i′ at x₁ | c′_f |

So the square is c_f ; (m_x ▹ θ) → m_y ; c′_f, which is exactly the old m_f.

That puts I′, the cell direction, **after** I. A 2-cell out of T in its own gap is then a cell in the last gap of (W, I ▸ A_y). This is the gap tcut handles, so the claim is right.

It also matches the dlift step. Σ : Q₀ →[1] Q₁ over (W, I′) sits in gap 1, before I′, which inserts I before I′. Its stated ∂ᵢ, Q₀[i] ; q → p ; Q₁[i], with Q₀[i] = c_f, q = m_x ▹ θ, p = m_y and Q₁[i] = c′_f, is m_f's type. dlift's own type check will catch any swap of p and q in the implementation.
