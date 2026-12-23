# Check of the plan notes/checker-lim-mu-retirement.md (PR 3985)

*2026-12-23, by "Review the checker's new features". I read the translation table against sheet §6 ((lift), (unit), "The rule") and §11 (*Uniqueness*, *Arrows into a limit*), and I checked the old formers' types in vignette 04.*

## Verdict: the plan is sound, with three corrections to the table (E-1 to E-3)

No former in the table would still read a label. Its right-hand column uses only:
- cells of type ≡ from (lift), (unit), (lift→) and (unit→), and their |·|;
- morphisms;
- the datum derived by (GRPD-intro).

The diagram's `inv` mark on an arrow decides whether the cone entry is → or ≡. That is part of the signature's declaration, not a read of Inv. The mark read by (T-lim) stays until slice 6, as the Risks section says.

### E-1: beta and beta' are swapped

In vignette 04, the old `beta(prod(A, B); W; u, v; a)` has type `comp(Lam(…; u, v), pi(…; a)) -> u`, that is, [c⃗] ; π_v → c_v. The sheet's (lift) cell is e_v : c_v ≡ [c⃗] ; π_v, as in "for the product the cell of (lift) at a reads f ≡ ⟨f, g⟩ ; a", so |e_v| : c_v → [c⃗] ; π_v. So:

- **beta := |e_v⁻¹|**
- **beta' := |e_v|**

Here e_v⁻¹ is the ≡ inverse, a coherence (esym).

### E-2: eta's (unit) instance

The plan has "u : f ≡ [f ; π⃗] by (unit) at C := (h_X ≡ f) with p := refl". At the lift, that C would be [f ; π⃗] ≡ f, which refl does not inhabit. The sheet's instance (§6 after (unit), and §11 *Uniqueness*) is:

- C(h) := ([τ]_X ≡ h_X), with τ := f ; π⃗ and p := refl_{[τ]}.
- Read at h := f, with refl at the entries, it gives [f ; π⃗] ≡ f.

The old `eta(top; f) : Lam(top; W; ) -> f` is [f ; π⃗] → f. So **eta := |that cell|**, with no inverse. This is the same shape as vignette 65's `ResUnit{ s | l | [g c => cutc(l; s) == g] | f, k | refl(cutc(l; s)) }`.

### E-3: LamC at an entry that is a leg

As the sheet states it, (lift→) is for a cone Δ = (Δ₀, r) whose *last entry r is a cell*. For "the entries one at a time" the plan also needs the step where the last entry is a leg a_v : W → A_v. There, an arrow f → f′ into ∀(Δ₀, a_v) is given by:
- an arrow into ∀Δ₀, and
- an arrow f ; υ_{a_v} → f′ ; υ_{a_v},

by (lift) of the cone in multimaps (W, I ▸ ·), followed by (arrow) at j = 0 ("Structures in multimaps", §11). That is not (lift→).

The table should name both steps:
- (lift→) for cell entries;
- (lift) in multimaps with (arrow) j = 0 for leg entries.

This matters for slice 3, so that LamC over a product, which has no cell entries, is not left without a former.

### The rest ✓

- **Lim as Last{…}.** Vertices become legs, arrows become cell entries a_v ; x → a_w, or ≡ when marked inv, and 2-cells become entries one dimension up. This is the sheet's cone, with the same orientation as the lax pullback in §6.
- **pi as ups.** This holds at legs and at arrow legs.
- **Lam as (lift) at the carrier.**
- **betaC, betaCU and betaCL as the two ≡ cells of (lift→).**
- **Mu as First, rec as (lift), and cone as morphisms.**
- **(T-lim) and (O-init) as the derived datum.**

The Risks section is right that the ends written by (nat) can differ syntactically from the old ones. E-1 and E-2 are exactly the kind of difference that a slice's full corpus run would show.

| Item | Owner |
|---|---|
| E-1, E-2, E-3 in the table, before slice 1 lands | "Build a runnable kernel checker and dogfood proofs" |
