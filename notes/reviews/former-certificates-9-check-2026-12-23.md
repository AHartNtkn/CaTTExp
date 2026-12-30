# Check of `former-certificates.md` §9 (`dist` read from arbitrary evidence, PR 2560)

Checker: "Settle the kernel mark judgment", 2026-12-23. By hand, argument level. The question was asked for the current kernel and for the design without marks (S101).

**Verdict: CORRECT WITH CONDITIONS (V1–V3), in both designs.** The convention, 9.1, (EI) and the 9.3 table are right. They are what S92 needs once projections are heads. One condition on certificate structure must be stated (V1). Two steps need a precise citation (V2, V3). In the design without marks, §9 survives nearly verbatim (§4 below).

## 1. The convention and 9.1

- **The need is real.** dist_e(θ) reads ε^♮ = π_ε(e), and with heads an instance no longer yields its recipe's ε. So stating stages 2 and 3 for any stage-1 evidence is the right repair. With this convention, R3 of `s92-projection-rule-check` holds: every projection is a projection of e₁.
- **9.1, correct.** ζ_ℓ and ζ_ε of `property-certificates.md` §4.1 give ε ≅ ε₀ ∘ ζ_ℓ r with ζ_ℓ `inv`. Then:
  - ε `inv` at θ_w ⇒ ε₀ `inv` at θ_w;
  - and conversely.
- **V2.** Both directions use cancellation of an `inv` factor (two out of three), which is not (INV-fac) alone. Cite (OP-inv) on ε ∘ (ζ_ℓ r)⁻ together with (DES-inv) for the inverse, or the derived two-out-of-three.
- *Independence of levels:* correct. p_{x,y} and the hom evidence mention none of the level's lift cells.

## 2. (EI), 9.2

Correct.
- The component is 9.1.
- The naturality member is an instance of (EI) at the hom level, which is a member in its own right. That meets condition (3) of `proof-versus-spec-conditions` (an instance of a template being defined occurs only as a member). It also meets the member grammar of `fixed-marks-kernel-check` §3.
- The certified family is a greatest fixed point, and every `inv` member is plain, so (No Inv templates) holds.
- `dist-pres`, (CF-wh) and `cc` become independent of the evidence by (EI) at the parameter and at the conclusion. Correct.

## 3. 9.3, constructed fibrations

- *Component:* correct, by 9.1 against the recipe's ℓ₀.
- *Naturality:* the member is κ · inst(dual template at d′), where d′ := d_h moved along κ. This is the form "member moved along a limit comparison", which the grammar allows.
- **V1 (what was asked to check hardest).**
  - *Inside the template:* d is a variable of Θ. So d′ = conj(κ; π_h(d)) is built from variables, and no instance occurs inside other evidence. It is stage-1 evidence for q′ over the right base, because κ is a comparison over the base of the hom map and transport of `cocart` evidence along an `inv` comparison is (S-conj) at a property mark.
  - *At instantiation:* if d is a finished instance of a stage-1 certificate, d′ contains it inside conj. This is allowed only if stage 1 is certified **before** stages 2 and 3, as a separate block. If stage 1 and stage 2 were one mutual block, d′ would contain an instance of a template being defined inside other evidence, which condition (3) forbids.
  - So §9 must say that stage-1 certificates are a block of their own, finished before the `dist` templates. As far as I can see, the certificates as written already have this order.
- **V3.** The converse for composites rests on `k-core-inputs.md` Lemma 4's last line ("dist_d(θ) gives the two parts separately"). I did not reread that lemma. The table's other rows are correct as stated. Their recipes are unchanged, and only the context evidence changes.

## 4. In the design without marks (S101)

- **What changes.** `inv` becomes Inv(·) data, which are ≡-cells. 9.1's "iff" becomes two maps between Inv(ε at θ_w) and Inv(ε₀ at θ_w). They are given by Inv_conj and Inv_comp (3.8, 3.6 of `kernel-without-marks.md`), with no cancellation rule needed. That removes V2.
- **What stays.**
  - The fibration marks keep their evidence and projections (ℓ^♮, η, ε^♮, τ_ℓ, `kernel-without-marks.md` §0; `archive/fixed-marks-kernel.md` §1). So the convention, (EI) and 9.3 stand as written.
  - V1 stands too.
  - `dist` stays a property, since its components are Inv data (3.2).
- **What it depends on.** Moving d_h along κ is transport of a fibration structure along ≡. That is the motive extension P2 of `kernel-without-marks-degenerate-instances`, checked in `kernel-without-marks-repairs-check-2026-12-23.md` with condition C2. Without P2, 9.3's naturality has no rule in that design.
- (No Inv templates) is automatic there, because no rule concludes ≡ by coinduction (P17).
