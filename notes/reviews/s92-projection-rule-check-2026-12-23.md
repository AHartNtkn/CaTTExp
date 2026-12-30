# Check of `archive/s92-projection-rule.md` at the fibration marks

*2026-12-23, thread "Verify the repaired inner interchange proof". Ledger S92. By hand, at argument level. Read against spec §3.9 and §9.2 as of today, with the fixed list of marks, (FIB-coind) and its three stages. The coordinator asked for the weight to be on `cocart`, `cart`, `dist`, `dist-pres` and `cc`.*

## 1. Verdict

**Projections can be heads at the fibration marks, and no comparison rule is needed. The certificates have to be restated first (R1), and the note's reason for "no new rule" has to be replaced (R2).** As the certificates stand, removing the computation breaks the member of the naturality clause of `dist` in base change, groupoids, commas and the other certificates that build their own evidence. The repair adds no rule.

## 2. What the computation did

`dist` is read from evidence e for p: its component clause says that ε^♮ at θ is `inv`, and ε^♮ is a projection of e. So the type of a `dist` judgment contains e. Write dist_e(θ). `dist-pres`, (CF-wh) and `cc` contain it through `dist`.

Take the comma certificate, with e its instance for b ↓ G. Its `dist` part is checked in two steps, and both used the computation:
- *Component.* The clause asks that π_ε(e) at (v, φ) is `inv`. The recipe shows it for the recipe's own ε^♮. These were equal by definition.
- *Naturality.* The clause asks for dist_{e_h}(N_θ), where e_h is the evidence for the hom map that e projects to. The member is an instance of the dual template, and concludes `dist` for the *member's* evidence e′. These were equal too. With heads, e_h is a projection of e and e′ is another piece of evidence. (FIB-coind) asks that a member concludes the clause's mark "as written". So the member no longer fits. It cannot be corrected afterwards either, since moving an instance from e′ to e_h would put it under other evidence.

The note says of the clause marks only that they come "by the evidence head proj_i(t; e)". It does not look at a mark whose *statement* contains evidence. `dist` is the first such mark.

## 3. The repair

**R1. State every template of stages 2 and 3 for arbitrary stage-1 evidence.**
> *Example (comma).* Θ has b, G, **any e : (b ↓ G) `cocart`₁**, and a family θ = (v, φ) with φ `inv`. Conclusion: dist_e(θ).
> - *Component.* Let (ℓ₀, η₀, ε₀, τ₀) be the explicit cells of §5 of `former-certificates.md`. Then ε₀ at θ is `inv` because φ is. By the cells ζ of `property-certificates.md` §4.1, ε₀ ≅ π_ε(e) ∘ ζ_ℓ r with ζ_ℓ `inv`. So π_ε(e) at θ is `inv`, by (INV-fac). This is complete evidence.
> - *Naturality.* The clause asks for dist_{e_h}(N_θ), with e_h the projection of e at the hom map. Up to the displayed limit comparison κ, the hom map is H ↓ u′, and e_h moved along κ is *some* evidence that it is `cart`₁. So the member is κ · inst of the dual template, with e := e_h moved. It matches as written.

The evidence in σ is complete: e is a variable, or a finished stage-1 instance, which the stage rule allows (V1 of `fib-coind-check-2026-12-23.md`).

The same change works for the others:

| Certificate | What Θ gets |
|---|---|
| base change (§3; §8.2, second part) | evidence d for f*p, besides e for p: "q θ is dist_e ⟹ θ is dist_d", and the converse |
| groupoids (§4), groupoidal bases (§7.1), equivalences (§7.2) | any evidence e for p |
| commas (§5), commas of two maps, pullbacks, composites, full sub-objects, sections (`k-core-inputs.md`, Lemmas 1, 3–6) | any evidence for the constructed map, besides those of the given ones |
| Lemma C, and Lemma N of `dj-from-transport-check-2026-12-23.md` | the same, for the comma or the fibration in the conclusion |
| §7.3, §8.1, §8.2 (restriction), §8.3, §8.4 | nothing: they already take evidence from the generic context, and their instances are at its projections |

The table is from the statements. I wrote out the comma and base change. The others have the same two steps.

**Independence of evidence, in the kernel.** The special case with no construction is a certificate that the notes state only in words:
> **(EI)** Θ: p, any e, e′ : p `cocart`₁, and θ with dist_e(θ). Conclusion: dist_{e′}(θ).
> *Component:* ε ≅ ε′ ∘ ζ_ℓ r and (INV-fac). *Naturality:* the naturality clause of the hypothesis gives dist_{e_h}(N_θ), and the member is the dual instance at (e_h, e′_h, N_θ).

N_θ does not mention e, so this fits as written. By (EI), `dist-pres`, (CF-wh) and `cc` do not depend on the evidence either: change the hypothesis one way and the conclusion the other. These are finished certificates used in complete evidence.

**R2. The comparison is a term at each level, not a certificate instance.** §2 of the note takes the comparison to be cert_Q(e_π, e), "a template instance" for ≈_Q. In the present spec ≈_Q is not one of the marks a certificate can conclude, and (PROP) is gone. What is true is enough:
- at one level, ζ_ℓ, ζ_ε, ζ_η and ζ_τ are finite terms in the two sets of cells (ℓ, η, ε, τ) and their `inv` evidence. So the heads and the recipe's cells are compared by a term. This also removes H3 of `kernel-soundness-53-54-check-2026-12-23.md`, since the construction is on cells;
- the hom clause marks p_{x,y}, which mentions no clause cell. So the comparison one level up does not lie over the one below, and it is again a finite term. No tower of comparisons is ever formed in the syntax;
- where a statement about all levels is needed, it is (EI).

**R3. Stage 1 of e.** (CF-wh) is part of `cocart` evidence, and its statement contains dist read from the *same* evidence. While a certificate is being checked, that is its stage-1 instance e₁. For the finished e, it is the projections of e. With heads, π_ℓ(e) and π_ℓ(e₁) are different terms. *Repair:* say that `cocart` evidence is a pair (e₁, w), that ℓ^♮, η, ε^♮, τ_ℓ and the hom evidence are projections of e₁, and that e₁ of a certificate instance is its stage-1 instance. Or read (CF-wh) for every e₁, which is the same by (EI). The first is a choice of notation for evidence. It identifies no cells, so it is not a β-rule in the sense of S92.

## 4. The other forms of evidence

- *Primitive heads* (DESC₀, (LOC-fib), DESC^−). Their projections are the rule's own outputs, which are heads already. Nothing changes.
- *(S-intro).* The heads are compared with the given cells by ζ. The evidence for the hom maps is compared through (EI).
- *ind evidence, and members κ · m.* Spec §3.9 defines πᵢ(ind(…)) as ind at the clause. As heads, they are compared with that by ζ. Nothing in chapter 9 needs the equality: the uses are of `dist` and of ℓ^♮ as given data.
- *(tr-lift)* takes `dist` evidence for the heads of p's evidence. A user who has shown `dist` for the explicit lift of a comma uses R1's template.
- *Checking gets simpler.* Two `dist` types agree iff their evidence agrees as syntax. No normalisation of projections is needed.
- *Gluing.* `kernel-soundness.md` §53.1, as repaired: the displayed choice is made in the evidence. At `cocart` the space of pairs (tower, path to the recipe's tower) is contractible, with the path given by the ζ at each level.

## 5. At `inv`, briefly

It matters only if marks stay (S101). The chain from linv(e) to s in §2 is right. It is also compatible with λ(e) and l: replacing (s, l) by another left inverse changes the cell l⁻ · s r t · l : s′ ; t ⇒ 1 by a factor that cancels, so the triangle over 1 commutes up to an `inv` cell. The note says only that this is "the rest of Inv's certificate". §3, (S-proj-cmp), has no use with the fixed list. I read it for the gluing only.

## 6. What is left

| Item | Owner |
|---|---|
| R2, R3 in the note, and the spec text for (S-proj) once R1 is done. Until then the exception in spec §0.3 stays | "Settle the kernel mark judgment" (S92) |
| R1 and (EI), written in `former-certificates.md` §9 with this check. They need a reader | to be assigned by the coordinator; ledger S92 |
