# Which derivations use a tower certificate for `inv`

*2026-12-23, thread "Find unbiased rules for the kernel", ledger S95. A search of the spec, the live notes, the reviews, `rocq/` and `archive/agda/src/`, for `clock`, cyclic certificates and `fixE`, entailments into Inv, and arguments "by coinduction". [survey; the lemma of §2 is argued, unchecked]*

## 1. Answer

- **`clock`: no derivation uses it.** It occurs in its own soundness proofs, in lists of evidence forms, and in one Agda example. It is now out of the spec and the sheet.
- **No derivation of the kernel uses a cyclic certificate, or an entailment, that concludes Inv.** So the kernel could forbid them without losing a derivation that we have.
- Two things would be lost to a user (§4), and one argument outside the kernel could no longer be brought in as it stands (§3, last row).

## 2. What exactly has to be forbidden

A cyclic certificate as such does no harm. `cocart` and `cart` need them, because (CF-hom) goes on through all levels. The tower that is false in C arises only when a chain of *Inv* marks has no end.

> **(No Inv templates).** No template of a certificate has the conclusion "s carries Inv". A member for a clause marked `inv` is complete evidence (`plain e`), never an instance.

**Lemma [argued].** 1. An acyclic certificate for Inv is not needed: its instances have evidence by inv-intro. 2. Under the condition, every `inv` that the certificate of any scheme supplies has finite evidence.

*Proof.* 1. Unfold the instances. The unfolding ends, since the family has no cycle, and each step is an inv(t; s, s′, l, r; e_l, e_r) with the recipe's cells and the evidence already obtained. 2. The projection of a certificate instance onto a clause marked `inv` is the recipe's cell, with the evidence of its member, which is `plain e` with a substitution applied. ∎

Entailments P ⊑ Inv are certificates of this kind, so the condition covers them. An entailment that needs finitely many steps is a lemma by inv-intro. For HAdj it is inv(t; s, s, ε, η⁻; …), with the inverse of η and its marks from (DES).

The condition is a check on the names in a certificate. It is stable under substitution. It leaves no tower source of `inv`: `clock` is gone, `fixE` onto an `inv` clause is finite by 2, and entailments into Inv are excluded. A variable marked `inv` can then be filled only by finite evidence. So the reason for not stating (EQ-pt), (CYL-ind) and (S-conj) in C, that a variable may be filled by a tower, goes away. Whether soundness in C then holds for the whole kernel is for "Prove the whole kernel sound" to say.

## 3. The uses

| Where | Certificate | Does it conclude Inv? | Without Inv templates |
|---|---|---|---|
| `cocart`, `cart`: base change, maps between groupoids, comma objects (`former-certificates.md`; `kernel-soundness.md` §45) | mutual, cyclic through (CF-hom) | no. Their `inv` clauses have finite evidence, from (DES), coherences and pullback of `inv` cells | unchanged |
| property certificate of `cocart`, `cart` (`property-certificates.md` §4.1) | mutual, cyclic | the ζᵢ are `inv` by finite terms at each level; the recursion is through the marks `cocart` and `cart` | unchanged |
| property certificates of `grpd_k`, `linv_p`, `trunc n`, `mix` (`object-mark-certificates.md`) | not cyclic; "none is tower-sourced" (§5 there) | no | unchanged |
| preservation of lifts in the derivations of `collage-rule.md` §§4–5 | recursion through all levels, a finished certificate | it concludes preservation. Its comparisons at each level are asked to be `inv` | unchanged. Each comparison is `inv` by finite evidence (confirmed, `reviews/fixed-marks-kernel-check-2026-12-23.md` §7) |
| (S-coh₁) (`coh1-and-clock.md` §1) | cyclic for a cyclic scheme | no. An `inv` clause has (COH-inv) or ind evidence, which is finite | unchanged |
| closure of RInv and LAdj (`mark-schemes.md` §9.2) | cyclic | no | unchanged |
| closure of Inv under composition (`Schemes/`, `compCert`) | a toy instance | yes | not needed: (OP-inv) |
| P ⊑ Inv (`kernel-soundness.md` §46.1) | cyclic | yes | this is the counterexample in C, not a use |
| the support of LAdj (`mark-schemes.md` §8) | cyclic, if written as a certificate | yes | a remark about models. The kernel uses HAdj, whose entailment is finite |
| corecursive (EQ-pt) (`collage-rule.md` §9) | would be cyclic | yes | "nothing needs it" (stated there) |
| marks on lifts, by "a postfixed point of coinductive invertibility" (spec §3.3, `marks-soundness.md` §11) | a proof about the model | – | for C there is the other case, §12 there |
| `free-objects-proofs.md`, Theorem 1 and Corollary 1 | a proof about a tower of homs | – | not a kernel derivation |
| uniqueness of lifts in DJ_L at full height: "r_d is an equivalence" by coinduction on homs (`dj-over-l.md` §12.4) | not a kernel derivation; as one, it would be cyclic for Inv | yes | **the one real case.** DJ-uni_L is used by encode–decode at an invertible ρ, and by the total-space formula G₁-tot |

*The last row.* The spec derives DJ_L by Riehl–Verity's argument, with interchange at invertible factors, and cites Gepner–Heine at full height. §12.4 was written to replace the citation. If it is to become a kernel derivation, the step "a map that is surjective on points and an equivalence on homs is an equivalence" would be (EQ-pt), and the premise on homs would be the same statement one level up, without end. That is the corecursive form of (EQ-pt), which is false in C. So under the condition DJ_L at full height needs another proof. Two candidates: (tr-lift) with (tr-cc), which give existence and uniqueness of lifts at every level as rules; or the comma certificate with ε^♮, where only `cocart` recurs. I have not tried either.

## 4. What a user would lose

- *The pattern of `clock`,* two directed cylinders whose composite is invertible.
- *Cells that are invertible only by a tower,* such as an LAdj-cell without a mark `inv` on its unit and counit. In C they need not be invertible, so this is the difference between the two notions of invertibility. The user declares the cell `inv`, or uses HAdj.

`inv` is incomplete with either choice, since invertibility in free models is not recursively enumerable (`marking-alternatives.md` §10).

## 5. Recommendation

Add the condition to the certificate format in spec §3.9. It removes no derivation that we have, and it is what the restriction to C asks for. For DJ_L at full height there is now a route without Inv templates (`dj-from-transport.md`, argued, unchecked). It uses (tr-lift) in place of the coinduction.
