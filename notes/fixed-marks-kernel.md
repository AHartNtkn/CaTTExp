# The kernel with a fixed list of marks

*2026-12-23, ledger S97. By "Find what was smuggled into the kernel". Follows item 6 of `reviews/kernel-smuggling-review-2026-12-22.md`. Argument level. **Checked 2026-12-23** (`reviews/fixed-marks-kernel-check-2026-12-23.md`): the list and the uses are right. The rule (FIB-coind) was unsound as first written and is replaced below; the new form is sound in both models (`reviews/fib-coind-check-2026-12-23.md`, with fixes V1–V4). **In the spec since 2026-12-23** (spec §3.9, sheet §4). The spec text is the current statement of the rule.*

## 0. Result

**The list of marks can be fixed. The list of certificates cannot, and my review was wrong to suggest it.**

- *Marks.* With `inv`, `ps`, `cocart`, `cart`, `dist`, `dist-pres` and `cc` as the only schemes, every use in chapters 6–9 goes through. (`dist-pres` was missing from the list in the review. (CF-wh) needs it.) Declarations of schemes, the condition on declarations, (S-coh₁) with its generic check, and (PROP) all leave the kernel.
- *Certificates.* Chapters 6–9 and the proofs behind them use many more closure facts about `cocart` than the three that spec §9.2 lists, and two groups of them were found on 2026-12-22 alone (§3). A fixed list would grow with each new theorem. What the kernel needs is one rule, coinduction for the fibration marks. It can be limited to conclusions `cocart`, `cart`, `dist`, `dist-pres` and `cc`.
- *No certificate need conclude `inv`* (§4). The survey `inv-certificates-uses.md` says the same, with one argument outside the kernel still to settle (DJ_L at full height).
- *`cocart` is a property* (`property-certificates.md` §4.1, unchecked). If this holds (§5), no mark of the kernel has evidence that needs comparing. Then the judgment e ≈_c e′ leaves too, and the hard case of S92 becomes the easy one.

## 1. The fixed list

| Mark | On | Concluded by |
|---|---|---|
| `inv` | a cell | its clauses (ch. 3 §3.3), inv(t; …), `can`, ind, `eqpt` if kept |
| `ps` | a cell | (OP-ps), (INV⇒PS), (MIX-intro), ind |
| `cocart`, `cart` | a map over a base T (T = ⊤ is the absolute case; the same for the three marks below) | (DESC₀), (LOC-fib), certificates, and explicit data for the first level with evidence for the hom maps |
| `dist` | a family of cells in a fibration | (tr-mark), certificates |
| `dist-pres` | a map of fibrations | certificates; (LOC-fib) for its unit; (DESC-cc) at maps; it is a clause of `cocart` |
| `cc` | a cell over the base between maps of fibrations | certificates; the fillers of (DESC_{k+1}) and (DESC-cc) |

Object marks stand for entries (S90(o)), and gap marks for one `inv` square (E32 (5)). So neither is a scheme here. Gap marks stay a built-in judgment until E32 (5) is adopted. (FULL-mark), (S-conj) and (opq-mark) conclude every mark.

Each clause list is written once, in chapter 3 or 9. The generic rules become these instances:

| Generic rule | What is left |
|---|---|
| (S-mark), (S-sub) | unchanged |
| (S-proj) | the inverses and cancellation cells of `inv`; ℓ^♮, η, ε^♮, τ_ℓ and the hom evidence of `cocart` and `cart` |
| (S-intro) | inv(t; …), and the introduction of `cocart` and `cart` |
| (S-∀) | (PS-fac); `dist-pres` at a `dist` family; `cc` at a `dist` cell; `dist` at a component or a naturality cell |
| (S-coh₁) | nothing. Its job for `inv` is done by (COH-inv), it does not apply to maps, and chapters 6–9 do not use it |
| (PROP), ≈_P | no rule. That each mark is a property is a theorem about a fixed list |
| certificates | §3 |

## 2. Chapters 6 to 9

| Place | What it uses | Goes through? |
|---|---|---|
| ch. 6, limits and BREP | `inv`, `ps` on entries | yes |
| ch. 6 §6.8, FULL | `inv`, `ps`, object marks, `trunc n` of a fibre. "Property schemes" are allowed, and no instance in the chapters uses one that a user declared | yes. The condition becomes "a mark of the list". For `cocart` and `cart` this rests on §5 |
| ch. 6 §6.9, cores | `inv`, `mix`. The k-cores use closure of `cocart`: §3 | yes, with §3 |
| ch. 7 | `inv` on entries. INIT already refuses user schemes in Δ | yes |
| ch. 8 | `inv`, gap marks | yes |
| ch. 9 §9.1 | telescopes only | yes |
| ch. 9 §9.2, descent | all of the list. `cc` on the cells of Fib(X) | yes, with §3 |
| ch. 9 §9.3 | marks on entries come from the table there | yes |
| ch. 9 §9.4–9.9 | `cocart` through descent and commas | yes |
| cylinder induction | a mark on the moved cell. Comparisons at `cocart` and `cart`: §5 | yes |

I searched these chapters, and the notes that carry their proofs, for user schemes (RInv, LAdj, HAdj) and for (S-coh₁). There is no use. The "half-adjoint improvement" that several certificates cite is a term and not the scheme HAdj.

## 3. The certificates that the mathematics uses

| Statement about `cocart` (with its `cart` dual) | Where | Listed in spec §9.2? |
|---|---|---|
| base change | `former-certificates.md` §3 | yes |
| maps between `grpd_1` objects | §4 there | yes |
| commas of a family | §5 there | yes |
| groupoidal bases, so every Y → ⊤ | §7.1 there, for the derivation of (EQ-pt) | no |
| equivalences | §7.2 there, the same | no |
| `inv` families are `dist` | §7.3 there, the same | no |
| commas of two maps | `k-core-inputs.md` Lemma 1 | no |
| pullbacks of preserving maps | Lemma 3 there | no |
| composites | Lemma 4 there | no |
| full sub-objects stable under transport | Lemma 5 there | no |
| sections over a groupoid | Lemma 6 there | no |

`cocart` has one clause for each level of homs, so a proof that a new map is `cocart` has to be corecursive. No finite list of rules replaces that. The templates of the table call each other (the hom map of a comma is a comma, that of a pullback is a pullback), and nothing suggests that the list is complete.

So the rule stays, limited to the fibration marks:

> **(FIB-coind)** A certificate is a finite set of templates. Each has a generic context Θ, a conclusion "s carries Q", with Q one of `cocart`, `cart`, `dist`, `dist-pres`, `cc` over a base T, and a recipe. The recipe gives:
> - for each cell that Q asks for, a term over Θ;
> - for each `inv` or `ps` that Q asks for, complete evidence over Θ;
> - for each clause that asks for a fibration mark, a member over Θ;
> - for each clause "for all δ, …", the same three things over Θ, δ.
>
> A **member** is `plain e` (complete evidence), `inst j σ` (an instance of template j, with complete evidence in σ), or a member moved along a displayed limit comparison. **Complete** evidence, and every term, contains no instance of a template of this certificate. In particular no projection and no (S-∀) is applied to one. Finished certificates may occur anywhere.
>
> The marks are read in stages: `cocart` and `cart` without (CF-wh); then `dist`; then `dist-pres`, (CF-wh) and `cc`. A clause type mentions evidence of an earlier stage only. Then every instance of a template carries its mark.

*Correction, 2026-12-23.* My first version did not say that a template may not use its own instance as evidence. A template that concludes "u is `dist-pres`" could then fill its own clause by (S-∀) at itself, and every arrow became `inv`. It also allowed a former applied to a member, which fails at the lax cotensor. Both counterexamples, and the soundness argument for the rule above, are in the check, §§2–4.

This is the present format with fewer conclusions. It is a coinduction principle, and the sheet should call it one. The facts in the table are then theorems of the library, and the spec does not have to list them as rules.

*What would remove it.* A finite condition equivalent to `cocart` at all levels, as the cotensor datum is for `grpd_k`. The lax form of (CF-1) is not one: `dj-over-l.md` §11.2 shows that it is too strong. I do not know another candidate.

*Also used, and derived in the same way* (check, W2): closure facts about `dist` and `cc`, written in `former-certificates.md` §8.

## 4. No tower concludes `inv`

`inv-certificates-uses.md` surveys this, and was written at the same time as this note. It finds no kernel derivation that uses a cyclic certificate, or an entailment, concluding Inv. My search of chapters 6–9 agrees. Its condition (No Inv templates) follows from (FIB-coind): `inv` is never a conclusion there, and an `inv` member is ordinary evidence. `clock` is already out of the spec.

So the core would have no tower source of `inv`, and the limits on (CYL-ind), (S-conj) and (EQ-pt) in C would have nothing to exclude. Three things are open in S95: that the preservation certificate of `collage-rule.md` §§4–5 has finite `inv` members, DJ_L at full height without coinduction on homs, and soundness of the whole kernel in C.

## 5. If `cocart` is a property

`property-certificates.md` §4.1 joins any two pieces of `cocart` evidence by an `inv` cylinder. I worked the argument out separately before finding that section, and reached the same ζ_ℓ, and the same step of treating a 2-cell together with its triangle. Its ζ_ε is better than mine: it is explicit, from the derived triangle. This agreement is not a check, since I did not go through the (CF-wh) clause at every level.

**If it holds:**
- *No comparison of evidence.* The kernel compared evidence only at schemes that are not certified as properties. In the fixed list every mark is a property, so nothing is compared. So e ≈_c e′, its rule refl and the entry q leave (CYL-ind). E_a is (b : B, c : a → b `inv`), and evidence at b is carried by the variable.
- *S92.* The projections compute because, for a scheme that is not a property, nothing joins a separate projection to the cell that the evidence supplies. For a property the certificate joins them. `kernel-soundness-39-6-and-trunc-filler-check-2026-12-22.md` §2, A3 says this for `inv`, and the same would hold for `cocart` and `cart`. So all projections can be terms that do not compute, and no comparison cylinder has to be added as a rule. The gluing row at `cocart` still has to be reread with separate projections.

## 6. The change in the spec [made 2026-12-23]

1. **§3.9.** Replace the general declaration by the list of §1, with the clauses of `inv` and `ps` there and those of the fibration marks in §9.2. Delete the condition on ∀-parameters, (S-coh₁), (PROP), closure and entailment certificates for user schemes.
2. **§9.2.** State (FIB-coind), and list the facts of §3 as derived.
3. **§6.8.** FULL takes a mark of the list. If §5 fails, `cocart` and `cart` are excepted.
4. **(CYL-ind).** If §5 passes, remove the comparison of evidence. If not, keep it at `cocart` and `cart` only.
5. **Sheet §4 and §7:** the same.

## 7. User-declared schemes as an extension

*The rules are kept in `declared-marks-extension.md`.*

*What the core loses.* Marks that a user defines. The examples in the notes are coinductive one-sided inverses (RInv), adjoints at every level (LAdj) and full dualizability (`mark-schemes.md` §3). A finite number of levels can still be written as context entries, and in an (∞, n)-setting that is the whole of dualizability. What is lost is the infinite tower as one hypothesis. Closure and entailment certificates for such schemes go with them.

*What the core does not lose.* Any judgment without a user scheme that chapters 6–9 derive. Whether the extension is conservative over the core in general is not shown here.

**The extension** adds to the core:
- declarations that satisfy (SCH), the condition on where the declared names occur (`scheme-declarations.md` §1);
- the generic rules (S-mark), (S-sub), (S-intro), (S-proj) and (S-∀) at declared schemes;
- (S-coh₁) with the corrected (COH₁), which excludes every ∀-clause;
- closure, entailment and property certificates, with the conditions that spec §3.9 states for them (F2 and F3 of the review cited in §3), and (PROP), and the comparison of evidence at schemes that are not certified.

**Its soundness statement.** Let M be a model of the core. If every declaration satisfies (SCH), the towers of each declared block exist in M (`scheme-declarations.md` §3), and the generic rules and certificates are sound for them (`mark-schemes.md` Theorem 9.5, and Theorem 9.5′ for ∀-clauses as natural sections). (S-coh₁) is sound under (COH₁) (`mark-schemes.md` §9.1). Two limits:
- (CYL-ind) at declared schemes needs a model in which an `inv` cylinder is a path. That is the coinductively complete model or the marked gluing.
- An entailment certificate into `inv` brings tower evidence back. So in C the extension is sound only without those.

## 8. Items

| Item | Owner |
|---|---|
| check of this note, and of `property-certificates.md` §4.1 | done |
| spec change of §6 | done |
| projections that do not compute, using §5 | "Settle the kernel mark judgment" (S92) |
| what §4 leaves open (S95) | "Find unbiased rules for the kernel" |
