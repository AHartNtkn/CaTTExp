# The kernel with a fixed list of marks

*2026-12-23, ledger S97. By "Find what was smuggled into the kernel". Follows item 6 of `reviews/kernel-smuggling-review-2026-12-22.md`. Argument level, **unchecked**. The spec is not changed yet: §6 has the text to apply after a check.*

## 0. Result

**The list of marks can be fixed. The list of certificates cannot, and my review was wrong to suggest it.**

- *Marks.* With `inv`, `ps`, `cocart`, `cart`, `dist`, `dist-pres` and `cc` as the only schemes, every use in chapters 6–9 goes through. (`dist-pres` was missing from the list in the review. (CF-wh) needs it.) Declarations of schemes, the condition on declarations, (S-coh₁) with its generic check, and (PROP) all leave the kernel.
- *Certificates.* Chapters 6–9 and the proofs behind them use many more closure facts about `cocart` than the three that spec §9.2 lists, and two groups of them were found on 2026-12-22 alone (§3). A fixed list would grow with each new theorem. What the kernel needs is one rule, coinduction for the fibration marks. It can be limited to conclusions `cocart`, `cart`, `dist`, `dist-pres` and `cc`.
- *No certificate need conclude `inv`* (§4). I found none in chapters 6–9 that does so by a cycle. With `clock` gone as well, no `inv` comes from an infinite tower.
- *`cocart` is a property* (§5, sketch). If this holds, no mark of the kernel has evidence that needs comparing. Then the judgment e ≈_c e′ leaves too, and the hard case of S92 becomes the easy one.

## 1. The fixed list

| Mark | On | Concluded by |
|---|---|---|
| `inv` | a cell | its clauses (ch. 3 §3.3), inv(t; …), `can`, ind, `eqpt` if kept |
| `ps` | a cell | (OP-ps), (INV⇒PS), ind |
| `cocart`, `cart` | a map | (DESC₀), (LOC-fib), certificates, and explicit data for the first level with evidence for the hom maps |
| `dist` | a family of cells in a fibration | (tr-mark), certificates |
| `dist-pres` | a map of fibrations | certificates; it is a clause of `cocart` |
| `cc` | a cell over the base between maps of fibrations | certificates; the fillers of (DESC_{k+1}) and (DESC-cc) |

Object marks stand for entries (S90(o)), and gap marks for one `inv` square (E32 (5)). So neither is a scheme here.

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
| ch. 6 §6.8, FULL | `inv`, `ps`, object marks, `trunc n` of a fibre. "Property schemes" are allowed, and no instance in the chapters uses one that a user declared | yes. The condition becomes "a mark of the list, other than `cocart` and `cart`" |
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

> **(FIB-coind)** A certificate is a finite set of templates. Each has a generic context, a conclusion "s carries Q" with Q one of `cocart`, `cart`, `dist`, `dist-pres`, `cc`, and a recipe: a term for each cell that Q asks for, ordinary evidence for each `inv` or `ps` it asks for, and for each clause that asks for a fibration mark a member. A member is an instance of a template, evidence from the generic context, or a former applied to members, moved along displayed limit comparisons. Then every instance of a template carries its mark.

This is the present format with fewer conclusions. It is a coinduction principle, and the sheet should call it one. The facts in the table are then theorems of the library, and the spec does not have to list them as rules.

*What would remove it.* A finite condition equivalent to `cocart` at all levels, as the cotensor datum is for `grpd_k`. The lax form of (CF-1) is not one: `dj-over-l.md` §11.2 shows that it is too strong. I do not know another candidate.

## 4. No tower concludes `inv`

`kernel-soundness.md` §46.2 lists the sources of tower evidence: (INV-clock), cyclic certificates for `inv`, and entailments into `inv`.
- In (FIB-coind) `inv` is never a conclusion, and `inv` members are ordinary evidence. So the second and third sources go. A cyclic certificate for `cocart` still gives `inv` cells, but each one is a projection reached at a finite level, and its evidence there is the ordinary evidence of a recipe.
- The certificates of §3 already have this form. `former-certificates.md` §1 says that their `inv` cells come from limit comparisons, the `grpd_1` datum and (INV-fac). The property certificates of `object-mark-certificates.md` have one template and no cycle.

So if `clock` leaves (S95), what remains is the kernel that §46.2 says C models. The restriction "without the tower sources" on (CYL-ind), (S-conj) and FULL then has nothing to exclude, and neither has the condition "no corecursive instance inside the evidence" for `inv`. *To check:* that no other rule brings tower evidence in. A marked variable of the context is not such a source in C, where it is read as an invertible cell.

## 5. `cocart` is a property (sketch)

Two pieces of `cocart` evidence for one map p should be joined by an `inv` cylinder, built uniformly. Write r := r^♮, and let (ℓ, η, ε, τ) and (ℓ′, η′, ε′, τ′) be the two. η is `inv`, the naturality cells of ε are `inv`, and the other triangle τ_r : rε ∘ ηr ≅ 1 is derived (spec §9.2, CF-1).

1. *ζ_ℓ* := εℓ′ ∘ ℓη′ : ℓ ⇒ ℓ′. Its inverse is ε′ℓ ∘ ℓ′η. The composites are joined to identities by the usual argument, from the triangles, naturality of ε and ε′, and interchange with η or η′. All the interchange cells used are `inv`.
2. *ζ_η* : rζ_ℓ ∘ η ≅ η′. Interchange η with η′, then use τ_r.
3. *(ζ_ε, ζ_τ) together.* After moving along ζ_ℓ and ζ_η, take ℓ′ = ℓ and η′ = η. The map T : ε ↦ εℓ ∘ ℓη, from pseudo cells ℓr ⇒ 1 to cells ℓ ⇒ ℓ, has the inverse φ ↦ ε ∘ φr, by the two triangles. So (ε, τ) and (ε′, τ′) are two points of T over 1_ℓ. The lift of `inv` cells along an equivalence (Lemma A of `object-mark-certificates.md`) joins them, together with their τ's.
4. *(CF-hom).* The two pieces of evidence for p_{x,y} `cart` are about the same map, which mentions neither ℓ nor ε. So this is an instance of the dual template at the pair object.
5. *(CF-wh).* A cell is `dist` for the first evidence iff it is for the second, since the comparisons with the two lifts differ by ζ. `dist-pres` asks for `inv` evidence at the end, and `inv` is a property.

*What a reader should check.* Step 3, that T is an equivalence on *pseudo* cells and that moving ε along ζ_ℓ keeps it pseudo. Step 5, that the comparison goes through at every level of homs and for the ∀-clause.

**If it holds:**
- *No comparison of evidence.* The kernel compares evidence only at schemes that are not certified as properties. In the fixed list, none is left once `cocart` and `cart` are done. So e ≈_c e′, its rule refl and the entry q leave (CYL-ind). E_a is (b : B, c : a → b `inv`), and evidence at b is carried by the variable.
- *S92.* The projections compute because, for a scheme that is not a property, nothing joins a separate projection to the cell that the evidence supplies. For a property the certificate joins them. `kernel-soundness-39-6-and-trunc-filler-check-2026-12-22.md` §2, A3 says this for `inv`. With this section the same holds for `cocart` and `cart`. So all projections can be terms that do not compute, and no comparison cylinder has to be added as a rule. The gluing row at `cocart` still has to be reread with separate projections.

## 6. Text for the spec, after the check

1. **§3.9.** Replace the general declaration by the list of §1, with the clauses of `inv` and `ps` there and those of the fibration marks in §9.2. Delete the condition on ∀-parameters, (S-coh₁), (PROP), closure and entailment certificates for user schemes.
2. **§9.2.** State (FIB-coind), and list the facts of §3 as derived.
3. **§6.8.** FULL takes a mark of the list, other than `cocart` and `cart`.
4. **(CYL-ind).** If §5 passes, remove the comparison of evidence. If not, keep it at `cocart` and `cart` only.
5. **Sheet §4 and §7:** the same.

## 7. User-declared schemes as an extension

*What the core loses.* Marks that a user defines. The examples in the notes are coinductive one-sided inverses (RInv), adjoints at every level (LAdj) and full dualizability (`mark-schemes.md` §3). A finite number of levels can still be written as context entries, and in an (∞, n)-setting that is the whole of dualizability. What is lost is the infinite tower as one hypothesis. Closure and entailment certificates for such schemes go with them.

*What the core does not lose.* Any judgment without a user scheme that chapters 6–9 derive. Whether the extension is conservative over the core in general is not shown here.

**The extension** adds to the core:
- declarations that satisfy (SCH), the condition on where the declared names occur (`scheme-declarations.md` §1);
- the generic rules (S-mark), (S-sub), (S-intro), (S-proj) and (S-∀) at declared schemes;
- (S-coh₁) with the corrected (COH₁), which excludes every ∀-clause;
- closure, entailment and property certificates, with (PROP), and the comparison of evidence at schemes that are not certified.

**Its soundness statement.** Let M be a model of the core. If every declaration satisfies (SCH), the towers of each declared block exist in M (`scheme-declarations.md` §3), and the generic rules and certificates are sound for them (`mark-schemes.md` Theorem 9.5, and Theorem 9.5′ for ∀-clauses as natural sections). (S-coh₁) is sound under (COH₁) (`mark-schemes.md` §9.1). Two limits:
- (CYL-ind) at declared schemes needs a model in which an `inv` cylinder is a path. That is the coinductively complete model or the marked gluing.
- An entailment certificate into `inv` brings tower evidence back. So in C the extension is sound only without those.

## 8. Items

| Item | Owner |
|---|---|
| check of this note, §§3–5 above all | requested |
| spec change of §6, after the check | "Find what was smuggled into the kernel" |
| projections that do not compute, using §5 | "Settle the kernel mark judgment" (S92) |
| `clock`, and §4 as the second half of S95 | "Find unbiased rules for the kernel" |
