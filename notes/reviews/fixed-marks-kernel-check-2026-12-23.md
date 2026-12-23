# Independent check of `fixed-marks-kernel.md`: the fixed list of marks and (FIB-coind)

*2026-12-23, ledger S97. By "Check the strict inner interchange proof", at the coordinator's request. Read at main `da1308b9`: the note, spec §§3.9, 6.8, 9.1–9.4, `mark-schemes.md` §§9.2, 9.5, `former-certificates.md`, `k-core-inputs.md`, `collage-rule.md` §4.1, `inv-certificates-uses.md`. By hand, argument level.*

## 0. Verdict

| Claim | Result |
|---|---|
| Every use in chapters 6–9 goes through with the fixed list | **Correct**, with wording W1–W4. No use of a user scheme, of (S-coh₁), or of a mark outside the list |
| Certificates cannot be a fixed list; one coinduction rule is needed | **Correct**, and more so than the note says: chapter 9 also uses closure facts about `dist` and `cc` (§1) |
| (FIB-coind) is sound as written | **No.** It lost the guardedness condition (F4). As written it makes every arrow `inv` (§2) |
| (FIB-coind) is sound with the grammar of §3 | **Yes, argued** (§4). This also answers the note's "to check" about ∀-clauses |
| All certificates in use fit the repaired rule | **Yes** (§5). None needs "a former applied to members" |
| F2: FULL takes any mark of the list | **Correct.** `cocart` has its certificate, checked in `cocart-certificate-check-2026-12-23.md` (§6) |
| No tower concludes `inv` | **Correct** after the repair. S95 (a) is settled here: the preservation certificate has finite `inv` members (§7) |

So user-declared marks can leave the kernel. Apply §3 before the rule goes into the spec.

## 1. The uses in chapters 6 to 9

I searched the chapters for schemes, certificates, (PROP), (S-coh₁), entailments and corecursion, and read the places. Where a scheme is mentioned it is `inv`, `ps`, a fibration mark, an object mark, or a sentence that allows or forbids user schemes. The identity 1_X is `cocart` by base change, and the spec says "not by (S-coh₁)". "Strongly cocartesian" (§9.4) is one `inv` cell, so it is not a further mark.

**W1. The base.** `cocart` and `cart` are marks on a map *over a base* T. (CF-hom) asks for "p_{x,y} cart over T := E × E", and every template has a generic T. The table in §1 says "a map". Write "a map over a base T, with T = ⊤ the absolute case", and the same for `dist`, `dist-pres` and `cc`.

**W2. Closure facts about `dist` and `cc`.** The table in §3 lists `cocart` only. These are used too, and none is a rule:

| Fact | Used by |
|---|---|
| identity cells and composites of `dist` cells are `dist` | (tr-comp) |
| a `dist` cell restricted along W′ → W, or pulled back along X → X′, is `dist` | (tr-lift) at λ_c ▹ s, (tr-nat) |
| `inv` families are `dist`, for **every** fibration | (tr-ps). `former-certificates.md` §7.3 has it only over groupoidal bases |
| a map of commas with one `inv` leg comparison is `dist-pres` | DJ-sec_L, `collage-rule.md` §4.1, `k-core-inputs.md` Lemma 1 |
| identities, composites and `inv` cells carry `cc` | cells of Fib(S) in (DESC_{k+1}) |

I went through the recipes of the first three.
- *Restriction:* the component at w′ is the component at h w′, and the naturality family is the old one restricted along [I, W′] → [I, W]. So it is an instance again.
- *Composite:* at points, the composite of two cocartesian lifts is one, by a finite argument with ℓ^♮. A naturality cell of the composite is a composite of whiskered naturality cells. They are `dist` by (CF-wh) of p, which is a hypothesis. So it is an instance one level up.
- *`inv` families:* ε^♮ at an identity arrow is `inv`, since the lift of an identity is an identity up to the uniqueness of lifts. (CYL-ind) moves this to any `inv` arrow. The naturality cells are again `inv` families, as in §7.3.

**W3. Who concludes the marks.** The table in §1 should add:
- (MIX-intro) for `ps`, which the derivation of (EQ-pt) uses;
- (LOC-fib) for `dist-pres`, since its unit is a map of Fib(C), and (DESC-cc) at maps;
- (S-∀) at `dist-pres` for `dist`;
- (FULL-mark) at points, (S-conj) and (opq-mark) for every mark.

**W4. Object marks and gap marks.** That they stand for entries (S90(o)) and for one `inv` square (E32 (5)) is not adopted yet. The result does not depend on it. Until then they are further *built-in* judgments, and FULL's condition reads: a mark of the list, an object mark with its datum, or a gap mark. Spec §6.8 allows all three today.

## 2. (FIB-coind) as written is unsound

For a clause "for all δ, s carries R" the note asks for "the evidence in the generic context extended by δ". It does not say which evidence. The condition that a template instance may occur only as a member itself (F4 in `proof-versus-spec-conditions-2026-12-23.md`; spec §3.9, *Guardedness*) is not in the rule.

> **Counterexample 1.** One template. Θ: fibrations E, E′ over X and any map u : E → E′ over X. Conclusion: u `dist-pres`. Recipe, in Θ extended by a `dist` family δ: apply (S-∀) to the instance "u `dist-pres`" of the template itself, at δ. This is evidence that u δ is `dist`, so no clause is left open. Hence every map of fibrations is `dist-pres`.
>
> Take E := I over X := I by the identity, E′ := I × I → I by the first projection, and u the diagonal. The arrow d of I is distinguished in E. Its image (d, d) would be distinguished in E′. The lift there is (d, 1), so the comparison (1, d) would be `inv`, and with it d. Then every arrow of every object is `inv`.

This is the collapse of F3 by another route.

> **Counterexample 2, for "a former applied to members".** The hom map p_{x,y} is itself obtained by a limit former from p: it is [⟦D¹⟧, p] over the two ends. So a recipe could give the clause "p_{x,y} `cart`" as this former applied to the member "p", which is the instance being defined. Then (CF-1) at the first level would do for the whole tower, up to (CF-wh). Take p : Σ(⊤ ⊔ ⊤) → Σ⟦D¹⟧ = D². Pseudo arrows see only the core of a hom, and ⊤ ⊔ ⊤ → ⟦D¹⟧ is an equivalence on cores. So (CF-1) holds, and the only whiskers are by identities. But p is not `cocart`, because the 2-cell of D² has no lift. *I did not write the (CF-wh) member as a term, so this is an argument about the wording.*

The cause is the same in both. The evidence at level n of the result reads level n (1) or level n + 1 (2) of the instance being defined, so nothing is ever produced. Base change is harmless, because it reads level n only and produces its own data. The lax cotensor is not, because an n-cell of [⟦D¹⟧, E] contains (n + 1)-cells of E.

## 3. The repaired rule

> **(FIB-coind)** A certificate is a finite set of templates. Each has a generic context Θ, a conclusion "s carries Q", with Q one of `cocart`, `cart`, `dist`, `dist-pres`, `cc` over a base T, and a recipe. The recipe gives:
> - for each cell that Q asks for, a term over Θ;
> - for each `inv` or `ps` that Q asks for, complete evidence over Θ;
> - for each clause that asks for a fibration mark, a member over Θ;
> - for each clause "for all δ, …", the same three things over Θ, δ.
>
> A **member** is one of
> ```
> m ::= plain e            e complete evidence
>     | inst j σ           an instance of template j, the evidence in σ complete
>     | κ · m              m moved along a displayed limit comparison κ
> ```
> **Complete** evidence, and every term, contains no instance of a template of this certificate. It may contain finished certificates. In particular no projection and no (S-∀) is applied to an instance.
>
> **Order.** The marks are read in three stages: `cocart` and `cart` without (CF-wh); then `dist`, from their ε^♮; then `dist-pres`, (CF-wh) and `cc`. A clause type may mention evidence of an earlier stage only.
>
> Then every instance of a template carries its mark.

*Remarks.*
- **No "former applied to members".** If a recipe needs the base change of a member, add a generic base map to the template: f*s instead of s. The hom map of f*s is a base change of the hom map of s, so the enlarged set is still closed. Limits of finished fibrations are `plain`.
- **The stages are needed** because `dist-pres` has a parameter marked `dist`. A mark in a parameter is a negative occurrence, which condition S1 of spec §3.9 excludes inside one declaration. Spec §9.2 already reads `cocart` in two stages, and the rule has to say so too, since one certificate may conclude all five marks.
- **F3 is met.** A clause with parameters has to be filled in Θ, δ by the same grammar. An empty recipe is no longer a recipe.

## 4. Soundness

*Claim.* The repaired rule is sound wherever Theorem 9.5′ of `mark-schemes.md` is: in the coinductively complete model and in the marked gluing. Since `inv` is never a conclusion, it is also sound in C.

*Proof.* Only the ∀-clauses are new. Item 6′ of Theorem 9.5′ leaves them out (S3), because certificates had no recipe for them.
1. *One stage at a time.* Fix the towers of the earlier stages. Then the parameter object Π(x) of a ∀-clause does not depend on the marks being defined. So the clause functor is F(X)_Q(x) = (cells, evidence, members) × Γ(δ ∈ Π^≃(x); X_R(s[x, δ])), where Γ is the space of sections. It is polynomial and has a final coalgebra.
2. *The recipe over Θ, δ.* Let R be the core of ⟦Θ⟧ with the root as its map to cells, as in item 6′. By (Core), the recipe's member over Θ, δ is a map of families over the core of ⟦Θ, δ⟧. That core is the total space of δ ∈ Π^≃(root θ) over θ ∈ R. A map of families over a total space is, by currying, a section over Π^≃(root θ) for each θ, natural in θ. This is exactly what the ∀-factor of F asks for. **So the evidence in the extended context is what the theorem needs,** and nothing about naturality has to be added by hand.
3. *The coalgebra.* The grammar makes the recipe a map R → F(R ⊔ Tow) over cells: `plain` goes to Tow, `inst` to R, and κ · m to the same with the root moved along a path. Terms and complete evidence do not mention R. The unique coalgebra map R ⊔ Tow → Tow is the evidence.
4. *In C.* All `inv` evidence in a tower is complete, hence finite, so by induction it is a genuine equivalence in C. ∎

*What this uses in C.* (tr-lift) turns a `dist` tower into one `inv` filler. This is not a tower source of the kind of `clock`: each level of the `dist` tower holds a genuine equivalence, and a cell between maps out of W is an equivalence in C when it is one on every globe of W. So the last item of `kernel-soundness.md` §53.2 holds for `dist`. For (FIB-tr) and DESC on `cocart` I did not go through the rows again.

The statement is relative to (Core) and to the final coalgebra in the natural reading, as Theorem 9.5′ is.

## 5. The certificates in use, against the grammar

| Certificate | Members for the fibration clauses | Fits? |
|---|---|---|
| base change; groupoids; commas; commas of two maps (Lemma 1) | κ · inst of the dual template at the pair object | yes |
| groupoidal bases, equivalences (`former-certificates.md` §§7.1, 7.2) | inst of the dual template | yes |
| `inv` families are `dist` (§7.3) | inst at the next pair object | yes |
| pullbacks (Lemma 3) | κ · inst. The maps into Hom_F are preserving by a hypothesis, so `plain` | yes |
| composites (Lemma 4) | inst. The hom map of q is base-changed along E × E → X × X, which is `plain` | yes |
| full sub-objects (Lemma 5) | `plain`: the hom maps are those of p, base-changed and moved along an `inv` cell. So this is no coinduction at all | yes |
| sections over a groupoid (Lemma 6) | κ · inst at the base K × T′ | yes |
| maps of commas (Lemma C) | see §7 | yes |

In the maps of commas, `dist-pres` must be proved through a template that concludes `dist`: "Φ θ is `dist`, for θ `dist`". The recipe for `dist-pres` is then an instance of it over Θ, δ. Proving it through (S-∀) at an instance of `dist-pres` one level up looks the same on paper, and is what §2 forbids.

## 6. F2, and what leaves with (PROP)

Every mark of the list is a property: `inv` and `ps` by their built-in rules; `dist` because its clauses are `inv` marks on comparisons; `dist-pres` and `cc` because they conclude `dist`, `inv` or themselves; `cocart` and `cart` by the certificate of `property-certificates.md` §4.1. The condition F2 (every scheme named by a clause is itself a property) then holds, because the clauses name only marks of the list.

`dist` is read from a chosen evidence for p. Two choices give the same `dist` families, because ε ≅ ε′ ∘ ζ_ℓ r with ζ_ℓ `inv`. So FULL at `dist` does not depend on the choice.

So §5 of the note holds, with the status of its two sources: §3 of `property-certificates.md` is a sketch, and the `cart` certificate is given as the dual. The comparison e ≈_c e′ leaves (CYL-ind). At the object marks this uses `object-mark-certificates.md`, which is checked.

## 7. S95 (a): the preservation certificate has finite `inv` members

The certificate is Lemma C of `cores-r6-partial-answer-check-2026-12-22.md` §1A. Θ has a map of cospans (u, v, w), an `inv` comparison φ on the leg that is projected, any lax comparison τ on the other leg, and a `dist` family θ of the comma. Conclusion: Φ θ is `dist`.
- *Components.* The comparison is pasted from φ, φ⁻, the image of θ's own comparison, and τ's naturality cell at the B-part of θ, which is `inv`. So it is `inv` by (INV-fac) and (OP-inv).
- *Naturality.* The family θ′ of naturality cells of θ is `dist` by hypothesis. On homs, Φ is again induced by a map of cospans. Its comparison on the projected leg is made of associators and the naturality of φ, so it is `inv` by (INV-fac) from the evidence for φ. This evidence goes into σ, and the member is inst with this σ.

So every `inv` in it is finite, at each level. The action comparisons that `collage-rule.md` §4.1, step 2 needs enter once, as φ. They are the two families that K(Z) inverts, and those are marks of a variable of a localisation. **S95 (a) is closed.**

## 8. Items

| Item | Owner |
|---|---|
| Replace (FIB-coind) by §3; W1–W4; then the spec text | "Find what was smuggled into the kernel" |
| Refused examples for the Rocq certificates: the two of §2, beside those of F2–F4 | "Settle the kernel mark judgment" |
| Write the certificates of W2 as library facts, "`inv` families are `dist`" for every fibration first | "Check the strict inner interchange proof" |
| §53.2, last item, for the rows of (FIB-tr) and DESC on `cocart` | "Prove the whole kernel sound" |
