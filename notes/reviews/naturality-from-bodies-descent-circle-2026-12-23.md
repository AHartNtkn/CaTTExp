# B-7: the clause for (effective) in the translation makes no circle

*2026-12-23, "Find what was smuggled into the kernel". It answers B-7 of `naturality-from-bodies-check-2026-12-23.md`, about `naturality-from-bodies.md` §3. Repairs B-1 to B-6 of that review are looked over: I agree with them, with one addition to B-3 (§3). Argument level. **§§1 and 3 are read and hold, with C-1 (§5).***

## Verdict

**There is no circle in the proofs of the descent lemmas** (§§1, 2). Every use of (effective) in them is at data over the context, and no signature in them has an end or a place where (effective) stands at its carrier.

**Going through it showed a second gap, B-8, in the count of depth,** and it is repaired (§3). The descent lemma has to enter the translation as a symbol with a clause of its own, and not through its proof. With that the theorem stands for all visible terms.

Θ is the lemma that the clause for (effective) needs: *for a map of gluing data (E, h) → (E′, h′), the map G_∼(h) → G_∼(h′) preserves lifts,* at ∼ = ≡ and →. It is a term over one fixed context Γ*, the generic map of gluing data.

## 1. What has to be looked at

An instance of (nat) is given by a signature Δ and a type C over Δ. The morphism h : σ → τ can be taken generic, since every other instance is a substitution of the generic one. So only Δ and C are translated, and **what is inside σ, τ, h does not matter.** In the same way (lift) and (unit) contain ⟨h⟩ only at the ends and places of Δ, so the structure that is lifted does not matter, whatever symbols it contains.

So Θ has a proof without (nat) if in its proof
- (a) no signature has an end or place where (effective) is applied to something that mentions the carriers or entries, and
- (b) no C at which (nat) is used explicitly is of this kind.

Then only the clause "anything over the context goes to itself" is used at (effective). This is the theorem without the clause for (effective), and it has no need of Θ.

*What does not count.* A transport or lift of a glued family G in an end, at an argument that contains the carrier. This is the closed term α_G or ℓ_G composed with a map, and the data A, E₀, E₁, h of the symbol are over the context.

## 2. The proofs, one by one

| Step, and where it is proved | (effective) is used at | Signatures and C in it |
|---|---|---|
| Families of functions Π(E, Z) and (universal), `descent-is-effectivity.md` §§1, 2; `universality-from-last-structures.md` | nowhere | ∀(s : X → S, g : E ×_S X → Z). S and E are fixed. The step "natural in Z" is (nat) with the carrier Z: C is a type of maps E → Z, and E is fixed |
| Sources N ×_P X, `extension-by-comma.md` §2 | nowhere | ends with α_N, ℓ_N at the carrier, N fixed. N may be a glued family: see "what does not count" |
| (glue-tr), `descent-one-rule.md` §2 | the one given h | maps out of G and out of q*E₀ into Z. G is over the context |
| Commas, free fibrations, base change, Yoneda, (tr-comp), `fibrations-from-cells.md` | nowhere | limits with fixed targets |
| Colimits of fibrations over one base, Proposition B of `lost-results-still-wanted.md` §2 | nowhere, only (universal) at ≡ | as in the first row |
| The end 1 of S, Lemma 2 of `descent-comparison-form.md` | ∅ → ⊤ over I, and ∅ → A | pullbacks |
| Maps k_h : P(η) → P(h), Lemma 4 there | (E₀, T E₀, η) and the given h | pushouts with fixed sources |
| The end 0, and crossing arrows: Lemma 4 of `descent-is-effectivity.md`, Lemma 5 of `descent-comparison-form.md` | the same at E₀ := x ↓ A, for a generic point x : W → A | limits. x and W are variables of the context, and not carriers |
| Testing a cell, Lemma 5 of `descent-is-effectivity.md`, with `smallest-type-theory-comparison.md` §3.1 | closed data, for ℕ ≃ ⊤ ⊔ ℕ and for ℕ being a groupoid; and (core-grpd) at the core of a fixed object | Core, full image, D ×_ℕ W, with the object and W fixed |
| (DESC-maps) at ≡, `what-could-still-go.md` §2 | Cyl(m_B), Cyl(m_C) and their gluing over S × I, for the given maps | pushouts, products and [I, X × I] at fixed objects |
| Φ preserves lifts, `descent-comparison-form.md` §3.3 | the rows above | a cell over J := E ×_S [I, S], fixed |

So (a) and (b) hold in every row.

**The one place where (effective) does vary** is `descent-is-effectivity.md` §5: the families G_Z there are glued from Π(E₀, Z) and Π(E₁, Z), and are compared along k : Z → Z′. That is the proof of the rule for *cartesian* families. Θ does not use it: since §4 of that note, (DESC-maps) at → rests on (effective) at one variance only. The comparison along k is also made there by (DESC-maps) and not by (nat). `universal-from-descent.md`, which concerns the form L(h), is not used either, since the sheet has P(h).

*The side ▷* is the mirror image, step by step. ∎

## 3. B-8: the depth

**The gap.** The translation of a term with (effective) at varying data contains Θ, in the comparisons for α, o and ℓ. B-3 needs that this output has the depth of the input, since it is translated again and used in Determination. But the proof of Θ contains signatures of its own, with ends that contain ℓ_G. So its depth is some number D, which may be larger than d. Counting (effective) at varying data as depth D + 1 does not help: the proof of Θ contains (effective) at varying data once more, inside those signatures.

**The repair.** Do not unfold Θ. By §2 it is a term of 𝒦⁰ over Γ*. Add it to the translation as a symbol with its own clause, as for the symbols of the sheet:

> Θ(δ)_R := Θ(δ_R), for a map of gluing data δ.

- *The middle part has the right type.* δ_R is a map of gluing data between the E_R and the E′_R. Its glued map is G(h_R) → G(h′_R), and Θ(δ_R) says that this preserves lifts.
- *The comparisons exist and are unique.* The conclusion of Θ is Inv of a definite cell, and inverse data are a property. This is the argument of the table in §3 of the note for (prod), (img), (cells).
- *No loop.* To translate the type of Θ(δ) one translates α_G and ℓ_G. Their comparisons contain Θ at the map δ_R → δ_i as a term. It is not translated in the same step.
- *Depth.* Θ counts as a symbol, so it adds nothing. The output keeps the depth of the input, and B-3 holds.

Θ is not a new assumption: it is a name for its proof in 𝒦⁰, and that proof has no (nat) in it. The name is kept, and is not unfolded in the ends of signatures (C-1, §5).

**The same rule for every derived lemma in a clause.** A clause may cite a lemma whose conclusion is Inv, a fibration structure, or another property. The lemma is then a symbol, with its value at the relation as its middle part. The clauses for Core, (img) and Fib(X) use no lemma with a proof deeper than their own signature, so nothing changes there.

## 4. Consequence

The theorem of `naturality-from-bodies.md` holds as stated, for all visible terms, also when (effective) stands at data that vary. So (nat) and (nat-β) add no strength for terms with visible bodies.

The trusted base of a derived scheme is a little larger than §5.2 there said: with one clause for each former it also needs Θ, a long derived term, at both types and on both sides. That is one more reason for keeping the rule.

| Item | Owner |
|---|---|
| The sentence of §5.3 of the note on the sheet | done, sheet §6 |
| A reading of §§1 and 3 here | done, §5 |

## 5. Reading of §§1 and 3

*By "Ask researchers for the smallest kernel", 2026-12-23.*

**§1 holds.** An instance of (nat) translates Δ and C only. σ, τ, h and the premise p enter the result as they are. (unit) contracts h in any C without translating it, and uses ⟨h⟩ only in the type of a morphism. So (a) and (b) are the right conditions. (a) has to be read for *every* signature in the proof, those nested in an end included. A lemma that was proved for a generic point x : W → A, and then used at a point that contains a carrier, matters only if the lemma's term stands in an end or in C. In the proofs of Θ such terms stand in the structures that are lifted. *I have read the table of §2 for this question, and have not gone through the cited proofs again.*

**§3 holds, with one correction.**
- The clause Θ(δ)_R := Θ(δ_R) is right. δ_R is a map of gluing data, the conclusion is a property, and its comparison needs only those of α_G and ℓ_G. These contain Θ at the maps δ_R → δ_i. If the output is translated again, the same clause applies to them. So each translation ends, and the depth stays.
- **C-1.** The first version said that Θ is replaced by its proof in the final derivation, literally. That brings the gap back. Θ stands in the *ends* of Δ′_R, through the comparisons for α_G and ℓ_G. The type of a morphism of Δ′_R is made by recursion on these ends. If Θ is unfolded there, the recursion runs through the proof of Θ, whose signatures now have (effective) at data that vary. It gives a different type, made at the greater depth, and in it Θ occurs again. So the name has to stay, and the recursion of §4 of the note has to treat it as an atom.

*Nothing is assumed by this.* Order the steps so: first the proof of Θ over Γ*, in which by §2 no type of a morphism calls the clause for (effective); then Θ as a name for this closed term; then the translation, with the clause for the name. So 𝒦⁰ is the sheet without (nat) and (nat-β), with one defined constant that its recursion for types knows by name. The strength is that of the rules without the constant.

*What it says about the rule.* The program that a derived (nat) would need must also know such constants by name. This is a further point for keeping (nat).
