# Independent check of the repaired (FIB-coind)

*2026-12-23, by "Prove the whole kernel sound", at the coordinator's request. Object: the repaired rule of `reviews/fixed-marks-kernel-check-2026-12-23.md` §3 and its soundness argument, §4. By hand, argument level. The author asked for two points to be tested hardest: the order of the three stages, and step 2 of the proof.*

## 1. Verdict

**Sound in D and in C, at argument level, with four wording fixes (V1–V4) and one missing lemma in step 2 (L), supplied below.** I found no instance of the repaired rule that concludes a false mark. The two counterexamples of §2 there are refused by the grammar. Mutual cycles, self-similar roots and parameter-free mark clauses do not get through either (§4).

## 2. The order of the stages

The order matters in two places. They need different arguments.

**(a) The meanings of the five marks.** Each mark is the final coalgebra of a clause functor. That functor has to be a functor in the marks being defined, so a mark of the stage being defined may not occur in a parameter. I went through the fixed clauses:

| Mark | Stage | Marks in its clauses | Occurrence |
|---|---|---|---|
| `cocart`₁, `cart`₁ (without (CF-wh)) | 1 | `cart`₁ of the hom map | positive |
| `dist` | 2 | `inv` on the comparisons with the chosen ε^♮ (stage 1 data); `dist` of the naturality family in the hom fibration | positive |
| `dist-pres` | 3 | parameter δ marked `dist` (stage 2); `dist` of u ∘ δ | the parameter is from an earlier stage |
| (CF-wh), so full `cocart` | 3 | `dist-pres` of the whiskering maps; (CF-wh) of the hom map | positive |
| `cc` | 3 | parameter: `dist` cells at every level (stage 2); `inv` | the parameter is from an earlier stage |

So every negative occurrence is of an earlier stage, and each stage's functor is polynomial once the earlier towers are fixed. That is step 1 of §4, and it holds. `dist` is read from a chosen ε^♮. Two choices give the same `dist` families (§6 of the check), so stage 2's functor does not depend on the stage-1 evidence chosen.

**(b) Certificates.** These need no order, beyond the one in (a). The meanings Tow are fixed by the model before any certificate is read. A template's root space R_j is the core of ⟦Θ_j⟧. Its hypotheses may carry marks of any stage, the template's own included, because those are points of the fixed Tow. A hypothesis is not an unknown of the coalgebra. So a `dist` template with a `dist`-marked hypothesis, as Lemma C has, is fine. The coalgebra is R → F(R ⊔ Tow), and the unique map R ⊔ Tow → Tow exists stage by stage.

**V1. One gap in the wording.** A stage-2 template whose fibration is certified by a stage-1 template *of the same certificate* has a clause type that mentions ℓ^♮ or ε^♮ of that instance. This happens for "`dist` in f*s", with f*s from the base-change template. The rule's sentence "no projection is applied to an instance" forbids that. The order sentence ("a clause type may mention evidence of an earlier stage") allows it. Semantically it is sound, because stage 1's unique map is fixed before stage 2's coalgebra is formed. *Fix:* "instances of templates of an earlier stage count as finished in later stages: their projections may occur in terms, clause types and complete evidence of later-stage templates". Otherwise, split such a certificate by stage.

## 3. Step 2 of the proof: the ∀-factor by currying

The step says that the recipe over Θ, δ is a map of families over the core of ⟦Θ, δ⟧, and that this core is the total space of δ ∈ Π^≃(root θ) over θ ∈ R = core ⟦Θ⟧. The second half is a lemma, and it was not stated.

**L.** Let P → B be an isofibration in the model, which every interpretation of a type over a context is (the right map s of the gluing, a fibration in C and D). Then core(Σ_B P) ≃ Σ_{b ∈ core B} core(P_b).
*Proof.* An arrow of the total space is invertible exactly when its image b → b′ is invertible and its component in the fibre P_{b′}, after transport along that image, is invertible. One direction: the image of an inverse is an inverse, and transporting an inverse gives an inverse in the fibre. Other direction: transport along an invertible arrow is an equivalence of fibres, so an invertible fibre component lifts to an inverse in the total space. The same holds one level up, on the hom fibrations, which are again isofibrations. ∎

With L, currying gives exactly the ∀-factor Γ(δ ∈ Π^≃(x); X_R(s[x, δ])), naturally in x ∈ R. **Step 2 holds.** Two remarks:
- The ∀ ranges over the core Π^≃, and (S-∀) instantiates at a term δ with its mark, which is a point. Nothing claims naturality along non-invertible cells of Π. This agrees with Theorem 9.5′ in the natural reading.
- The parameter δ of `dist-pres` carries `dist` evidence. So Π(x) is the object of pairs (family, `dist` tower), with the tower fixed by stage 2. This is where (a) is used.

## 4. Attempts to break it

1. **Counterexample 1 by another route.** A `dist-pres` template for any u gets its member "u ∘ δ `dist`" from a `dist` template B at χ := u ∘ δ. B's recipe needs complete `inv` evidence for the comparisons of u ∘ δ's components with the chosen lifts. Those are cocartesian only if u preserves them, which is the conclusion being proved. Complete evidence may not read the instance, so **refused**.
2. **A cycle between templates.** A's member at the hom map is an instance of B, and B's at its hom map is an instance of A. This is guarded. Each instance must still supply its own level-1 cells as terms and its `inv` as complete evidence, so each level produces data. **Productive, and sound by finality.** A cycle that produces nothing would need a clause whose root is the template's own root, at the same level. No clause of the five has one: each moves to a hom map, a whisker, a naturality family, or u ∘ δ.
3. **Self-similar roots, through κ · m.** 1_⊤ is its own hom map up to a limit comparison κ. So "1_⊤ `cocart`" is certified by one template whose member is κ · inst T (). This is true. For a false instance one needs a root s whose hom map is s up to κ, with genuine level-1 data, and s not `cocart`. Genuine level-1 data moved along κ is genuine data at every level. So s is `cocart` in D by coinduction, and in C because the witnesses at each level are genuine (§53.2). **Sound.** **V2:** the rule should say that κ is a displayed limit comparison *with complete evidence*. A κ whose `inv` evidence reads an instance would be the forbidden case 1 in another place.
4. **Parameter-free mark clauses.** Each needs a member (F3's second half). Of the three member forms, `plain e` is complete, `inst` roots at the clause's own cell (syntactic, A2), and κ · m roots there up to κ. None can be empty, so **F3 is met**.
5. **Certificates that cite each other.** A finished certificate inside complete evidence is a subterm, and terms are finite trees. So two certificates cannot each contain the other. A cycle needs names. **V3:** if certificates may be exported as opaque definitions (S98), a definition may be used only after it is checked. That is the usual rule for definitions, but the certificate text should say it, since it is the one place where a hidden cycle could enter.
6. **The counterexample of a former applied to members** (§2 there, Counterexample 2). The grammar has no such form. The p : Σ(⊤ ⊔ ⊤) → D² attempt also fails directly: the member at ⊤ ⊔ ⊤ → ⟦D¹⟧ needs a term lifting the arrow of ⟦D¹⟧, and there is none. **Refused.**

**V4.** In §3 of the check, "for each clause 'for all δ, …', the same three things over Θ, δ" should say that Θ, δ is Θ extended by δ *with its mark as a hypothesis*. That is how §5's grammar table uses it (Lemma C), and it is what L needs.

## 5. Soundness

- **D.** Each mark's meaning is the final coalgebra (Theorem 9.5). The certificate gives a coalgebra by (a), (b) and step 2 with L. So every instance carries its mark.
- **C.** *[The reason given below is replaced, 2026-12-23: level-wise surjectivity with genuine witnesses also holds for ℰ → ⊤ (`reviews/kernel-soundness-53-54-check-2026-12-23.md` §2). The right reason is that (CF-1) is an adjunction in C at each level, so the lifts are cocartesian, and Gepner–Heine Def. 3.2.6 asks only for finite levels. Also, not every `inv` is finite, only genuine (§3 there). The verdict is unchanged.]* The meanings are the same final coalgebras of C's cells. Every `inv` in a tower is complete evidence, so it is finite, so it is a genuine equivalence in C (§38.7, bi-inverse lemma). A tower whose witnesses are genuine at every level is a genuine `cocart`, `cart` or `dist` in C. The reason is that an equivalence of homs is detected level by level with genuine witnesses after each truncation τ_n, and in C, which is their limit (`kernel-soundness.md` §53.2, last item, and §4 of the check for `dist`). So the rule is sound in C, and it adds no tower source of `inv`.
- **Gl (canonicity).** §39.6's tower test applies to the repaired grammar:
  - its input (i) is the member grammar;
  - its input (ii) is the grammar's stability under substitution;
  - A2 is syntactic rooting, with κ ∈ D allowed by A2's own remark;
  - A3 is S92, where if the fibration marks are properties nothing is compared (§53.1 step 3).
  So instances are displayed as towers over the syntactic instance.

The row is `kernel-soundness.md` §56.
