# Homotopy canonicity response, §4 (initial algebras): check

*Thread "Check the strict inner interchange proof", 2026-12-22, ledger E11 and S52. Subject: §4 of `conjectures/answered/homotopy-canonicity-free-objects-analysis-2026-12-22.md` (commit dd507c47), with §§1–2 for the setup, against the prompt's former 4 and spec §9.3. Also `kernel-soundness.md` §34.7. The derivation in §1 is machine-checked by the native checker. The rest is at argument level.*

## 0. Verdict

**The construction is right for signatures without marked operations. For the grammar as posed it fails, because that grammar is unsound. This is a defect in our spec, found here, and it is repaired in this PR.**

| Point | Verdict |
|---|---|
| INIT with an operation marked `inv` | **Unsound as the spec and the prompt stated it.** Any two points of any object become equivalent (§1). Repaired by a source condition |
| Directions of a_M and b_M | **Right** for the prompt's grammar, unmarked. a_M does not exist for cotensor, residual or marked-limit sources, which the spec allows (§3) |
| Induction for cells between composites | **Passes.** A cleaner proof by inserters gives the coherence (§2) |
| (7) | **Passes** |
| (8) | **Passes without marked operations. Fails with them**, also under the repaired grammar: K M is then not an algebra. Replaced (§3) |
| Extension to lax algebra maps | **None.** Everything is about spaces of strong maps |
| Our kernel's INIT | J1 and J2: **covered**, by §3's version. The lax-level clause: derived under (PW), so nothing to cover. **BREP's Λ on open bodies is not covered**, as the response says itself |
| `kernel-soundness.md` §34.7 | **Passes**, with two additions (§3) |

## 1. Marked operations: the rule was unsound

**Counterexample.** Let A be any object and Δ := (X, d : A → X `inv`, p : ⊤ → X). The source A does not mention X, so Δ was positive.
- *Semantics.* A model is an object equivalent to A with a chosen point. A map of models is the equivalence forced by d, and it must match the points. For A = 2 the models at the two points have no common source, so there is no initial model.
- *Syntax.* Let I := μΔ, a : ⊤ → A, and r_a := rec at the model (A, 1_A, a). Then r_a ∘ d ≅ 1_A, so r_a ≅ d⁻¹ for every a. Also r_a ∘ p ≅ a. So a ≅ d⁻¹ ∘ p ≅ b for all points a and b of A.

So any two points of any object are joined by an invertible cell. With A = ⊤ ⊔ ⊤ and T-coprod, ∅ gets a point. The derivation uses only rec, β, (BREP-mark) and (DES):

```
let I (A : *) := Mu{ (X : *) (d : A -> X)^inv (p : top -> X) }
let dd (A : *) : A -> I(A) := Lam(I(A); A; d)
let pp (A : *) : top -> I(A) := Lam(I(A); top; p)
let di (A : *) : I(A) -> A := inv_l(dd(A))
let r (A : *) (a : top -> A) : I(A) -> A := rec(I(A); A, id(A), a)
let bd (A : *) (a : top -> A) : comp(dd(A), r(A, a)) -> id(A) := beta(I(A); A, id(A), a; A; d)
let bp (A : *) (a : top -> A) : comp(pp(A), r(A, a)) -> a := beta(I(A); A, id(A), a; top; p)
let u (A : *) (a : top -> A) : r(A, a) -> di(A)
  := vcomp3(vcomp(lu'(r(A, a)), whiskR(inv_l(inv_lam(dd(A))), r(A, a))),
            assoc(di(A), dd(A), r(A, a)),
            vcomp(whiskL(di(A), bd(A, a)), ru(di(A))))
check "any two points are joined" (A : *) (a b : top -> A) : a -> b
  := vcomp3(vcomp(inv_l(bp(A, a)), whiskL(pp(A), u(A, a))),
            whiskL(pp(A), inv_l(u(A, b))), bp(A, b))
```

`kcheck` accepted every line before this PR. The Agda positivity check has the same hole (`Binder/Init.agda`, `marksOKAt` looks at the mark and not at the source). No existing vignette used it.

**What went wrong.** The argument "targets preserve limits, so models are closed under limits" covers operations S(X) → T(X). It does not cover the condition that such a map be *invertible*. For a family of models, S(lim Xᵢ) → T(lim Xᵢ) is invertible only if S preserves the limit as well.

**The repair.** *The source of an operation marked `inv` must obey the target condition*: X_i, ⊤, Hom_{X_i}(x, y), cotensors and lax cotensors by fixed objects, and finite limits of these.
- *It suffices.* S and T then both preserve limits and are accessible. So the models with d invertible are an accessible full subcategory, closed under limits, and an initial one exists.
- *Marks on cells need nothing.* Invertibility of a cell is tested in a mapping object into T(X), and it is detected on the factors of a limit, whatever the source.
- *Multimap entries.* A marked entry with two or more inputs is an equivalence out of ⊗, so it is excluded. The rule excludes all of them, for simplicity.
- *Finite limits* may have diagram arrows that are terms over earlier entries. These are natural for strong model maps, so the limit is still preserved. A checker may accept fewer.
- *Sorts over bases.* Read the condition in the slice over the target's base. Otherwise the counterexample returns: q : A → X₁ over A, marked, makes X₁ ≅ A legitimately (A is terminal over A), and then d : X₁ → X, marked, gives X ≅ A.
- *Existing uses are unaffected*: ℤ (source X), localisation-type operations [B, X] → [A, X], and all marked cells (cocones, truncation, images, circles).

*In this PR:* spec §9.3, the kernel summary, the native checker (`limit_src` in `check.rs`), and vignette 27 with negative controls. All vignettes pass.

**Effect on the response.** The prompt allowed "some operations … invertible" and told the researcher to assume soundness. For that grammar the answer "yes" is false: in ⟦D¹⟧ the two end points become joined by a cell 1 → 0, which is no CaTT term over D¹. With the repaired grammar the question is well posed.

## 2. What passes

**(6), entry by entry.** X: identity. Parameters: p_i. ⊗: a ⊗ a in order, then m. Products: G preserves them, also in the finite theory, since they have no marks. Colimits: the image cocone. Targets: the image cone; for a cotensor, the mate of evaluation precomposed with p; for homs, the hom map at fixed ends. Every direction is right, and nothing swaps two inputs. The example (A ⊗ X) ⊗ (X × B) is right.

**Cells between composites.** The response checks boundaries by pasting squares, which leaves the higher coherence implicit. It can be had at once. Build the telescope one entry at a time. Let Alg^A_n and Alg^P_n be the ∞-categories of algebras and *strong* maps for the first n entries, below and in 𝒱, and K_n : Alg^A_n → Alg^P_n.
- The next entry's source and target are functors on these. So a and b are natural transformations a : S_P K_n ⇒ G S_A and b : G T_A ⇒ T_P K_n.
- For an operation, the algebras of the next stage are the inserter of S and T. A lax square of this kind induces a functor of inserters, d ↦ b G(d) a, functorial at all levels. This is K_{n+1}.
- For a cell entry, use the inserter relative to the boundary, which consists of two sections of the same mapping functor. K_n carries one boundary to the other by the naturality of a and b.

*Precision.* In a composite a cell slot need not be rightmost: α ⊗ F for a cell α gives the input order (S, D¹, F). So "the whole hom containing the cell" has to be read as the space of ordered multimaps with the slot in its place. The pairing m is defined on ordered lists that include free shapes, so this costs nothing, and no swap occurs.

**(7).** Induction on T, by pullback pasting. For [A, –] applied to T: (P\T_P U) ×_{P\T_P GM} (P\G T_A M) ×_{P\G T_A M} G(A\T_A M) cancels to the stated form. Homs at fixed ends are the same. b_M need not be invertible.

**(8), without marked operations.** By (7), glued algebras are the comma ∞-category Alg^P ↓ K. An object (U₀, M₀, U₀ → K M₀) with U₀ initial is initial over every map out of M₀. This is (8), and the fibre is contractible over the given f. The finite reading is right: only U₀ is used as initial against arbitrary models, and it lives in 𝒱.

**No lax maps.** (8) is about mapping spaces of strong maps, and a and b are natural only for those. The response claims nothing for directed transformations, and nothing follows by accident. This agrees with (PW).

## 3. Where (8) fails, and the replacement

**Marked operations.** The response says that marks are respected because "applying G to their inverse data and whiskering gives equivalences". That is right for cells. For an operation, d_{KM} = b_M G(d) a_M is a *composite* with a_M and b_M, and these are not invertible in general. *Example in the repaired grammar:* d : X → [A, X] marked, with A displayed by p : P → GA. Then d_{KM} is GM ≃ G[A, M] → [P, GM], which is not an equivalence in general. So K M is not a marked algebra, and the second space in (8) is not a mapping space of marked algebras. For the same reason the displayed condition is not "d_U is an equivalence". It is that S_P U → T_P U ×_{T_P GM} G(T_A M) is one.

**Sources of the spec.** The spec also allows cotensors and residuals by fixed objects and finite limits as sources. For [A, X] the map a_M would have to go [P, GM] → G[A, M], and it does not exist. The response says so. For marked finite limits it does not exist in the finite theory.

**Replacement.** This is the argument of the first gluing review's §5 and of `kernel-soundness.md` §34.7. They agree, once S′ is defined by recursion with the gluing's own formers, as corrected there. In fibred form:
1. For M below, let S′_M and T′_M be the glued source and target on 𝒱/GM. A glued algebra over M is an algebra for them over G(d_M). It is marked when S′_M(U) → T′_M(U) is an equivalence.
2. *The projection from glued algebras to algebras below is a cartesian fibration.* For f : M₀ → M and U over GM, put f*U := U ×_{GM} GM₀. Its operation is S′_{M₀}(f*U) → S′_M(U) → T′_M(U) together with G(d_{M₀}). This lands in T′_{M₀}(f*U), because T′_{M₀}(f*U) ≃ T′_M(U) ×_{G T_A M} G T_A M₀: T_P preserves the pullback.
3. *Marks pass to f\*U.* **(Missing in §34.7.)** For a marked d the source is also of target type, so S′_{M₀}(f*U) ≃ S′_M(U) ×_{G S_A M} G S_A M₀. Then d for f*U is a pullback of equivalences, since d_M and d_{M₀} are invertible.
4. *The fibre over M has an initial object.* 𝒱/GM is presentable, S′_M is accessible, T′_M preserves limits, and for marked d so does S′_M.
5. The initial object U₀ of the fibre over μΔ_A is the glued initial algebra. Maps out of it over f are maps U₀ → f*U in that fibre, which form a contractible space over that very f. Families of f, and so the comparison cells of J2, are handled by pulling back.

No comparison a_M, no K, and no initiality below against unmarked models is used. In the unmarked case with a_M available, this U₀ is the response's μ_{Δ_P}. *Second addition to §34.7:* for sorts over bases, work over GM_i ×_{GB_i} P_{B_i}, with P_{B_i} the displayed base, since the parameter comparison P_{B_i} → GB_i only goes this way. Object marks (`grpd_k`, `⋆^{≤n}`) pass to f*U because they are closed under limits.

## 4. Against our kernel's INIT

- *INIT-form, J1, J2 and uniqueness at invertible levels:* covered by §3 for the whole grammar of spec §9.3, with the repaired condition on marked operations.
- *The lax-level clause and INIT-lax:* derived from J1/J2 under (PW). They add no terms, so canonicity needs nothing for them. The response neither proves nor needs them.
- *BREP:* **not covered.** Our primitive is Λ_Δ c for an arbitrary term c over a variable model, with a β cell at every σ. INIT is derived from it, and the converse needs the span translation. The displayed β cell must lie over the given syntactic one, so the body has to be natural along rec_σ in the glued model. That is the relational lemma (route (B)), and §4 does not replace it. The response's scope note says this.

## 5. Open items

| Item | Owner |
|---|---|
| Source condition for marked operations in Agda: `Binder/Init.agda` and `Binder/Brep.agda` (`marksOKAt`), the derivation of §1 under the old check, its rejection under the new one, dependent proofs | The Agda thread the coordinator has asked to own the INIT repair |
| Fold in §3 (step 3 and bases) into `kernel-soundness.md` §34.7; Theorem K's row 11 with the repaired hypothesis | "Prove the whole kernel sound" (E11) |
| BREP bodies in the gluing | same thread, route (B) and the marked-gluing prompt |
