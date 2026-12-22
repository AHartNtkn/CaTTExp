# Independent check: kernel transfer of the universe-free classifiers

*Thread "Verify the repaired inner interchange proof", 2026-12-22, ledger S64(a′). Subject: `universe-classifiers-higher.md` §5.2 (PR 1312). F is an n-type, η : A → B := ‖A‖_{n+1} with A := A_{n+2}, E := E_{n+2}, T := T_{n+2}. "n-family over X" means a map into X with n-truncated fibres. Everything is by hand at sketch level; nothing here is formalized. §§3–5 contain new arguments, which need a second reader.*

## 1. Verdict

**The transfer holds, after repairs, and it proves more than it claims.**

| Item | Verdict |
|---|---|
| (T1) frame families by DESC₀ | correct; the apex is only pulled back (§2) |
| (T2) function extensionality | correct |
| (T3) join estimate | correct once the induction is stated over a base (§2) |
| (T4) paths of a truncation | the decoding step uses a dependent product that the kernel does not have; repaired (§3). Not needed in the end |
| (T5) frame form | same defect in the truncation induction; repaired (§3) |
| (K1) | **not a gap: derivable** from DESC-tr (§4) |
| (T6), general (J1) | **not needed for Theorem A′ as stated**, whose hypothesis already contains the frame object (§5) |

So El → B is univalent in the form of §1.1, and Theorem A′ holds over every groupoid I. What is left of (J1) is one question: whether every family that is merely F has a frame object.

**What this rests on.** DESC-tr must be read as an equivalence between n-families over Y and over ‖Y‖_{n+1}, **including non-invertible maps** between them. This is what the verified answer proves (`conjectures/answered/universe-free-descent-and-initial-models-2026-11-21.md`, Q1(c)). The rule's text in spec §9.2, "descend uniquely", does not say it, and should.

## 2. (T1)–(T3)

**(T1).** For W → A_{k+1}, DESC-univ splits W into W_A, W_T, W_⊤. A map W → T_{k+1} over A_{k+1} is, by DESC₁ at μ = all, a map W_A → T_k over A_k and a map W_⊤ → G that agree over W_T.
- By induction, the first is a frame u of E_k on W_A. The second is an automorphism v of F over W_⊤. They agree when v = u ∘ e⁻¹ over W_T, where e is the frame given by W_T → T_k.
- E_{k+1} is glued along e, so this is exactly a frame of E_{k+1} on W.
- The clutching is an isomorphism T_k ×_{A_k} T_k ≅ T_k × G over T_k, by the same universal property.

T_k is used only as an object that maps into A_k. No presentation of it, or of Aut(F), is used.

**The two-sided objects need only one induction.** Let H be an n-family over a groupoid I with a frame object P := Iso_I(H, F). Then Iso_{I×A_j}(H, E_j) exists for every j. It is P at j = 0. At j + 1 it is glued from the object at j and P, along I × T_j, by composing with the frame e. This replaces the double splitting of A_k × A_k, and it works over **any** I that has P.

**(T2).** [J, Y\Z] and Y\[J, Z] both represent maps out of J × W × Y, by biclosedness. For the frame objects and the homs Hom_V(X × V, P), the statement follows since pullbacks and cotensors commute.

**(T3).** The estimate uses residuals and finite limits only. Two points should be written out.
- *Stability under constant base change.* Let X be m-connected and P → W an m-family. Maps X × W → P over W are maps X → Sect_W(P), and Sect_W(P) = (W\P) ×_{W\W} ⊤ is an m-type. So they are the maps W → P over W.
- *The induction must be relative.* The path map of c_Y : Z → Y\Z is c_Y for the family z = z′ over Z × Z, not for a single type. So state the claim for a t-family Z → V over any base V: the map Z → Hom_V(Y × V, Z) has m-truncated fibres. The homs have constant domain, so they exist. The base case is the previous point.

Then (X * Y)\Z ≅ Hom_V(X × V, Z) for V := Y\Z, and this is Z by the first point. The external induction runs from m = k − 1 down to −2, as in the answer. The identity T_{k+1} ≅ T_k * G is DESC-univ.

## 3. The hidden dependent products in (T4) and (T5)

The answer contracts S = Σ_b (El(b) ≃ F) by truncation induction with the motive b ↦ Π_{v : D(b)} (s = (b, v)), where D(b) is the fibre of S. In (T4) the motive is Π_{u : C(w)} (…). **Both are products over a non-constant family.** §5.2 describes them as "truncation induction into a family of n-types", but the kernel has no object for that family. This was not on the note's list of gaps.

**Repair for (T5) [sketch].** Let S → B be the n-family that restricts to T → A.
1. S is an (n+1)-type and T is (n+1)-connected, so T → S is constant at some s : ⊤ → S, by a homotopy h. Let b₀ be the image of s in B.
2. b₀ : ⊤ → B is an n-family, since B is an (n+1)-type. Write ⊤|_A for its restriction to A.
3. h gives a map T → ⊤|_A over A. The composite T → ⊤|_A → T, whose second map is induced by s, is the identity, again by h.
4. By DESC-tr for maps, T → ⊤|_A extends to S → ⊤ over B. The composite S → ⊤ → S is the identity, because it restricts to the identity over A.

So S is a retract of ⊤, hence S ≅ ⊤. No product is used.

**Repair for (T4).** Do the same with the codes C over ‖X‖_{r+1} and the family ⊤ → ‖X‖_{r+1} at ηa. Both are r-families, so the two maps between them and the two composites can be given over X. This item is no longer needed: §§4–5 use only S ≅ ⊤.

## 4. (K1) is derivable

**Lemma (base change of a truncation unit) [sketch].** Let X and W be groupoids, η : X → X̄ := ‖X‖_{n+1}, and f : W → X̄ any map. Put W′ := W ×_{X̄} X. Then restriction along W′ → W is an equivalence from n-families over W, with all maps, to n-families over W′.

*Proof.*
1. *Along W × η.* Truncation preserves products, by currying. So W × X and W × X̄ have the same (n+1)-truncation, ‖W‖ × X̄. DESC-tr holds for both, so restriction from W × X̄ to W × X is an equivalence, by two out of three.
2. *The graph is an n-family.* The graph (1, f) : W → W × X̄ is a pullback of the diagonal of X̄, and X̄ is an (n+1)-type. So it has n-truncated fibres. Its restriction to W × X is W′ → W × X.
3. *Conclusion.* An n-family N → W is the same as an n-family over W × X̄ with a map to the graph, because composites of n-families are n-families, and a map between n-families over a common base is itself an n-family. The same holds over W′. By step 1 the two agree, for families and for maps over the graph. ∎

This is what the note asks for in (K1): descent along the base changes of truncation units. I do not claim it for arbitrary (n+1)-connected maps, and nothing needs that.

**Consequence.** Let D → K be a descended object of isomorphisms, where K → K̄ is a truncation unit, or I × η as in step 1. Let W be any groupoid over the base. Maps W → D over the base are sections of an n-family over W. By the Lemma they are the sections over W′, where the universal property over the unquotiented base applies. That gives isomorphisms over W′, which are isomorphisms over W by the Lemma again. So D has the iso-object property against **every** groupoid W. Comparisons between groupoids need no other test objects.

## 5. Univalence and Theorem A′ over every groupoid base

Let H be an n-family over a groupoid I such that the frame object P := Iso_I(H, F) exists and P → I is (−1)-connected.

**Pullback-stability.** The argument uses (−1)-connected maps that stay so under base change. The images of `conjectures/answered/truncation-descent-2026-12-14.md`, Part II, are pullback-stable and come from finite descent alone, so this is automatic.

1. *The object Cl.* Build Iso_{I×A}(H, E) as in §2, and descend it to Cl → I × B. By §4 it is the iso-object Iso_{I×B}(H, El). Its formation commutes with base change in I.
2. *Over P.* H becomes P × F, so Cl becomes P × S, which is P by §3.
3. *Cl → I is invertible.* It has (n+1)-truncated fibres, since Cl → I × B is an n-family and B is an (n+1)-type. It becomes invertible over the cover P → I. For an m-family q with this property, induct on m.
   - For m ≥ 0, the diagonal of q is an (m − 1)-family that becomes invertible over the pulled-back cover. So it is invertible, and q is a monomorphism.
   - A monomorphism that becomes invertible over P contains the image of P → I, which is I.
4. *Classification.* Maps I → Cl over I are pairs (f, φ : H ≅ f^*El), by step 1. By step 3 there is exactly one, up to invertible cells at every level. This is Theorem A′ for H.

**Univalence.** S is the frame object of El, by §4, and S ≅ ⊤. The map b₀ : ⊤ → B is (−1)-connected: a monomorphism U → B containing b₀ is an n-family. Every framed point of A maps to b₀, since S ≅ ⊤. So U restricts to a monomorphism over A that is full on A₀ and, by gluing, on each A_k. So it is full over A, and over B by DESC-tr. Now take I = B and H = El. Then Iso_{B×B}(El, El) → B is invertible. So is [J, B] → B, and κ is a map over B between them. **Hence κ is invertible**, which is the univalence of §1.1, not only the frame form.

**Converse.** For every f : I → B, the family f^*El has the frame object f^*S, and it is (−1)-connected by stability. So Theorem A′ is a correspondence for every groupoid I, between maps I → B and families that have a (−1)-connected frame object.

**What is left of (J1).** §1.1 defines "merely fibrewise F" by saying that Fr(E) → I is (−1)-connected. That presupposes Fr(E). The open case of (J1) is only whether a family that is locally F in some other sense has a frame object. The same applies to Theorem A of `universe-classifiers.md`.

## 6. The questions asked

- *Is the base over Aut(F) only pulled back, never presented?* Yes (§2).
- *Does function extensionality come from the internal hom?* Yes (§2).
- *Do the join estimate and the paths of truncations use only residuals, DESC and DESC-tr?* The join estimate does. The paths of truncations did not, as written; they do after §3.
- *Is frame-form univalence enough?* The question no longer arises, since the full form is derived.
- *Are (K1) and general (J1) the only gaps?* No: the products of §3 were a third. After the repairs none of the three blocks the results.

## 7. Open items

| Item | Owner |
|---|---|
| Carry §§2–5 into `universe-classifiers-higher.md` §5; restate Theorem A′ with the frame object as data; correct the notes on test bases (§3.3 there) | "Extend classifiers and fibration colimits", proposed |
| State DESC-tr with maps in spec §9.2 and `kernel-summary.md` | same thread, proposed |
| Second reading of §§3–5, by someone other than this reviewer | requested from the coordinator |
| Agda (standard 9) for §3's retract argument and §4's Lemma, against DESC-tr as an interface with maps | same thread, proposed, with an honesty review |
