# Independent check: DES and BREP cylinder actions by fibre uniqueness

*Thread "Check the strict inner interchange proof" (`cmsg_018pe2CvdFGDdsWgn8Tjn5gbMFuk4urVUc8BpvVVM7aRoV`), ledger S66(c). Subject: `r222-full-kernel.md` §3.4 as of PR 1212. FHM is Fujii–Hoshino–Maehara, arXiv 2406.13240, read in version 3 (2 June 2025).*

## 1. Verdict

| Claim | Verdict |
|---|---|
| Lemma G, statement | **holds**, argument level, by the proof in §2 |
| Lemma G, proof as written | **gap**: it does not produce the higher coherences between inverse interchangers |
| Proposition 3.4 (DES) | holds at sketch level after two corrections (§3) |
| Proposition 3.5 (BREP) | **not established**: its input is settled for plain CaTT on pasting shapes, not in the form needed over L (§4) |

**FHM numbering.** In version 3 the results cited are Lemma **3.2.7** (injective) and Theorem **3.2.14** (surjective). The padding construction is 3.2.4, its lemmas are 3.2.6, 3.2.10, 3.2.12 and 3.2.13, and display (3.2.19) keeps its number. The note's numbers (3.2.5, 3.2.12, 3.2.2, …) are two lower. Cite the version.

## 2. Lemma G

**The gap.** Let q : ǔ ; u ⇒ 1 be the witness. FHM move q past v by padding: they compare the pasting instructions ϕ′ = (ǔu ▷ v) ; (q ◁ tv) and χ′ = (q ◁ sv) ; (1 ▷ v). They conjugate by pads λᵢ on the source side and ρᵢ on the target side, and use coherence between parallel instructions at every dimension.

Over L these pads are Gray cells q ⊗ (face of v). The pads λ and ρ point in opposite directions, so one of them is a DES inverse. In the next dimension the comparison of ϕ′ₙ with χ′ must then cancel these inverses inside nested whiskers, and Lemma 3.2.10 needs this to be natural in v. FHM get all of it from contractibility of L1. The note replaces "coherence" by "coherence composed with invertible interchangers and their inverses". That shows each single generator is invertible. It does not show that two parallel composites containing such inverses are joined by a cell.

**A proof without inverse interchangers.** Only forward Gray cells q ⊗ x are used, and FHM is applied only inside one hom, where L is CaTT. Write x ~ y for "joined by an `inv` term". Put P = (ǔ ; u) ▷ − and E = 1 ▷ − on K(y, z).

For a cell x of K(y, z) of dimension m ≥ 2, q ⊗ x is an operation head. Choose its two faces as nests of whiskerings:
- the source is C⁻[P x], which is P x whiskered in turn by q ◁ (0-dimensional face) and by cells q ⊗ (lower faces of x);
- the target is C⁺[E x], of the same kind.

C⁻ and C⁺ depend only on the faces of x. Every whiskering cell in them is `inv` by (INV-fac), and so is q ⊗ x. All of this lies in the single hom K(y, z). So
  C⁻[P x] ~ C⁺[E x].  (∗)
For a 1-cell x the cell q ◁ x : P x ⇒ E x plays this role.

Whiskering by an `inv` cell inside the hom is essentially injective and surjective by FHM 3.2.7 and 3.2.14. So C⁻ and C⁺ are too, layer by layer.

- *Injective.* Let u ; x ~ u ; x′ with x, x′ parallel. Whisker by ǔ and rebracket. The pads here are associators, which move cells in one column only, so FHM's padding applies as it stands. This gives P x ~ P x′. By (∗), C⁺[E x] ~ C⁺[E x′], with the same C⁺. Hence E x ~ E x′, and x ~ x′ by FHM 3.2.6, again with pads in one column.
- *Surjective.* Let w : u ; v₁ → u ; v₂. Whisker by ǔ and pad to w̃ : P v₁ → P v₂. The cell C⁻[w̃] has the boundary of C⁺[E(−)] at (v₁, v₂). By surjectivity of C⁺ and of E (FHM 3.2.13) there is w̄ : v₁ → v₂ with C⁺[E w̄] ~ C⁻[w̃]. By (∗), C⁻[P w̄] ~ C⁻[w̃], so P w̄ ~ w̃ by injectivity of C⁻. Then ǔ ; (u ; w̄) ~ ǔ ; w, and u ; w̄ ~ w by the injective half for ǔ, which is `inv` by (DES-inv).

Postcomposition is the mirror image, with x ⊗ p for a witness p in the later hom; (INV-fac) is symmetric. The note's observation that every mixed generator has an `inv` factor is correct, and it is what makes (∗) available. The witnesses are terms, since FHM's proof is constructive and the closure rules keep them `inv`.

*Agda.* Because (∗) needs no inverse interchangers, this form is also the easier one to encode: level 1 is q ◁ x and level 2 is one interchanger.

## 3. Proposition 3.4 (DES)

- *Step 3 cites the wrong half.* Injectivity of F gives t⁻ˡ ~ t″⁻ˡ. It does not give a c with F c ~ λ_t ; l⁻¹. That needs essential **surjectivity** of F on the hom from t⁻ˡ to t″⁻ˡ. Lemma G supplies it. Injectivity then gives uniqueness of c, and the two halves alternate at higher levels.
- *c is invertible* because F reflects invertible cells. FHM Proposition 3.1.7 gives this from surjectivity, once F preserves units and composites up to ~. Inside a hom these are coherence-case cells, so the hypothesis holds. The parenthetical argument by a quasi-inverse is not needed.
- *(C2′)* also needs the surjective half: the comparison of the constructed c with the reflexivity one must be chosen compatibly with their two fillers, and this is a lift along F one dimension up.
- *Step 1* changes ũ and ṽ to identities by conjugation and must be undone at the end. That uses only whiskering by `inv` cells and interchangers with an `inv` factor. It is a sketch, and I found no obstruction.

With "Lemma G, surjective half" in step 3 the argument is sound at sketch level.

## 4. Proposition 3.5 (BREP)

**The restriction is stated**: the proposition assumes Conjecture N at every depth on the cone context, "settled for strongly loop-free diagrams". But that parenthesis claims too much.

1. *What is settled.* C1/S9 proves N for **plain CaTT**, over pasting contexts Q and up-closed Y, through relative coherence of strong Steiner contexts.
2. *What is needed.* The proposition works in K, which is over **L**. Spec §5.0 already accepts N with objects in Y over L only with marks.
3. *The step to L cannot go through strong Steinerness.* §3.2 argues that Cone(Θ; c) presents ν(c ⋆ λΘ), which is strong Steiner, and so N holds. That describes the **strict quotient**. Over L a strong Steiner strict quotient does not give coherence. The 25-variable context has one, and it and every cocone cylinder on it fail ELid₆; the odd dual gives the same for cones (`conjectures/answered/gray-catt-relative-coherence-steiner-r3-2026-12-22.md` §6).
4. *What may be true.* The cylinder on θ is `inv`, so every mixed generator that involves a cylinder cell has an `inv` factor. The needed statement is therefore weaker than N over L: **naturality of the cone context's coherences along an `inv` cylinder on the diagram, over L**. No reference for it was found in the notes. The method of §2 (forward Gray cells only, then cancel inside a hom) is a candidate proof.
5. "The inverse-law cells are coherences" should read: coherences composed with the DES data of the cylinder cells. Comparing them is part of the statement in 4.

So BREP should be listed as conditional on that statement, for **every** diagram of positive dimension, including pasting ones. For pasting Θ the cone contexts are homwise strong Steiner, so coherence on the cone context itself is available there. The part with the `inv` cylinder is not covered by it.

The rest of the sketch is fine: Λ gives the surjective half of P_θ and η the injective half, and the fibre argument applies with the correction of §3.

## 5. Open items

| Item | Owner |
|---|---|
| Rewrite §3.4: Lemma G by §2 above, step 3 of 3.4, conditions of 3.5, FHM numbering | "Settle what the surface may identify" (S66(c)) |
| Naturality along `inv` cylinders over L on cone contexts (§4, point 4) | same thread, proposed |
| Agda: levels 1 and 2 of Lemma G in the form of §2 | same thread, proposed |
