# Check of `universality-new-kernel.md` §5, (U-lax)

*2026-12-23, by "Review the checker's new features", at the coordinator's request. By hand, at argument level.*

## 0. Verdict

**The statement and the counterexample are right. The proof has three gaps, and all three can be filled.**

**The counterexample is right.** Over one unmarked arrow (base ⊤ → ⊤, data h : F₀ → F₁), the Gray lax colimit (F₀ ⊗ I) ⊔_{F₀} F₁ is not the total object, which is the collage (F₀ × I) ⊔_{F₀} F₁.
- In the total object, cocartesian lifts make the naturality squares of fibre arrows invertible.
- The difference is the mixed cells of F₀ ⊗ I, and F₀ ⊗ I[N⁻¹] ≃ F₀ × I is (C1′).
- Already F₀ = I gives I ⊗ I ≠ I × I. If F₀ is a groupoid there is no difference (Prop. 9.3 of `vestigial-review.md`).
- So "invertible" is false at partial marking, and the localisation is the right form.

**The three gaps:**
- **P-1.** K §6 propagates *epis*. Step 3 needs the *image* of restriction. That needs localisations, with their families, propagated along the same presentation. The skeleton is the same, but it has to be written.
- **P-2.** Step 2 is not (U1). It is the total object of a →-glue being its collage, which is open (`descent-and-what-it-gives.md` §7).
- **P-3.** N has to be read as a generic family. At arrows only, point by point, it is too small.

## 1. Use of (C2) and the propagation (P-1)

- (C2) says that c : E ⊗ I → P is a localisation. So restriction along c is monic on mapping spaces, with image the maps that invert N ✓.
- Step 3 uses this for c_{D^{d−1}⊗I}, citing K §6. K §6 shows only that c_{K⊗I} = (C2 at P_K → B ⊗ K) ∘ (c_K ⊗ I) is epi. Monic restriction follows from that. The *image* does not.
- The same skeleton does give the image, with three facts:
  1. **Localisations are stable under – ⊗ I.** D^m_inv ⊗ I is the localisation of D^m ⊗ I at the cells top ⊗ 0, top ⊗ 1 and top ⊗ i, because a cell of the lax cotensor is invertible iff its ends and its filler are. So the family f becomes {f ⊗ 0, f ⊗ 1, f ⊗ i}.
  2. **They are stable under composites,** with the union of the families pulled back.
  3. **They are stable under pushouts and under maps of spans that are pointwise localisations.** Restriction is then a fibre product of monics, and its image is the maps that invert the union.
- The pushouts of the P_K are (U1), as in K §6. With these three facts, c_{K} is a localisation for every K in the presentation, by the same induction.
- *Suggestion:* **define** N_v as the family that c_{D^{d−1}⊗I} inverts, as produced by this induction. Then identifying it with "naturality cells at vertical arrows" (P-3) is a lemma, and not part of the statement.

## 2. Step 2 is not (U1) (P-2)

- (U1) handles the pushout that attaches B_v ⊗ I to S′.
- But "the new datum of a map G → Z is a map out of P_{D^{d−1}⊗I} relative to the boundary, with ends r_x pr_E and r_y E_v" needs more. It needs that the total object of G|_{B_v⊗I}, the (DESC) glue at → of (E_x, γ(v)*E_y, E_v), is the collage P ⊔_{P|₁} γ(v)*E_y.
- That is a total-space statement over a cylinder, and a cylinder is not a pseudo pushout of its ends.
- Level 1 of (DESC) does not give it either. It describes maps of fibrations, which preserve transport, so σ is invertible. Here arbitrary maps to Z are needed, with a non-invertible cell r_x ⇒ r_y E_v.
- So step 2 rests on "the collage as total space at →", which `descent-and-what-it-gives.md` §7 lists as open (owner: this note's author). It is reachable through (COLL′) applied to the total over B_v ⊗ I → I (N2, in parametrised form).
- Cite that input in step 2 and in the inputs line. At full marking it is not needed, since the cylinder is then invertible (U-4 of `reviews/u1-and-effective-quotients-check-2026-12-23.md`).

## 3. What N is (P-3)

- For d ≥ 2, c_{D^{d−1}⊗I} also inverts the mixed cells of vertical cells with the D^{d−1} directions, and the triple mixed cells. So "the naturality cells N_θ(d) at the vertical arrows d" is only right if it is read in either of two ways:
  - as the generic family over the object V of vertical arrows of the base-changed fibrations, whose families over V then cover vertical cells of every dimension and every direction of the cylinder;
  - or as the family of P-1.
- Read at arrows only, point by point, it is too small. That is the remark (L1) of `dj-over-l.md`.

## 4. The rest

- *Step 1* ✓: the attachment of a lax cell is the pushout along γ(x) ⊗ ∂(D^{d−1} ⊗ I).
- *Step 3* ✓, given P-1 and P-2: C's datum is the same path precomposed with c, and the ends agree.
- *Step 4* ✓, with the citation corrected. A map of pushout presentations that is a localisation piece by piece is a localisation at the union (P-1, fact 3). It is not "epis are closed under pushouts".
- *"At full marking N is empty"* ✓.
- *"Over a variable base"*: a remark. I agree that the only reading there is the tautology.

## 5. Open

| Item | Owner |
|---|---|
| P-1 (localisations propagate, and N_v defined by them); P-2 (cite the collage total at → / (COLL′) in step 2); P-3 | "Extend classifiers and fibration colimits" |

## 6. Addendum: the new §5.1 (the total object over a cylinder is the collage)

*Read after P-2 was applied, at the author's request.*

**The lemma holds, and it closes P-2.** Three precisions:

- **S-1 (compare by a map).** Construct the comparison T′ → T before applying (COLL′).
  - The map of fibrations (S ⊗ I) ×_S F₀ → F over S ⊗ I is, by level 1 of (DESC), the identity at end 0, h at end 1, and σ = refl. The transport of the product piece is the identity, and that of F is h.
  - Together with F₁ → F, which agrees with it over F₀-over-1 through h, it gives T′ → T over S ⊗ I.
  - It then remains to see that this map is invertible on the ends and on the crossings. An equivalence over L × R between two-sided fibrations is automatically one of bimodules.
  - As written, the proof computes H_T and H_{T′} separately and then identifies them. That needs the identification to respect the actions, and the map gives that for free.
- **S-2 (the transport along a crossing).**
  - By K's (3), a crossing is c = (b, 1) ∘ (m ⊗ i) ∘ (a, 0), and c_! = b_! ∘ h ∘ a_!. That is transport in F₀ along the part before the crossing, then h, then transport in F₁ along the part after.
  - "h followed by transport in F₁ along the S-part" drops a_!. Since h does not commute with transport, the position of the crossing point matters.
- **S-3 (the computation for T′).**
  - *Ends.* Fibres of T′ at 0 and at 1 use the fact that the end fibres of an object over I preserve pushouts. That is an input of `groupoid-on-the-right.md`. Cite it.
  - *Crossings.* These need three inputs:
    - the homs of a pushout along the cosieve (S × {1}) ×_S F₀, which is (coll) as a lemma;
    - N3 for the pulled-back fibration;
    - the co-Yoneda reduction over the 1-end. Along the 1-end, arrows of the F₀ copy are identified with their h-images in F₁, and this is what moves the crossing point. It gives b_! h a_! f → y, which is T's.
  - "The same computation holds" should name these inputs.

With S-1 to S-3, the item "the collage as total space at →" of `descent-and-what-it-gives.md` §7 is settled at argument level.
