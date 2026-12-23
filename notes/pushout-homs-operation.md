# One operation for the homs of a pushout

*2026-12-23, "Extend classifiers and fibration colimits". Argument level, unchecked. Asked for after `core-and-points-operations.md` §1: (susp) is the smallest case of the collage-hom formula (CS-hom) of `desc-univ-from-rules.md` §6.4. No fibration is mentioned below.*

## 0. Answer

- **For pushouts along a cosieve there is one finite operation, (coll).** The hom from the old part to the new part is a composite bimodule. It is written as a localisation, and that localisation is itself a finite pushout. So the arity is a finite context and the type is Inv of a canonical comparison, as for (A1), (C1′) and (susp).
- **For arbitrary pushouts there is no finite operation of this kind.** I ⊔_{∂I} ⊤ has the endo-hom ℕ, the free composites of one loop. The homs of a general pushout are free zigzag composites, an initial model, and no single Inv states that.
- So the general form would be an INIT-style characterisation, and I don't recommend it. Every gluing result listed in §3 only needs (coll).

## 1. The operation

A cosieve needs no extra structure. A map χ : A → I has A₁ := χ⁻¹(1) as a cosieve and A₀ := χ⁻¹(0) as a sieve, since no cell of I runs from 1 to 0.

Arity: A, Y : ⋆, χ : A → I, f : A₁ → Y. Put C := A ⊔_{A₁} Y. Then χ extends to C → I, with C₀ = A₀ and C₁ = Y.
- **Bimodules.** Bim(A) := A₀ ×_A [I, A]_χ ×_A A₁, the arrows of A over the arrow of I. Bim(C) is defined in the same way. Both are finite terms.
- **Bar object.** T := Bim(A) ×_{A₁} (A₁ ×_Y [I, Y]). Its objects are pairs (u : a₀ → a₁, v : f a₁ → y). Composition gives a map T → Bim(C).
- **Identifications.** Let V := Bim(A) ×_{A₁} [I, A₁] ×_{A₁} (A₁ ×_Y [I, Y]), with objects (u, α, v′). The lax squares u ⇒ α u and v′ ∘ fα ⇒ v′ give a map g : V ⊗ I → T, running from (u, v′ ∘ fα) to (α u, v′). The map T → Bim(C) inverts g's I-direction.
- **Localisation as a finite pushout.** L := T ⊔_{V ⊗ I} V, along g and the projection V ⊗ I → V. Inverting a whole family's I-direction is the same as collapsing it along V ⊗ I → V × J ≃ V.

```
(coll)   arity:  A, Y : ⋆,  χ : A → I,  f : χ⁻¹(1) → Y
         type:   Inv(L → Bim(C))
```

The homs between objects on the same side are those of A₀ and of Y. That is the second half of the operation, or a consequence: A₀ → C is fully faithful because A₀ is a sieve and the pushout does not touch it, and Y → C is fully faithful because A₁ is a cosieve. I write these as part of (coll), since without fibrations I see no other source for them.

*Sound in Cat_ω.* This is the collage of a correspondence and the bar description of a composite of bimodules (Loubaton, arXiv:2406.05425, §4.2; in (∞,1) the standard composite of correspondences). The localisation is that of the two-sided Grothendieck construction at the cartesian edges of the middle variable.

## 2. (susp) from (coll)

ΣY = (⊤ ⋆^co Y) ⊔_Y ⊤. This is a cosieve pushout: χ sends the apex to 0 and Y to 1, and f : Y → ⊤. Then Bim(C) = Hom_{ΣY}(s, t), and T = Bim(⊤ ⋆^co Y) is the object of arrows from the apex, lying over Y. So (coll) gives Hom(s, t) ≃ L, and two computations remain:
- **(J-hom)** Bim(⊤ ⋆^co Y) ≃ [I, Y] ×_Y Y over the target, that is, Hom(apex, y) = Y_{/y}, the lax slice. *Check at Y = D¹:* Hom(apex, s) = pt and Hom(apex, t) = D¹, which are the slices. ✓
- **(arr-loc)** [I, Y] with its target direction inverted is Y, through the source map. In ∞-categories this is colim_y Y_{/y} ≃ Y, the density of slices.

So (susp) = (coll) + (J-hom) + (arr-loc). That is three statements in place of one, so for (susp) **alone** (coll) is no saving. It pays off once more than one gluing result is wanted.

## 3. What (coll) would give

| Result | How |
|---|---|
| (susp) | §2, with (J-hom) and (arr-loc) |
| Homs of the collage of a map t : X₀ → X₁ over I (the hom part of G-tot over ⟦D¹⟧, `dj-over-l.md` §15) | A = X₀ × I, f = t on X₀ × {1}. Bim(A) = X₀'s arrow object, so L = X₁(t–, –) by (arr-loc) |
| The cone collage over Dᵏ, (i) of `desc-univ-from-rules.md` §6.4 | A = X₀ × (⊤ ⋆^co K), f = t; L is the lax colimit by (J-hom) |
| Gluing along a cosieve, for the objects INIT builds as pushouts (cells attached at the top) | directly |
| Homs of mapping cylinders and cones of maps in general, the suspension of a map | directly |

It would not give homs of pushouts along maps that are not cosieves or sieves (loops, identifications inside one side). Those need an inductive description.

## 4. Open

*(susp), (J-hom) and (arr-loc): see §6.*

- Whether (J-hom) and (arr-loc) are already derivable, or are themselves instances of (coll). The join is a collage over I of ⊤ and Y with the terminal bimodule, so (J-hom) might come from (coll) applied to the defining pushout of ⊤ ⋆^co Y. That would make (susp) = (coll) + (arr-loc).
- Whether the same-side clause can be dropped, i.e. derived from χ.
- Soundness beyond Cat_ω: like (susp), (coll) fails in the Set model, where I is a point.

## 5. The rows marked T in `wanted-results.md` §3, one by one (2026-12-23)

*Judged by the wanted results alone. The core no longer needs (susp) (`core-and-points-operations.md` §2B).*

| Row | Does (coll) give it? |
|---|---|
| ℕ, ℤ, Bool are sets; 0 ≠ 1 | **Yes.** ⊤ ⊔ ⊤ is a cosieve pushout (A = ⊤ over 0, A₁ = ∅, Y = ⊤). So Hom(0, 1) = L = ∅, and both summands are fully faithful by the same-side clause. 0 ≠ 1: isZero : ℕ → ⊤ ⊔ ⊤ sends a cell 0 → 1 to a cell in an empty hom. Sets: ℕ ≅ ⊤ ⊔ ℕ (Lambek), the summand inclusion is fully faithful, so Hom(m+1, n+1) ≅ Hom(m, n). Disjointness gives Hom(0, n+1) = ∅. Induction on ℕ then gives each hom ⊤ or ∅. ℤ and Bool are coproducts of these. Uses C (ℕ is a groupoid) as before |
| Coproducts are disjoint and stable under pullback | **Disjoint: yes** (same argument for A ⊔ B). **Stable: no.** X ≃ X₀ ⊔ X₁ for X → A ⊔ B is extensivity. (coll) does give that X₀ ⊔ X₁ → X is fully faithful (homs over I between the fibres vanish, and within a fibre they are X's). Essential surjectivity needs Core(X) = Core(X₀) ⊔ Core(X₁), which is the same statement for groupoids. That is descent |
| A family over a colimit is given piece by piece | **No.** This is descent itself |
| ΩS¹ ≃ ℤ; paths in a graph; words in a free group | **No**, as expected. S¹ is a localisation of a ⇉ b, or I ⊔_{∂I} ⊤. Its loop hom is a hom of a localisation (zigzags), not a collage hom. (coll) does compute the hom of the parallel pair a ⇉ b (two points), since a ⇉ b is a cosieve pushout of the join ⊤ ⋆ (⊤ ⊔ ⊤). The localisation step is outside. Paths in a graph: only for graphs whose edges all run from one part to the other. Longer paths are free composites, an initial model |
| Quotients of sets are effective | **No** (descent) |
| Families by recursion on ℕ | **No** (families) |
| The Yoneda lemma | **No.** It needs maps of families, and fails for an arbitrary P → C |
| Left Kan extension is the Kan extension | **No** (families) |
| Finite sets, BAut(F) classify | **No** (descent) |
| Pasting diagrams of dimension n are n-categories | **The homs: yes, with (susp).** A pasting diagram is a wedge of suspensions, and a wedge is a cosieve pushout. Σ preserves pushouts (formal), and (susp) gives Hom_{ΣP}(s, t) = P. So the homs are computed recursively, and the level follows by §2A's recursive definition of `trunc n`. Free category on a graph: no (above) |
| An object is an n-category if its homs are; the (∞,k)-core; right adjoints from universal arrows | **No** (the T part is about families or transport) |

**Summary.** (coll) gives the rows that are about homs of things glued at their boundary: disjoint coproducts, 0 ≠ 1, sets ℕ/ℤ/Bool, homs of pasting diagrams (with (susp)), collages and cones. It gives no row about families, and nothing about ΩS¹. So **it does not replace transport and descent.** It is a candidate for the hom half of them.

**Lemma or rule?** In the old kernel, collage homs over I followed from transport and descent (`dj-over-l.md` §15). Collage homs over a general χ : A → I needed lax descent along a cosieve (`desc-univ-from-rules.md` §7, (LD-cos)), not just DESC₀. So (coll) is a lemma of the finite transport form if that form includes descent along χ : A → I, meaning families over A given by their restrictions over 0 and 1 and a transport. If it only glues over ⊤ ⊔ ⊤, over finite colimits, and transport along arrows, then collage homs over I come out (the §15 argument), but general (coll) does not. In that case (coll) would be its own rule, needed in addition, for the pasting-diagram and cone rows.

## 6. Do we want (susp), (J-hom) and (arr-loc)? (2026-12-23)

*By "Check the strict inner interchange proof", which took these three over. Argument level, **checked** (`reviews/pushout-homs-s6-and-lemma0-check-2026-12-23.md`), with its points applied. (N1) is descent at one unmarked arrow, `universality-carry-over.md` §2.*

**Outcome.** None of the three should be a rule.

| Statement | Wanted result that uses it | Status |
|---|---|---|
| (susp) | the homs of a pasting diagram, so "a pasting diagram of dimension n is an n-category" (`wanted-results.md` §3). The core no longer uses it (`core-and-points-operations.md` §2C) | a lemma, given (N1): §6.1 |
| (J-hom) | none. It only served to get (susp) from (coll) | drop |
| (arr-loc) | none on the list. It served (susp), and collages over I | drop as a rule. It is a theorem of the present rules: §6.2 |

*If (N1) is not adopted,* the row on pasting diagrams is the only reason for (susp). It would not be enough alone: the homs of the wedges need (coll), or descent, as well.

### 6.1 (susp) from (N1)

The proof is encode–decode. It uses neither (coll) nor (J-hom) nor (arr-loc). ΣY is Y ⊗ I with its ends collapsed to s and t.

1. *The family.* Define a fibration E over ΣY with E_s := ⊤ and E_t := Y. Over Y ⊗ I it has to restrict to Y → Y at the end 0 (the constant family ⊤) and to Y × Y → Y at the end 1 (the constant family Y). By (N1), such a fibration is given by **any** map over Y between them. Take the diagonal y ↦ (y, y). It does not preserve the lifts, since the lift of y → y′ at (y, z) keeps z fixed. So the form of (N1) with arbitrary maps is needed.
   In words: the arrow φ_y : s → t of ΣY takes the point of E_s to y in E_t.
2. *Maps out of E.* Let F be a fibration over ΣY. A map E → F that preserves lifts is, by gluing, a point a of F_s, a map g : Y → F_t, and over Y ⊗ I a cell comparing g(y) with the transport of a along φ_y. The point y of E_t is itself the transport of the point of E_s along φ_y, so preserving lifts makes this cell invertible. So g is determined by a, and maps E → F are the points of F_s.
3. *Yoneda.* The lax slice s ↓ ΣY is the free fibration on the point s, so maps from it to F are also the points of F_s. Hence E ≃ s ↓ ΣY over ΣY. The fibres at t are Y and Hom_{ΣY}(s, t). The equivalence sends y to φ_y, which is φ̂_Y. ∎

*What it uses:* (N1) for fibrations; the same gluing for maps that preserve lifts (step 2); that the lax slice is the free fibration, which is formal in the new form; and for step 2 that a map preserves lifts as soon as it commutes with the action α. It does not use the collage presentation (N2). Step 2 also needs that in a glued fibration the lifts of the squares and higher cells of Y ⊗ I are the comparison cells of the datum. That is (N3), or a clause of (N1) for cells (P2 of the check).

*The side on which 2-cells act* (P3 of the check). For a map h that does not preserve lifts, the comparison runs from "transport, then h" to "h, then transport". So the square of the cylinder must run from the path that goes along I first to the path that goes along Y first. This gives φ_y ⇒ φ_{y′} for y → y′, and Hom(s, t) ≃ Y covariantly. ΣY is defined from that cylinder. The other cylinder goes with cartesian fibrations.

### 6.2 (arr-loc) is a theorem

Let V := [I, Y] ×_Y [I, Y] be the composable pairs (u, α), let g : V ⊗ I → [I, Y] run from u to α u with the source fixed, and L := [I, Y] ⊔_{V ⊗ I} V. The claim is that the source map gives L ≃ Y.

1. ev₀ is constant along g, so it induces r : L → Y. Constant arrows give c : Y → [I, Y] → L, and r c ≡ 1.
2. Send u : a → b to the pair (1_a, u) in V. Then g on this pair is an arrow from 1_a to u, natural in u. In L the family g is collapsed along V ⊗ I → V, so the two ends of this arrow agree by a cell of type ≡. So c ∘ ev₀ ≡ the inclusion [I, Y] → L.
3. To pass from [I, Y] to L, the two maps L → L must also agree on the collapse. A map V ⊗ I → L factors through V in at most one way, because constants L → [I, L] are monic, at every level (Corollary of Lemma E⁺, `invertible-cells-by-coherence.md` §4). So there is nothing more to compare, and c r ≡ 1. ∎

It uses pushouts, cotensors and composition, and no fibrations.

| Item | Owner |
|---|---|
| Whether (N1) is in the new descent. It decides (susp), and with it the row on pasting diagrams | "Settle the kernel mark judgment" |
| (N1) with a clause for cells, or (N3) | "Settle the kernel mark judgment"; (N3) is argued in `alpha-lift-cocartesian.md` |
