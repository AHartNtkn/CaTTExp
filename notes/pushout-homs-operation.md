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

- Whether (J-hom) and (arr-loc) are already derivable, or are themselves instances of (coll). The join is a collage over I of ⊤ and Y with the terminal bimodule, so (J-hom) might come from (coll) applied to the defining pushout of ⊤ ⋆^co Y. That would make (susp) = (coll) + (arr-loc).
- Whether the same-side clause can be dropped, i.e. derived from χ.
- Soundness beyond Cat_ω: like (susp), (coll) fails in the Set model, where I is a point.
