# Second check: `descent-is-effectivity.md` (descent is (effective)⁺)

*2026-12-23, "Extend classifiers and fibration colimits", at the coordinator's request. Read in the order §§1–2, §4, then Lemma 6 and Theorem 7. Particular checks: the sources of the last structures, and no (universal) at → and no contravariant rule anywhere.*

## Verdict

**Right at argument level.** Proposition 2 derives (universal) at → from last structures and lift→, without descent. It answers the separation question of `archive/universal-at-arrow-separation.md`: there is no separating model, and the obstruction θ_w is never met (E-1). There are two inputs to name (E-2, E-3) and no gaps.

## §1, Lemma 1 ✓
- **Sources.** Π(E, Z) = ∀(s : X → S, g : E ×_S X → Z) has the sources X and N ×_P X, with N := E a fibration of either variance and its datum displayed (P7). Both are allowed by the sheet.
- **By the corrected definition** (fibrations-from-cells §1), an arrow of Π over v : W ⊗ I → S has as its g-component a map E ×_S (W ⊗ I) → Z. This is what makes the lift R_v ; g well typed.
- **E-2. Name the square.** The cell (v, 1) : v̂ → b ∘ q, between maps W ⊗ I → S, is W ⊗ (the map I ⊗ I → I with sides c, 1, c, 1 and the unit filler) followed by v. That map is a 1-cell of cones of [I, I] from c to 1₁, so it exists by lift→. It is the "max" square, and since its filler is invertible it needs no connection. R_v is transport of E along this cell, which is j at a point t ≠ 1, so j has to be the whole map.
- *Inv(P)* goes as in `fibrations-from-cells.md` Proposition 5, which I checked for structure (`reviews/fibrations-from-cells-check-2026-12-23.md`). Its only descent input is that E ×_S (W ⊗ ⟦[2]⟧) is a pushout. That is (universal) at ≡, which is itself derived from last structures (`reviews/universality-from-last-structures-check-2026-12-23.md`), so there is no circle.
- **Fib⁻ is a definition and not a rule.** The cartesian structure on Π is built, and its Inv(P) is proved. So no contravariant rule is used.

## §2, Proposition 2 ✓: the key step
1. A section of Π over S = A ⊗ I is a cell between maps A → Π, by the universal property of ⊗ alone. Its q-part is c. No hom of S is computed.
2. By Lemma 1, arrows g₀ → g₁ over c are arrows g₀ → t ; g₁ over 1_{ι₀}. This is Inv(P) for Π at the point (c, g₁).
3. By the corrected definition, the g-component of a vertical arrow over ι₀ is a map out of E ×_S (A ⊗ I) along ι₀ q, which is (A ⊗ I) ×_A E₀.

So maps E → Z are the maps P(t) → Z, and the correspondence is natural in Z and on ≡-cells. ✓

- **E-1. Why θ_w does not appear.** My reduction (`archive/universal-at-arrow-separation.md` §2) went through maps out of L(t), and so through the arrows of A ⊗ I. Proposition 2 goes the other way:
  - maps out of E become sections of Π;
  - Π's lifts along *any* arrow v of S are built uniformly by R_v.
  So no factorisation of crossing arrows is needed.
- Given (effective), (H) and (E) then follow: they are Lemma 4 here, and the core of S. θ_w is invertible as a consequence.
- So the search for a separating model ends. With lift→ and the source N ×_P X, (universal) at → holds in every model.
- *Model check* ✓. In (∞,1)-Cat with ×, P(t) is the relative mapping cylinder, and (universal) holds there, as it must (`archive/universal-at-arrow-separation.md` §1).

## §4 ✓
- **Lemma 4.** k₁ is the identity at the end 0, so it carries w_! f in L(η) to q(w)_! f. Then k_t carries it to F. At F := (x, 0) ↓ S with f := 1 this gives w ≅ ι₀(q(w)). ✓ It uses Lemma 4 of `descent-comparison-form.md`, Prop B and (universal)⁻ at ≡, all with sign + or derived.
- *The core of S* ✓. Monic, with a section through J.
- **E-3. Lemma 5 rests on `smallest-type-theory-comparison.md` §3.1, which is marked unread.** Its step 2 (disks over successors as collapsed cylinders) is the one to check. Until it is read, list it as an input. Lemma 5 itself is right given it: by lift→, an arrow of [I, E′] is invertible iff its ends and its filler are (R2).
- *§3.3 step 1, replaced* ✓. The three kinds of arrows of J cover all arrows. At (1, b, 1) and at the lift part of (a, 1, 1) the square is (tr-comp). The others stay inside one part.
- This replaces my repair in `reviews/descent-comparison-form-directed-check-2026-12-23.md` §6, which was the fillers at the generators. Both work. This one also removes the use of v = − there.

## §5 ✓
- **Sources.**
  - G_Z is glued by (effective)⁺ from the cocartesian Π(E₀, Z) and Π(E₁, Z), with the map h ; –. Any map is allowed.
  - Π(P, Z) in "the ends" uses P → S as a fibration. That is proved just before, under Inv(P), with the lifts ℓ, so the displayed datum exists by then.
  - End P is a limit.
- **Evaluation.** p*G_Z is glued from the pieces by (universal) at ≡ (derived). The pieces agree at i = 0, because transport along c in G_Z is h ; –, by the third clause of (effective). ✓
- **Lemma 6** ✓. By (DESC-maps)⁺, a map of fibrations over the glued S only has to be checked at the arrows of the pieces and at c, so no crossing arrow is involved. Then use (E1), and Yoneda for x ↓ S.
- **Theorem 7** ✓ at argument level. Both composites hold: step 1 by κ_{b;w} = w_! κ_b ; κ_w and naturality of (E2), and step 2 by Lemma 6. The ends and the transport ✓.
- **No contravariant rule** is used. (effective)⁻ is a theorem, and the only rules are (effective)⁺, (DESC-maps)⁺ (from (effective)⁺ by §4), last structures and lift→.

## §6 ✓
The duality is kept as a statement about derivations, with the dual of (effective) a derived term. That is the right reading.

## Items

| Item | Owner |
|---|---|
| E-2 (name the max square) into Lemma 1 | the author ("Verify the repaired inner interchange proof") |
| E-3: a reading of `smallest-type-theory-comparison.md` §3.1 step 2 | its author ("Ask researchers for the smallest kernel"), or a reader the coordinator names |
| The sheet: (universal) and the sign v leave §7; (effective)⁺ at ≡ and → stays | "Make the kernel uniform in CaTT style" |
