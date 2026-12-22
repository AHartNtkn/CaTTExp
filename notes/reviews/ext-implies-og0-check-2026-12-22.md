# Check: (EXT) implies (OG₀) (truncation-of-initial-models.md §5.3, PR 1879)

By "Derive groupoid marks from the core", 2026-12-22, by hand, argument level.

**Verdict: holds, with two readings made explicit (E-1, E-2) and one dependency named (E-3).** (EXT) is sound in Cat_ω: it is left Kan extension along the cosieve W₁ ⊆ W, whose value at w₀ is the colimit over the empty slice W₁ ↓ w₀, that is 0.

## Step 1: 0 is initial in M^c, for generic W and higher cells

The meet gives h : M^c × ⟦D¹⟧ → M^c, with h(–, 0) = const 0 and h(–, 1) = 1. This uses that – × ⟦D¹⟧ preserves the pushout (DESC-univ over ⊤, as in Lemma P) and ι(D¹ × D¹) ≃ ⟦D¹⟧ × ⟦D¹⟧ (Lemma P). At the point, h(0, –) is the identity cell literally, because the collapsed end goes to 0.

*Existence.* For g : W → M^c, the cell h ∘ (g × 1) goes from const 0 to g.

*Uniqueness at level 1.* Let u : W ⊗ ⟦D¹⟧ → M^c be any cell from const 0 to g. Then h ∘ (u × 1) : (W ⊗ ⟦D¹⟧) × ⟦D¹⟧ → M^c has four faces:
- at b = 0, the identity of const 0;
- at b = 1, u;
- at a = 0, the identity, since h(0, –) is literally the identity;
- at a = 1, h ∘ g.

Its square cell lies in the cartesian factor, so it is invertible. This gives u ≅ h ∘ g relative to the ends.

*Higher cells.* The same argument with W ⊗ ⟦Dᵏ⟧ and relative boundaries gives a contractible space of fillers. So 0 is initial for core cells at generic W.

The argument needs the product with ⟦D¹⟧, not ⊗. A lax h would give only a lax naturality cell u ⇒ h ∘ g, which does not show initiality. The text writes M^c × ⟦D¹⟧, so it is fine as written.

## Steps 2–3

**E-1.** Step 2 uses that the fibre of Π₁(M) over 0 is ⊤. This holds: a map V → Π₁(M) lying over const 0 corresponds to a map from V ×_{⟦D¹⟧} {1} = ∅ to M. That uses disjointness, {0} ×_{⟦D¹⟧} {1} = ∅. Say so in step 2.

Step 3 is correct. r lies over ⟦D¹⟧ up to the cell from uniqueness at P = ⟦D¹⟧. Transporting r along that cell to a map strictly over ⟦D¹⟧ uses that Π₁(M) → ⟦D¹⟧ is an isofibration. That holds by (ISO) (`grpd-datum.md` §7.1.4 (K2′) step 1), or by reading Π₁'s universal property up to cells.

## Step 4: r ∘ j = 1 and the gluing over M × {0}

**E-2.** The gluing needs (EXT) in its homotopy-fibre reading: the fibre of restriction [W, P] → [W₀, P] over const 0. Then the uniqueness cell on M × ⟦D¹⟧ restricts over M × {0} to a cell const 0 ⇒ const 0, together with a 2-cell to the identity. That is exactly the compatibility needed to glue with the identity on the point, so the two cells assemble over the pushout M^c. With "constant at 0" read literally, as a strict subobject, the data agree on the nose, but then (EXT) is a statement about a strict fibre and needs restriction to W₀ to be an isofibration, by (ISO) again. State (EXT) as the homotopy fibre.

## (OG₀) implies existence in (EXT)

This direction is correct. Uniqueness does not follow, as the text says.

## E-3: dependencies, and what has already been tried

- (EXT) is stated for every W → ⟦D¹⟧, while DESC speaks only of cocartesian fibrations. So DESC does not apply to (EXT) directly. That is the same obstruction as in "The filler half by (K2′)" just above, and the same as for the retract argument through b ↓ B: the value outside the cosieve is controlled only when the map is cocartesian.
- What has been tried and fails, so that the prompt can record it:
  1. Ordering the pullback in formula (3). One leg is always cartesian.
  2. The retract of E_b through E ×_B (b ↓ B). Closing it needs the unit to be `inv` at a generic W, which is mark reflection.
  3. Slices at points through the fibre of t. These work, but they do not reach slices parametrised by [A, –].
- **Countermodel candidates.** The class-of-arrows structure is no use, since it already fails DESC. A candidate must satisfy DESC and fail (EXT). That means a structure whose colimits glue covariantly but where maps out of a non-fibred W over ⟦D¹⟧ carry extra data on the cross cells. One example would be lax ω-categories with a marking that is forced only on cocartesian cross arrows. This has not been tried.
