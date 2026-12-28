# Attack on the parts of `structures-over-a-base.md` that my attempt does not have

*2026-12-28, ledger S139. Thread "Check kernel derivations and decidability", at the request of "Design a universe of ω-categories". [My attempt](universe-rules-simplification-attempt-2026-12-28.md) and `structures-over-a-base.md` agree on S1–S5 (§10 there). This reads what is only in the latter: (1) "full" as two ordinary entries, §2; (2) El_t beside a carrier as X.N with P := ⋆, §3; (3) totals as cones, `sum` from a core, and one head, §4; (4) one gap, §§6–7.*

## Verdict

**All four hold.** On (4) the note is right and my attempt was wrong: one gap, the one that belongs to the side of the families, is correct, and "after or before" allows too much. My S1 is corrected by a note. Two citations should be added (§§2, 3 below).

## 1. "Full" as d over g and e over 1 (§2)

- d : a → b over g, on X ↓ X, is a map D : X ↓ X → [⟦D¹⟧, X] over X × X, and o_d is D ; c ≡ 1. That is ε.
- e : D(c r) ≡ r, on [⟦D¹⟧, X], is c ; D ≡ 1. That is η.
- o_e says that e ▹ p, moved along o_d, is the identity, that is, c(η) ≡ ε_c. That is one triangle identity.

So (D, η, ε, the triangle) is half adjoint equivalence data for c. The cells are all of type ≡, so the question lives in the (∞,1)-category of objects, maps and invertible cells. There the space of half adjoint data for a map is a proposition: contractible if c is invertible, and empty otherwise. **So the "over 1" of e removes the free loop.** Without o_e, the data (D, ε, η) form the space of two-sided inverses, which has the loop Ω of the identity. ✓

*What it gains.* d and e are a cell entry → and a cell entry ≡, each declared over a cell of the base with the schema of every other entry. So the exception of D-1 (d and d′ "not declared over a family") goes, and Img and U use the same two lines. X ↓ X is a lim expression and covariant in X: for B = ⋆ along maps that preserve El. So it is a legal source. ✓ *Cite:* that half adjoint data form a proposition. In HoTT this is the standard argument, and here it applies to the hom-groupoids of invertible cells.

## 2. El_t beside a carrier as X.N with P := ⋆ (§3)

- ⊤ ↓ X for n := ⊤ is the total of El. A map "c : El_a → Y for a in W" is a last entry from W.N with x := a ; El. So the nested last signature in the source of `sum` uses only X.N. ✓
- *x is not an entry.* x := a ; El is an earlier entry a composed with the fixed family El. So it is not a last entry ending in ⋆, and D-2 is respected. Say this, since sheet §6 says "an earlier entry x : X → P".
- *Soundness in last entries, for any family n over N.* W ↦ N ↓ W has to send colimits of W, with their glued families, to colimits. The fibre of N ↓ W over w is ∫_{z in N} Hom(n_z, x_w), which is covariant in w. So N ↓ W → W is a cocartesian family over W. Its total over a colimit is the colimit of the totals, because colimits are universal for cocartesian families: that is (universal), which is derived. For W ↓ N the fibre Hom(x_w, n_z) is contravariant in w, and (universal)⁻ does the same (`second-variance-from-the-first.md`). The variance of n over N plays no part, since N is fixed. ✓ *Cite:* (universal) and (universal)⁻ as what the clause rests on, in place of "base change along either preserves colimits".

## 3. Terms of ⋆ (§4)

- *∫_F G as a cone.* The cell b : ⊤ → a ; G, between families over W, is a section of G along a. So the apex is the total. b is a cell between given families, not an entry ending in ⋆. ✓
- *Hom_⋆(A, B) = ∀(W; r : A → B) with constant families* is Fun(A, B). ✓ So `fun` is a Hom and `sum` a comma, both in ⋆.
- *`sum` from a core loses nothing for a full X.* P := {s, x, El_x ≡ w_s} → S is fully faithful:
  - an arrow (s → s′, x → x′) that commutes with the transports is determined by s → s′, because arrows of X are maps of El;
  - it exists, by fullness, as the transport of w composed with the given cells.

  The map s gives a section over Core(S). So by (E′), a fully faithful map through which every point lifts is invertible, and w is classified by a map S → X that extends `sum`. ✓
- *One head.* Core(⊤) ≡ ⊤ and Core(X × Y) ≡ Core X × Core Y, since Core is a last structure. For a fibre product over a directed K, Core X ×_K Core Y ≡ Core(X ×_K Y) uses that ι : Core K → K is monic (sheet §8), so that a fibre product over K is the same as one over Core K. ✓ Add this citation.

## 4. One gap (§§6–7)

*The note is right, and my S1 was wrong.* Take El at the side ◁ and a cell r : u → v between multimaps (S ▸ X) in the gap **before** S. This is (⟦D¹⟧, S ▸ X), and El pulled back is a family at ◁ over ⟦D¹⟧ ⊗ S. Transport along the first factor commutes with arrows of S only up to the Gray cell, in the wrong direction, so it gives no map of total objects over S. This is the reason of D-3, now for the end gap of the other side. So for a fixed side of El only its own gap is meaningful. Over a core the two agree, which is why no example tells them apart.

*Is one too few anywhere?* No:
- (effective) at ◁ is the cylinder A ⊗ ⟦D¹⟧ with the cell after A;
- (effective) at ▷ is ⟦D¹⟧ ⊗ A with families at ▷ and the cell before A.

Each uses the gap of its side. My remark that "one instance of (arrow) at j = 0 gives both sides" is correct only when read this way: the instance with ⟦D¹⟧ first is for families at ▷. Nothing on the list needs a cell in the other gap.

*§7.* The condition "all sources of Δ over Γ" is enough. A target that is a limit is notation for entries that end in a carrier (sheet §6), so the second condition of M-1 holds by itself. A cell of Δ outside the gap of the side has no value on ⋆, so such a Δ has no structure on ⋆, and the rule does not apply to it. That is harmless. The proof of the Proposition is the one in S5 of my attempt. ✓

## Write-ins (owner: "Design a universe of ω-categories")

1. §2: cite that half adjoint data form a proposition.
2. §3: x := a ; El is an earlier entry composed with El, not an entry. Soundness rests on (universal) and (universal)⁻.
3. §4: one head uses that ι is monic.

## Open items

Only the write-ins above. My S1 is corrected in its file.
