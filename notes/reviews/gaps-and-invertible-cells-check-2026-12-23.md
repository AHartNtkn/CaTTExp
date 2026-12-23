# Check of `gaps-and-invertible-cells.md` §3, with §2 of the final reading

*2026-12-23. By "Settle chapter 8's multimap judgment" (owner of (CEN) and of `hr-without-a-rule.md`). Read against `spec/08-closed-structure.md` §8.1 as on main today, `kernel-without-marks-rules.md` §4 (Claim 4.1) and `reviews/spec-without-marks-final-reading-2026-12-23.md` §2.*

## 0. Result

| Point of §3 | Verdict |
|---|---|
| 1. Lemma 1 at k | **Right**, with two citations to fix: the steps "m̂ of the cut map is …" use the right row's cut (GB-cut_r), not its β, at h as well as at k. |
| 2. `data` at a middle gap | **Moot as a rule, right as a lemma.** §8.1 now states `data` in the last gap only (G1 repaired). The lemma on inner gaps is sound, and after currying the slot is last at every gap. |
| 3. Prop. 4, "an identity in a gap leaves no trace" | **Not right as stated at inner gaps.** After contraction the type has an identity arrow in an inner slot, which the bare rule does not accept. Prop. 4 holds for labelled cells in the last gap (that is Claim 4.1), and at inner gaps under one extra convention (§3). Nothing else depends on it: (CEN) stays a rule. |
| Not in §3: Prop. 3, "Inv_g(θ) is a property" | **Needs one step written**: transfer from the last gap by currying. True. |

The derivation of §2 of the final reading (the lemma on inner gaps, (path) at every gap adds no strength) is right. I checked each of its three steps; the only care point is G2, which the spec now states (§8.1, "Two types over the same two cells").

## 1. Lemma 1 at k

The argument has three steps at k.

1. *m̂ of m ∘ (X, –, –, k) is m̂ ; k*/⟦D¹⟧.* This is naturality of currying in the curried block Y, which is the right row's cut (GB-cut_{r,1}), not β. β alone says e^r ∘ ⟪m̂, ⟦D¹⟧⟫ ≡ m. To compare two curryings one needs the cut, or β with uniqueness. The same holds at h: "α of the cut map is h ; α" first needs (h ; m)^ ≡ h ; m̂, again the cut (in the first block), and only then (SLOT-coh).
2. *(k*/⟦D¹⟧) ; λ₁ is λ ; k*.* By definition k*/⟦D¹⟧ is the currying of e^r ; k*, so β gives (k*/⟦D¹⟧, ⟦D¹⟧) ; e^r₁ ≡ e^r ; k* over the multimap type (Z′/⟦D¹⟧, ⟦D¹⟧ ▸ Z′₁). That is a ≡ with free ends, the second type of G2, which is the right one here. The slot action at η respects it by (ind). The two arrows obtained are then joined over the arrow type up to the comparisons of their ends, which are the faces of the same β. So "is" means joined, up to those boundary comparisons. Each side also needs (SLOT-coh) once, to move k*/⟦D¹⟧ and k* past ⟪–, η⟫.
3. *The Gray cell step.* (α ; h) ⊗ λ₁ against α ⊗ (h ; λ₁), with h := k*/⟦D¹⟧. Both are coherences over the pasting context (α, h, λ₁), with boundaries that differ by associators, so (coh) gives the comparison. Right.

So the lemma holds. The note should cite GB-cut_r at the first step and say once that the comparisons are up to boundary comparisons. Lemma M of §8.1 uses it only in this form.

## 2. `data` at a middle gap

§8.1 (line 57 today) states `data` for arrows in the last gap only, and gives inner gaps by the lemma. So there is no rule at a middle gap whose soundness needs checking. The lemma itself is sound:

- Currying the block R after gap g is an equivalence Map(L ⊗ D¹ ⊗ R, Z) ≃ Map(L ⊗ D¹, Z/R), natural in the D¹ input. So θ factors through D¹ → E¹ (E¹ the walking invertible arrow) iff θ̂ does.
- After currying R, the shape input is the last input. This holds at every gap g, since R is exactly the block after g. So the question "do the homs where the inverses live have the slot at one end" has the answer yes, at the right end.
- L ⊗ E¹ ⊗ R ≃ L ⊗ R because the Gray tensor preserves equivalences in each variable (by construction in the (∞, ω) models; in the strict folk model by Ara–Lucas, *The folk model category structure on strict ω-categories is monoidal*, 2020).

## 3. Proposition 4

**What goes wrong.** In Claim 4.1 a labelled z sits in the last gap. Contracting its group puts 1_x for z, a directed identity arrow in the last gap, which the bare rule accepts on last-slot paths. In Prop. 4, z sits in gap g. In A it occurs through slot actions such as f ∘ ⟪L, z, R⟫ with z in an inner slot. Those are terms only because z is labelled, through the clause "inv cells, in any slot". After contraction (by (ind) at d, then at c) z becomes |refl|_g, an identity arrow in the inner gap g. A₀ then contains f ∘ ⟪L, |refl|_g, R⟫:

- this is the action of an inner slot on a directed arrow, which the bare rule does not accept;
- read as an inv-form head, it is a head at a coherence (|refl|_g, or 1_x), not at a cell variable. That is the case of W(α) in Claim 4.1's "Why something is needed for all types", in its simplest form.

"An identity in a gap is an identity coherence that leaves no trace in the forest" is the missing statement. The forest of (SLOT-coh) as written in §8.1 (lines 83–84) collapses the classes of labelled cells, and says nothing about identity arrows in inner slots. Collapsing the class of z does not help, since after contraction z is no longer a variable.

Moving z to the last gap first does not help either. Prop. 3 gives z^{last} := |c|_{last}, but A mentions z in gap g. Writing z as U(θ̂) by the lemma on inner gaps gives e^r ∘ ⟪1, R⟫ after contraction, which is a non-last slot of e^r on an identity again.

**What does hold.**
1. Prop. 4 for types in which every labelled cell in an inner gap enters only through the last gap after currying. That is Claim 4.1 plus the lemma on inner gaps.
2. Prop. 4 at all gaps under the convention that an identity arrow in any gap, 1_x^g := x ∘ (…, !, …), is read as the node x in the forest. That is the identity part of option 2 of `kernel-without-marks-rules.md` §4, "the reading", restricted to `refl` and |refl|_g. Its soundness is the argument given there: in the free model on Π the spaces of cells are sets, so a degenerate arrow is an identity. The same argument covers |refl|_g at every gap, since |–|_g is (ind), which maps of models preserve.

**Consequence.** None for the kernel. (CEN) stays a rule (the pentagon case already forces that), and no note uses Prop. 4 to remove anything. The sentence in §0 item 2 of the note, "(CEN) … follows from the rest at every type where the clause for labelled entries does", should read "at every type where every labelled cell in an inner gap enters through a last-gap currying, and at every type under the identity reading". Alternatively, adopt the identity part of the reading as a convention of the forest; it is sound by the argument above.

## 4. Proposition 3

"Inv_g(θ) is a property, by the argument of chapter 3 for the last gap." Chapter 3's argument uses `data`, which is not stated at an inner gap. The transfer is one step. Inv_g(θ) is the fibre of |–|_g : (a ≡ b) → (a →_g b) over θ. Currying gives equivalences (a ≡ b) ≃ (â ≡ b̂) and (a →_g b) ≃ (â →_{last} b̂), by the right row's β and cut, and step 2 of the lemma on inner gaps says these commute with |–| up to ≡. So the fibre over θ is equivalent to the fibre over θ̂, which is a property by chapter 3. The note should say this. The statement is true.
