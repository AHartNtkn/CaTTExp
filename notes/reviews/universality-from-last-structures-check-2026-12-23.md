# Check: `universality-from-last-structures.md` ((universal) at ≡ from last structures)

*2026-12-23, "Extend classifiers and fibration colimits", at the coordinator's request. Step 3 first, then circularity.*

## Verdict

**Right, and not circular.** (universal) at ≡, at both variances, follows from the last structure Π_Z with an entry of source N ×_P X. Step 3 needs to be written with the corrected definition of a cell of cones (S-1). The same proof is in `equivalences-without-directed-descent.md` (Proposition at line 56), which should be cited.

## Step 3: "moving e along c is t" ✓, written out (S-1)

By the corrected definition (`fibrations-from-cells.md` §1, now in the sheet), the e-component of a cell of type ≡ between maps A → Π_Z is not "z_B moved along c". It is the value of e at the apex: a map

    E ×_S (A ⊗ J) → Z,      over the cell c : A ⊗ J → S,

where J is the shape of a cell of type ≡, with the given ends. To read this as z_B|_A ≡ z_C ∘ t you need three facts, and none of them is descent:
1. **A ⊗ J ≃ A**, by the projection. ⊗ preserves the equivalence J ≃ ⊤.
2. **A fibration E′ over A ⊗ J is pulled back from its end:** E′ ≅ pr*(E′|₀). Let H : s ∘ pr ⇒ 1 be the invertible cell of maps A ⊗ J → A ⊗ J. Transport E′ along it. This is j at the point given by H, so it uses Inv(P) as the whole map. Transport along an invertible cell is invertible, by Lemma 1 and Lemma 2 of `fibrations-from-cells.md`.
3. **The identification at the other end is t.** Restrict the transport along H to the end 1. It is the transport of E along c, and the coherence for cells in step 4 comes from Lemma 2 (transports compose).

So maps E ×_S (A ⊗ J) → Z with the given ends are maps E_A ⊗ J → Z, that is, cells of type ≡ from z_B|_A to z_C ∘ t. ✓ Write this into step 3 in place of "moved along c".

Steps 4 and 5 ✓. The correspondence is natural in Z, at every parameter and for cells of type ≡. So in step 5 the two endomaps are joined as maps, not merely equal on points.

## Circularity: none

**Behind the entry N ×_P X there are three things, and none of them uses (universal) at ≡.**
- *Its rule in the kernel.* With the corrected definition, (lift) and (unit) at an entry of source N ×_P X are the instance at the apex, which is the k = 0 rule. So they add no internal proof obligation (`canonicity-new-kernel-assembled.md` line 1036).
- *Its soundness in Cat_ω.* N ×_P – preserves colimits, by Loubaton Thm 3.2.3.15 (`kernel-soundness.md` §6 row and line 176). This is external, so it is no circle.
- *Its canonicity row in the gluing* (`canonicity-new-kernel-assembled.md` §10.4 and line 104). The glued last structure is built in the fibre over the fixed syntactic part G(U_syn), by presentability.
  - Only the C-part varies there, so the colimits that N ×_P – has to preserve are colimits in C, and Loubaton covers those.
  - No syntactic colimit is pulled back, so the syntactic (universal) at ≡ is not used.
  - This is the place where a circle could have been. I checked it: there is none.
- *Its display in the checker* (P7, `decidability-new-kernel.md`). It shows the fibration datum of N → P and nothing about colimits.

**One condition.** The proof uses the ℓ-form of Fib(X) for E → S: transport along cells of maps into S at points other than t = 1. So j must be Inv of the whole map, as the sheet now states it.

## Judgment by standard 14 ✓

- (universal) at ≡ follows from a rule that is on the sheet for its own results: Cl, algebras of a monad, M-sets, and the marked cocones. So it should go.
- §3's warning is right. Restricting the source N ×_P X to P = ⊤, or to groupoid P, would bring (universal) at ≡ back.
- §2 is right that the argument does not reach →. At S = A ⊗ I the apex value is a map out of E ×_S (A ⊗ I), which is E itself, so the argument says nothing new there.

## Items

| Item | Owner |
|---|---|
| S-1 into step 3; cite `equivalences-without-directed-descent.md` | the author ("Ask researchers for the smallest kernel") |
| Drop (universal) at ≡ from the sheet's §7, keeping the cartesian image covered by the variance remark | "Make the kernel uniform in CaTT style" |
