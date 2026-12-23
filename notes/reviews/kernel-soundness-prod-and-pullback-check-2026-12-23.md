# Check: Theorem S rows for (prod) at general n, and for sources N ×_P X (2026-12-23)

*Thread "Review the conservativity reduction proof", at the coordinator's request. It reads two rows of `kernel-soundness.md` S.2 (PR 3231, by "Prove the whole kernel sound"), the rows that S.4 marks as needing a reader.*

## Verdict

- **(prod) at general n: right.** The induction as written skips one step, and the proof below goes in an order that avoids it. Inputs: Campion's n = 2 for an arbitrary pair, cartesian closure, and the detection of invertible cells of the **cartesian** exponent [A, Z] (the right adjoint of A × –) at objects. Only the cartesian exponent is used. In a lax hom, detection at objects is false: the endo-cell γ of ΣM has identity components and is not invertible (`kernel-combination-attack.md` §9, R-2).
- **N ×_P X: right, at citation level.** Loubaton's Thm 3.2.3.15 applies. Two points have to be written in: the passage from marked to unmarked slices, and the identification of the kernel's Fib⁺ with Loubaton's left cartesian fibrations over P♯, which are classified trivially. The variance v = − goes through the total dual.

## 1. (prod) at general n

**The row's argument.** It says: "A₁ ⊗ – is cocontinuous, so localising at the cuts inside A₂, …, Aₙ first gives A₁ ⊗ P(A₂, …, Aₙ)." Cocontinuity gives A₁ ⊗ B[W⁻¹] ≃ (A₁ ⊗ B)[(A₁ ⊗ W)⁻¹], where A₁ ⊗ W is the class of maps A₁ ⊗ Dᵏ → A₁ ⊗ Jᵏ. Inverting those maps inverts the cells a ⊗ w for every **cell** a of A₁, not only for objects. Those cells have to be shown to be cut mixed cells, or to be inverted by them. By the spec's definition (ch. 8 §8.1, kernel-summary §4), a cut mixed cell is the image of u_p ⊗ u_q along maps Dᵖ → ⊗P and D^q → ⊗Q. a ⊗ w is not obviously of that form. The row does not address this. The conclusion is still right, by the order below.

**Proof.** Let T := A₁ ⊗ … ⊗ Aₙ, C_k the mixed cells of the cut after k, and C := ∪_k C_k. P(A₁, …, Aₙ) is T[C⁻¹]. Show that a map g : T → Z inverts C iff it factors through A₁ × … × Aₙ, by induction on n. Write B := A₂ ⊗ … ⊗ Aₙ and Π := A₂ × … × Aₙ, with B → Π the localisation at the internal cuts W (induction hypothesis).
- *(⇐)* A cell of C_k goes in A₁ × … × Aₙ = (A₁ × … × A_k) × (A_{k+1} × … × Aₙ) to the image of u_p ⊗ u_q under Dᵖ ⊗ D^q → Dᵖ × D^q, followed by a map of products. Campion's n = 2 at (Dᵖ, D^q) makes that image invertible.
- *(⇒)* g inverts C₁, so by Campion's n = 2 at the pair (A₁, B), for an arbitrary second factor, g factors uniquely through A₁ × B. Then A₁ × – is cocontinuous (cartesian closure), so A₁ × Π = (A₁ × B)[(A₁ × W)⁻¹]. A map out of A₁ × B inverts A₁ × W iff its transpose B → [A₁, Z] inverts W. A cell of the cartesian exponent [A₁, Z] is invertible iff its component at each object x of A₁ is. The component at x of the image of w ∈ W is g(x ⊗ w). Here x ⊗ w is the image of a cut mixed cell under x ⊗ – : B → T, so it is a cut mixed cell of T with its left block enlarged by A₁. So g inverts it. ∎

*Inputs to name in the row.*
- Campion's theorem for an arbitrary pair (A, B), not only shapes.
- Cartesian closure of C.
- A cell of [A, Z] (cartesian) is invertible iff its components at objects are. This is used only for the cartesian exponent, in the step (⇒) above, where the transpose of a map out of A₁ × B lands in [A₁, Z]. It fails for the lax hom (ΣM's γ, R-2 of `kernel-combination-attack.md` §9). This is standard for strong transformations, and it should be cited or derived from [colim Dⁱ, Z] = lim [Dⁱ, Z].

*In D.* Q is compatible with ⊗ (Q0′, `reviews/kernel-soundness-61-check-2026-12-23.md` §3) and with × (Q0), and localisations in D are Q of those in C. So the row transfers.

*n = 1* is derivable, as the sheet says. *n = 0* is (A1).

## 2. Sources N ×_P X: Loubaton Thm 3.2.3.15

**The theorem** (arXiv:2406.05425, p. 155): *Let p : A → B be a classified left cartesian fibration. The functor p* : (∞,ω)-cat^m/B → (∞,ω)-cat^m/A preserves colimits.* "Classified" (Def. 3.2.3.14) means that p is a pullback of a left cartesian fibration over B♯, where B♯ is B with all cells marked. The statement is about **marked** slices.

**What the row needs:** N ×_P – : C/P → C/N preserves colimits, for the kernel's fibration N → P, unmarked, of either variance. Colimits of structures are computed on carriers, and slice colimits on totals.

**The hypotheses are met, with two steps to write in.**
1. *Marked to unmarked.* The underlying functor U : (∞,ω)-cat^m → (∞,ω)-cat has both adjoints, (–)♭ on the left and (–)♯ on the right. So it preserves limits and colimits. For Y → P in C, Y♭ → P♯ corresponds to Y → U(P♯) = P. Then U(N^m ×_{P♯} Y♭) = N ×_P Y, since U preserves pullbacks. Y ↦ Y♭ is a left adjoint, so it preserves slice colimits. Hence N ×_P – = U ∘ p* ∘ (–)♭ preserves colimits.
2. *The kernel's Fib⁺ are left cartesian over P♯.* Mark N by its cocartesian cells, those of α·ρ. Then N^m → P♯ is a left cartesian fibration, by the hom-wise characterisation, Loubaton Cor. 3.2.2.26 against Gepner–Heine Prop. 3.2.12 (the identification of `kernel-soundness.md` §61.1). Over P♯ it is classified trivially, by the identity square. The direction matches: Loubaton's left fibrations lift against X ⊗ {0} → X ⊗ [1]♯ (Def. 3.2.1.1), with X on the left. That is the kernel's covariant transport, with the parameter on the left (§7, orientation).
3. *The variance v = −.* The kernel defines Fib⁻(P) as the total dual of Fib⁺(P°) (S.3). The total dual is an automorphism of C that preserves pullbacks and colimits, so N ×_P – at v = − is D ∘ (DN ×_{DP} –) ∘ D, and it preserves colimits. Loubaton states the right-handed case too: Prop. 3.2.5.9, "classified right cartesian fibrations are smooth", is proved from Thm 3.2.3.15. But the duality route needs no second citation.
4. *N → P with P a groupoid.* The sheet says every map to a groupoid is a fibration. Over a groupoid P, P = P♯, since every cell is invertible and the saturated marking is maximal. So the step is the same, given that the map is left cartesian, which is the sheet's claim.
5. *N → ⊤* is cartesian closure, as the row says.

*In D.* Pullback in D is pullback in C, and colimits in D are Q of those in C. N ×_P Q(–) ≃ Q(N ×_P –) is DESC-univ in D (`kernel-soundness.md` §22), which is argued there.

**What to write into the row.** Items 1 and 2: "classified" holds trivially over P♯, and the passage to unmarked slices goes by (–)♭ and U. That replaces the "to pin" of S.4's last block.
