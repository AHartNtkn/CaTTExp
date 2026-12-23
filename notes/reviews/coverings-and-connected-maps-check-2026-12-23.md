# Check of coverings, and of connected and truncated maps

*2026-12-23, "Find unbiased rules for the kernel", at the coordinator's request (S106′). Read in full: `../wanted-rows-second-batch.md` §§2 and 3, against the present `spec/kernel-summary.md`, and every place in §5 of that note that cites §3. Argument level, by hand. p ; q is p first.*

## 0. Verdict

**All statements hold.** Proposition 3 is right for every X over a groupoid Y. Its proof is right in outline, and some steps had to be written out (§1), one of them a new lemma (T-3). Freudenthal takes only what §3 proves (§2). Proposition 2 is right, and has a shorter proof that covers every pointed groupoid X and does not need Theorem 4a (§3). The rules used are first, last and (eqv) for §3, and in addition descent at ≡ for §2. An arrow into a limit is built only when X is not a groupoid, which Freudenthal and coverings do not need. No (cells), no (img). The corrections are written into the note.

## 1. Section 3

**T-1. The truncation over Y needs its own datum.** The sheet gives `trunc n` for an object (§9), and a relative datum only for `grpd_k`. For a sort X over a groupoid Y use iterated diagonals: δ⁰ is X → Y, and δᵏ⁺¹ is the diagonal of δᵏ into the pullback with a cell of type ≡. X is *n-truncated over Y* if δⁿ⁺² is invertible. The datum is a section s : P → X of δⁿ⁺² : X → P with s ; δⁿ⁺² ≡ 1. For n ≥ −1 that is enough, since δⁿ⁺² has a retraction. For n = −2 one adds p ; s ≡ 1. P is a limit of X, so all targets are `lim` and the signature is first. For Y = ⊤ and a groupoid X this is §9, by the sentence on levels in §5.1a.

**T-2. The truncation has to be a groupoid.** ‖X‖ₙ over Y is the first *groupoid* that is n-truncated over Y, under X. The sort may carry `grpd_1`, because Y does. X itself can be any object.

**T-3. Why Π_y Z is an n-truncated groupoid.** Π_y is the last structure (W; k : W → Y; e : W ×_Y Y′ → Z; c : e ; z ≡ pr). Its source is linear, since every map to a groupoid is a fibration, and its other targets are over Γ. So it is legal, and maps V → Π_y Z over Y are maps V ×_Y Y′ → Z over Y′, for every V over Y.
- *Truncated.* Π_y preserves limits, so diagonals, and it preserves equivalences. So δⁿ⁺² of Π_y Z is Π_y of δⁿ⁺² of Z, and is invertible.
- *A groupoid.* The note's reason, "cells into Π_y Z are cells into Z with a source pulled back", is not enough: an arrow of Π_y Z is a map out of (W ⊗ I) ×_Y Y′, which has to be compared with (W ×_Y Y′) ⊗ I. The missing argument is Lemma 2a, now in the note. It uses the connection cell of I, and one arrow into a pullback. *If X is a groupoid* it is not needed: take the core of Π_y Z, which has the same maps from groupoids. The core preserves limits, so it is n-truncated over Y too. This covers Freudenthal and coverings.

With these, the proof of Proposition 3 goes through as written: y* preserves diagonals as well, so y*‖X‖ₙ is n-truncated over Y′, and both objects have the same maps to every Z.

**T-4. X → T := ‖X‖ₙ is n-connected.** The proof uses two facts without saying so.
- *A composite of n-truncated maps is n-truncated.* Let Z be so over T, and T over Y. The diagonal of Z over Y is Z → Z ×_T Z → Z ×_Y Z. The first map is the diagonal of Z over T, and the second is a pullback of the diagonal of T over Y. So the claim at n follows from the claim at n − 1, and at n = −2 it is that equivalences compose. ✓
- *Uniqueness over T.* The extension r : T → Z has r ; q ≡ 1, by a cell that restricts to the given one on X. Two such r, r′ are joined by a cell over Y that extends the given one on X. Its image in T is a cell 1 ≡ 1 that is trivial on X, so it is trivial. ✓ So T is the first object as claimed.

**T-5. Uniqueness of the factorisation.** "By the same universal property" is short. Let g : X → T′ be n-connected and T′ n-truncated over Y. For W n-truncated over Y, maps X → W over Y are maps X → T′ ×_Y W over T′. That object is n-truncated over T′, so these are its sections over T′, that is, maps T′ → W over Y. So T′ has the universal property of ‖X‖ₙ. ✓ The same argument with Y = ⊤ shows that **an n-connected map induces an equivalence on ‖–‖ₘ for every m ≤ n**, since an m-truncated object is n-truncated.

**T-6. The last sentence of §3 is not proved.** It says that for a fibration y over any Y, (F⁺) gives Π_y as well. Π_y exists, but the argument T-3 is about paths of type ≡. Over a base that is not a groupoid, `trunc n` speaks of directed cells. No note uses the sentence, so it now claims only that Π_y exists.

## 2. What Freudenthal takes from §3

| Place | What is used | Finding |
|---|---|---|
| Lemma 6, step 1; Corollary 5a | the fibre of a truncation over a base is the truncated fibre | Proposition 3 ✓ |
| Theorem 7, steps 2 and 6 | code is a truncation over P_N and P_S. If its fibres are ⊤, then mer is 2n-connected | Proposition 3, and the definition ✓ |
| Corollary 8 | a 2n-connected map is an equivalence on ‖–‖₂ₙ | T-5 ✓ |
| §5.1a, on Corollary 8 | the fibres of an m-connected map are m-connected | Proposition 3 ✓ |
| §5.1a, on coverings | a pullback of a 1-connected map is 1-connected, and so an equivalence on ‖–‖₀ | Proposition 3 and T-5 ✓. No longer needed, by §3 below |

All bases there are groupoids: P_N, P_S, ΣX, ΩΣX, and products of these. n ≥ −1 throughout, so the special case n = −2 does not occur except as "equivalence".

## 3. Section 2

**C-1. The order of composition.** The note writes g · e₀ and G/H and does not fix sides. With p ; q, transport acts on the right: e · (p ; q) = (e · p) · q. The family (x₀ ≡ x) must be divided by H on the side of x₀: p ~ p′ iff p ; p′⁻¹ is in H. Then e₀ · p depends only on the class, and the stabiliser of the class of refl is H itself. On the other side the quotient is not defined over X.

**C-2. The quotient over X.** `descent-and-what-it-gives.md` §4.10 is stated for one object A. Here A := (x₀ ≡ x) is a family over X, and R is monic in A ×_X A, not in A × A. Its proof works with X as a parameter. Every sort is taken over X, and every glued base is a pushout of total objects, which are groupoids. The step to look at is Lemma 1, which gives paths q a ≡ y in the total object Q, also those that move in X. The object of pairs (a over x′, path q a ≡ y over x′ ≡ x) contracts to the pairs with x′ = x, so it is Σₐ T_∞(a, y) as wanted. ✓

**C-3. A shorter proof, for every pointed groupoid X.** Put π₁ := ‖x₀ ≡ x₀‖₀, and let A be the family (x₀ ≡ x).
- *From a covering (E, e₀).* The map p ↦ e₀ · p from the loops to the fibre of E, a set, factors through π₁. So H := {α | e₀ · α ≡ e₀} is a subgroup of π₁.
- *From a subgroup H.* R(p, p′) := (|p ; p′⁻¹| is in H) is monic in A ×_X A and an equivalence relation, because H is a subgroup. Let E_H be its effective quotient over X. §4.10 needs that A is a groupoid and R monic, and not that A is a set. The fibres are sets. The total object of A is contractible and A → E_H is surjective, so E_H is connected. By effectiveness the stabiliser of |refl| is H.
- *Back.* For (E, e₀) connected with subgroup H, the map A → E, p ↦ e₀ · p, respects R and gives E_H → E over X. It is monic: e₀ · p ≡ e₀ · p′ iff p ; p′⁻¹ fixes e₀. It is surjective: its image contains e₀, and E is connected. So it is an equivalence.
- *Order.* A pointed map E → E′ over X is unique, since the locus where two agree contains e₀, and it exists iff H ⊂ H′. ∎

So the step "this extends over X because X is connected", the reference to §1, and the passage from X to ‖X‖₁ are not needed. X need not be connected either: a connected covering lies over the component of x₀.

*Example.* X = S¹, H = nℤ: the fibre is ℤ/n ✓.

## 4. Items

| Item | Owner |
|---|---|
| T-1 to T-6 and C-1 to C-3 | written into the note with this review |
| The relative datum of T-1 on the sheet, in the list of abbreviations (§6) | written in with this review. It is ordinary entries and not a new rule |
| Is Proposition 3 true for Z that are not groupoids, with `trunc n` in the sense of directed cells? Nothing needs it | recorded only |
