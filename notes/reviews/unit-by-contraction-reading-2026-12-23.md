# Reading: (unit) by contraction (`morphisms-by-contraction.md` §9, sheet §6, PR 3526)

*2026-12-23, "Settle the kernel mark judgment", at the coordinator's request. Read: §9 of the note, and (unit), (unit-β) on the sheet (§6, *The rule* and *Inputs beside the carrier*), against the old (unit) (`git show ace1cb4a:spec/kernel-summary.md`, and the sheet before PR 3526). Asked: strength in both directions against the old (unit), at the carrier and at every other entry; whether (unit-β) says the right thing; whether each use still works. The uses checked are the uniqueness of [τ], the determination lemma, S79's transport, composition in §8 and the descent notes. Decidability is checked elsewhere. Argument level.*

## Verdict

**Right.** The new (unit) with (unit-β) has the strength of the old (unit) **together with what the old (nat) gave at c := [–]**: the uniqueness of morphisms at every entry and every level (Lemma U). It is strictly stronger than the old (unit) read alone, which spoke only of carriers. That is the defect it repairs, and it is what the old system derived anyway. (unit-β) says the right thing. Every use goes through, mostly by item 2 of §9. Three precisions follow, none of which changes the rule.

| Question | Answer |
|---|---|
| New ⟹ old, at the carrier | **yes.** [υ ; f] ≡ f, [f ; υ] ≡ f and [υ] ≡ 1_υ are item 2 at the carrier. Take h := 1_υ, or h := the multimap f with κ := refl under *Inputs beside the carrier* |
| New ⟹ old, at the other entries | **yes, and more than the old rule said.** The old (unit) had no clause at an entry e: its cell there was a cell between morphisms that had to be defined first (the defect, `kernel-summary-newcomer-reading` §2). Item 2 gives [τ]_e⦃h⦄ ≡ h_e. Item 3 shows that this fits any definition of a cell between morphisms by recursion on Δ |
| Old ⟹ new | **yes, from the old system, not from the old (unit) alone.** The "Back" paragraph contracts a cell k : [τ] ≡ h of morphisms entry by entry, by (coh′). In the old system k comes from Lemma U (`ad-hoc-primitives.md` §2.3), which uses (nat) at c := [–], (unit), nat_d(h) ≡ h_d, and the definition of cells between morphisms. (unit-β) needs k([τ]) ≡ refl. Lemma U gives this, since any two cells with the same ends are joined. So the new rule is the old (unit) + (nat)-at-[–] + Lemma U, packaged as one contraction (U-1 below) |
| Is "no condition on C" right? | **yes.** τ is fixed in Γ, so all the variation is in h, and the space of h is contractible. This is the situation of (coh′), not of (nat). With (nat), τ varies and the identity is only initial, so C must be covariant. Here [τ] is a point of a contractible space, so any C is transported |
| Does (unit-β) say the right thing? | **yes.** p⦃[τ]⦄ ≡ p is a cell of type ≡, as (coh-β) is. It decides the loop of item 4. Without it, C := (b ≡ b) on the circle gives an undecided closed loop, as the note says. (unit-β) is also what makes the "Back" direction exact: the transport along k([τ]) ≡ refl is trivial by (coh-β) |

## Precisions

**U-1. Say against what the strength is measured.** §9's "Strength" says that the rule says the morphisms form a contractible space "and no more". That is right. But compared with the old sheet, part of the content used to be the old (nat) at c := [–] together with Lemma U. The sheet's §11 *Uniqueness* bullet already derives uniqueness from (unit). One sentence in §9 should say that the old route, (nat) at [–] with (unit) and Lemma U, is superseded. That way no reader of `ad-hoc-primitives.md` §2.3 looks for the old derivation.

**U-2. Item 3 moves ⟨–⟩ along a cell of morphisms.** tr(h) is [τ]_e moved along the k_d(h) for d before e. The type of [τ]_e contains (S⃗(1) ; σ_e)⟨[τ]⟩, a contraction term at the morphism [τ]. Moving it to the type of h_e moves ⟨[τ]⟩ to ⟨h⟩ along k. That is the second tool of §8 (p⟨f′⟩ ≡ mv_ℓ(p⟨f⟩), by (coh′)). It holds, and item 3 can cite it.

**U-3. Arrows into a limit and cells into a structure are now derived.** The old sheet had a (unit) clause at arrows into a limit, [λ ; p, mv(λ ; υ_r)] ≡ λ. The descent notes used it: (lax-sq) in `descent-comparison-form.md`, Lemma 2 step 1 of `universal-from-descent.md`, and `fibrations-from-cells.md` Proposition 1. On the sheet it is now §11, derived from (tensor) and the two input cases. Its (unit) half is item 2 for the curried single-carrier structure, through §7's currying, which has been read elsewhere. So these uses rest on item 2 at the carrier, at the curried form. Nothing there needs more.

## The uses

| Use | Still works? | Why |
|---|---|---|
| **Uniqueness of [τ]** (sheet §11; Lemma U) | yes, directly | Item 2 joins [τ] and any h at every entry, and item 7 does the same at every level. Lemma U's proof is no longer needed (U-1) |
| **The determination lemmas** | yes | (nat)'s determination (sheet §11) does not use (unit). (unit)'s own determination is item 1. Where (nat)'s consequences use (unit), they use item 2 at h := 1. This is "the old T(h) is joined to 1⟨h⟩", where at 1_σ the lift of the structure moved along 1 is [υ′] ≡ 1. The same holds in the witness θ_T of `canonicity-algorithm.md` §7.7 |
| **S79's transport** (`structure-writings-agree.md`) | yes | Step 2 there needs b ; a ≡ [υ] ≡ 1. b ; a is a morphism υ → υ, so item 2 at τ := υ joins it to [υ], and item 2 at h := 1_υ joins [υ] to 1. Step 4, "the type of structure morphisms υ → υ″ is contractible", is item 7. The transport of line 75 ("at e = refl both are ≡ to the identity, by (unit) and comp") is item 2 at h := 1 |
| **Composition, §8** | yes | "Change of structure" is item 2 at h := [σ] ; g, a morphism υ → τ by §8 (a). §8 also cites Lemma U for cells between morphisms. Those cells are now item 2, and the moves along them are §8's second tool, which uses (coh′) and not (unit). §8 needs no change except that citation (made with this reading) |
| **The descent notes** | yes | (lift) and (unit) at last structures with a source N ×_P X are item 2 at the carrier. Examples are (universal) from last structures (`descent-is-effectivity.md` §2) and the maps L → Q of Fib (`fibrations-by-lifts.md`, "compared with 1 by (unit)"). Uses at arrows into a limit are U-3. "Every A → ⊤ is a fibration" uses (unit) for the empty last signature, which is item 2 with τ a structure on [⟦D¹⟧, ⊤] |
| **Inputs beside the carrier** | yes | [f|_{Dᵏ}] ≡ f and [f ; υ] ≡ f are item 2 at κ := refl, as the sheet says |

## Owners

| Item | Owner |
|---|---|
| U-1: one sentence in §9 that Lemma U's route is superseded (the sheet already cites (unit)) | "Make the kernel uniform in CaTT style", through the coordinator |
| U-2: item 3 cites §8's second tool | the same |
| §8's citation of Lemma U replaced by §9 item 2 | done with this reading |
