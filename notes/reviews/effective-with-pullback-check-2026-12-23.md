# Check of `descent-is-effectivity.md` §§7, 8

*2026-12-23, "Check the strict inner interchange proof", at the coordinator's request. Argument level. §§1–6 are in `descent-is-effectivity-check-2026-12-23.md`.*

## Verdict

- **§7 holds.** (effective)ᴾ, with the pullback cylinder and no inverted squares, is equivalent to the present form. It uses only pullbacks and pseudo pushouts, which are on the sheet.
- **§8: the conclusion holds in both directions.** ≡ does not follow from →: the gaunt model works, for A of any dimension, and no reflection is needed. → does not follow from ≡: the model cited is not a model of the present sheet, and has to be replaced. Two others do the job (§3).

## 1. §7, the rule with the pullback

*What it uses.* (A ⊗ I) ×_A E₀ is a limit. The end 1 is the map e ↦ (p e, 1, e). P(h) is a pseudo pushout along it and h. The map to S agrees on E₀ because h is over A. The projection A ⊗ I → A is a term already. ✓ Nothing new is needed.

*Proposition 9, step by step.*
1. ✓ E ≃ P(t) is Proposition 2, which uses no descent. In E the point (a, i, e) is the lift of e along (a, 0) → (a, i). So a map of fibrations is fixed on the cylinder by h₀, and at i = 1 this is joined to h₁ ∘ t by σ. Conversely the formula gives a map Φ(h₀, h₁, σ).
   For "Φ preserves lifts" I went through `descent-comparison-form.md` §3 with P for L:
   - its Lemma 4: P(η) ⊔_{T E₀} E₁ = (A ⊗ I) ×_A E₀ ⊔_{E₀} T E₀ ⊔_{T E₀} E₁ = P(h). ✓
   - its Lemma 5: it uses (x, 0) ↓ S as the glue of its transport, which is Proposition 2 here. ✓
   - Lemma 4 of this note: P(1) is (A ⊗ I) ×_A F₀ by definition, so this step is even shorter. ✓
   - §3.3 with the replacement in §4: L does not occur. At the generating arrow Φ sends the lift e → t(e) to the lift of h₀(e) followed by σ. ✓
2. ✓ `universal-from-descent.md` uses only that glued families exist, with their ends, transports and maps.
3. ✓ And L(h) ≃ P(h) can be read off directly: apply step 2 to E := P(h), whose transport is h.

*The conversion of the clauses.* "The arrows (a, 0, e) → h(e) are lifts" is the third clause of the present form, that tr_c ⇒ h is invertible. ✓ So the rule keeps three clauses: a fibration, the ends, the transport.

*Standard 14.* The rule loses a clause and a construction and gives the same results. I agree that it is the better statement.

## 2. §8, ≡ does not follow from →

**What gaunt means here.** Cat_ω is the (∞, ω)-setting, where every invertible cell is already an identity up to a path. So "gaunt" has to say that the *spaces* of cells are sets: X is gaunt iff Map(⟦Dᵏ⟧, X) is a set for all k. As the disks generate under colimits, this is the same as: **X is a 0-truncated object of Cat_ω**. This gives the closure properties at once.
- *Limits, residuals, [I, X], Π(E, Z).* Maps into them are maps into gaunt objects from another source, so they form sets. ✓
- *First structures* are initial among the gaunt ones. They exist, since the gaunt objects are presentable. ⊗ is reflected, and this is compatible with ⊗ because residuals of gaunt objects are gaunt. ✓
- *(lift) at arrows, (eqv), (cells), Fib* are statements about maps into limits. They hold as in Cat_ω. *(prod):* A × B is gaunt. ✓
- *(img):* Core(L) is a set. The full image is a full subobject of a gaunt object, so it is gaunt, and it is the one of Cat_ω. ✓

**(effective) at → for A of any dimension.** An object X is gaunt iff Core(X) is a set and Hom(x, y) is gaunt for all objects x, y. So test homs.
1. *A ⊗ I.* Its core is Core(A) ⊔ Core(A). Its homs are those of A within an end, ∅ from the end 1 to the end 0, and from (x, 0) to (y, 1) the object (x ↓ A) ×_A (A ↓ y), by Lemma 1 of `universal-from-descent.md`. This is a limit of gaunt objects, with the lax cells of A in it, so its gauntness does not depend on the dimension of A. ✓ So the reflected A ⊗ I is the one of Cat_ω.
2. *(A ⊗ I) ×_A E₀* is a limit. ✓
3. *P(h).* In Cat_ω it is a cocartesian fibration with ends E₀, E₁ and transport h. Its core is Core(E₀) ⊔ Core(E₁). From e to y the hom is the object of (u : p e → z, k : h(u_! e) → y), which is the pullback of E₁ ↓ y along pe ↓ A → E₁. ✓ Gaunt. So the pseudo pushout of Cat_ω is gaunt, and it is the pseudo pushout of the model.
4. The clauses of the rule are Inv of maps between limits of these, so they hold as in Cat_ω. ∎

**(effective) at ≡ fails.** S is the circle, which is ⊤ in the model. Glue ℤ to itself by the successor. The glued object is the set of orbits, ⊤, and its restriction to the point is ⊤ and not ℤ. ✓

## 3. §8, → does not follow from ≡

*The model cited,* Cat_ω with × for ⊗, was refuted earlier today: (cells) fails there, since all the disks built with ⊗ from dimension 1 on are I (`cells-of-structures.md` §2). I corrected the sentences that cite it, here in §§2, 8 and in `descent-comparison-form.md` §4a.

*Two that work.*
- **(∞,1)-categories with × for ⊗.** This is the model of `reviews/cells-of-structures-design-check-2026-12-23.md` §2, where all other rules are checked, (cells) and (lift) at arrows included. (effective) at ≡ holds, since Fun(–, Cat) sends colimits to limits. (effective) at → fails by the example of `descent-comparison-form.md` §4a, whose objects are categories: A = I and a map h that does not preserve lifts.
- **∞-groupoids.** Here I = ⊤, ⊗ is ×, and arrows are the cells of type ≡. All rules but this one hold, with effectivity at ≡ the descent of the ∞-topos of spaces. (effective) at → says that E₀ → E₁ is an equivalence for every h, since S is A and P(h) is E₁. It fails for ∅ → ⊤.

The second model says what the rule is for: without it nothing on the sheet says that an arrow 0 → 1 is not invertible.

So the two instances are independent of each other, each over all the other rules.

## 4. Items

| Item | Owner |
|---|---|
| State the model of §8 as "0-truncated objects", and take over §§2, 3 | the author, "Verify the repaired inner interchange proof" |
| The sheet with (effective)ᴾ | "Make the kernel uniform in CaTT style" |
