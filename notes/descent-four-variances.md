# Descent in the four variances of fibration

*2026-12-23, "Settle the kernel mark judgment", item G of S125 (`wanted-results-literature-compared.md` §6, rows D7 and J10). Argument level, unread.*

## 0. Answer

| Question | Answer |
|---|---|
| What are the four variances in the kernel's terms? | Two independent choices. **v**: cocartesian or cartesian (Fib^+ or Fib^−), which side of the arrow the lift is on. **w**: which side of ⊗ the comma's cylinder is on. The kernel's comma T E := E ×_X [⟦D¹⟧, X] uses the cylinder – ⊗ ⟦D¹⟧ (w = ◁). The mirror comma uses ⟦D¹⟧ ⊗ – (w = ▷). Over a 2-category with (∞,1)-categories as fibres, w = ◁ gives the families covariant in 2-cells and w = ▷ those contravariant in 2-cells (§1) |
| Which does the kernel have? | Both v at w = ◁: Fib^+ and Fib^−, descent assumed for Fib^+ and derived for Fib^− (`descent-is-effectivity.md` §5). The two missing ones of D7 are **both v at w = ▷** |
| Can their descent be derived from (effective) as it stands? | **Not by any known route.** Every internal construction (Π(–, Z), D, base change, the classifier, gluing) keeps w. Only the mirror M changes w, and M is not a symmetry of the kernel, because (effective) is its one one-sided rule (§2) |
| Is it one question or two? | **One.** At w = ▷ the two signs are related as they are at w = ◁: the mirror of §5 of `descent-is-effectivity.md` gives the cartesian one from the cocartesian one. So the question is (effective) at w = ▷ alone. It is the mirror question of `kernel-soundness.md` S.3 and the L = ⊤ case of `descent-in-any-gap.md` |
| A separating model? | **None found.** The standard model satisfies both sides. A separating model has to satisfy every rule of the kernel and break mirror descent, so it is not mirror-symmetric. §4 says what it would have to look like |
| Can (effective) be stated once with every variance a case? | **Yes:** (effective_w) for w ∈ {◁, ▷}, the cylinder on the comma's side. That is one rule schema, like the sign v in (universal). It is closed under D and under M, so the kernel becomes closed under all four dualities. Every variance is a case: v by §5, w by the schema (§3) |
| Recommendation | State (effective) for both w. By standard 14 the addition has to give wanted results: it gives D7 and J10 in all four variances, and it removes the only asymmetry of the kernel. It is not a rule per variance: v stays derived. The decision belongs to "Make the kernel uniform in CaTT style" (§5) |

## 1. The four variances

**The two choices.** A family over X is (E, p) with lifts, and two things are chosen in its definition (kernel sheet §7).
- **v, the side of the arrow.** Fib^+ lifts an arrow f out of p(e) to an arrow out of e. Fib^− lifts an arrow into p(e) to an arrow into e. Fib^− uses X ↓ p in place of E ×_X [⟦D¹⟧, X], and all its cells are reversed. It is the D-image of Fib^+ (`kernel-duality.md` §2.3).
- **w, the side of ⊗.** The cotensor [⟦D¹⟧, X] is right adjoint to – ⊗ ⟦D¹⟧. A cell between maps T → E is a map T ⊗ ⟦D¹⟧ → E, in the last gap, and the cocartesian condition L(v) → R(a) is said with such cells. Write w = ◁ for this choice. The *mirror* choice w = ▷ uses ⟦D¹⟧ ⊗ – throughout: the cotensor right adjoint to ⟦D¹⟧ ⊗ –, and cells D¹ ⊗ T → E in the first gap. Both are definitions in the kernel's language, since the residuals A\– and –/A both exist (`kernel-soundness.md` S.3).

**The dictionary with [GHL-fib].** Read the variances by the free families, whose fibres are homs.
- x ↓ B → B (w = ◁, v = +), fibre Hom(x, c) over c. It is covariant in arrows, and in 2-cells: a 2-cell α : f ⇒ g gives f ∘ – ⇒ g ∘ –.
- B ↓ x → B (w = ◁, v = −), fibre Hom(c, x). Contravariant in arrows, covariant in 2-cells: – ∘ f ⇒ – ∘ g.

So at w = ◁ both signs are covariant in 2-cells. These are the functors B → Cat and B^op → Cat of [GHL-fib] Thm 1. The mirror M (the duality co at dimension 2, which keeps arrows, reverses 2-cells and reverses the order of ⊗) sends a family at w = ◁ over B^co to a family at w = ▷ over B. So at w = ▷ the families are B^co → Cat and B^coop → Cat: **the two missing variances of D7 are exactly w = ▷.**

**Over a 1-dimensional base the choice of w is invisible.** If X has only invertible cells above dimension 1, lax and oplax squares into X are the same, so the two cotensors of X agree. A family over the point or over ⟦D¹⟧ is the same thing at both w: over ⟦D¹⟧ the total space is ⟦D¹⟧ × E₀ ⊔_{E₀} E₁ either way, because the naturality squares of lifts are invertible. The difference first appears over a base with a 2-cell, and among the bases of descent that is the cylinder A ⊗ ⟦D¹⟧ on an A with an arrow, first the square ⟦D¹⟧ ⊗ ⟦D¹⟧.

**A correction to `kernel-soundness.md` S.3, item 1.** It counts the variances by the automorphisms of Cat_ω, with A ↦ A^op and A ↦ A^co among them, and concludes that the mirror gives "no new variance". But op and co reverse ⊗, so they exchange lax and oplax transformations. Write [A, B]_◁ and [A, B]_▷ for the two function objects, with maps X → [A, B]_◁ the maps X ⊗ A → B, and maps X → [A, B]_▷ the maps A ⊗ X → B. Then

    maps X → [A, B]_▷  =  maps A ⊗ X → B  =  maps X^op ⊗ A^op → B^op  =  maps X → ([A^op, B^op]_◁)^op.

So op is an equivalence from Cat_ω with oplax cells to Cat_ω with lax cells and its homs reversed. It is not an automorphism of Cat_ω with lax cells. Only the identity and ° are (as `dj-over-l.md` says of the dualities that keep the variances). Consequences:
- Over a 2-category the conclusion of S.3 still holds in the model, by fibrewise °: [A, B]_◁ ≃ ([A°, B°]_◁)°, so A ↦ A° moves the 2-cell variance and keeps w. A family at w = ▷ over a 2-category is a family at w = ◁ with its fibres dualised. With (∞,1)-categories as fibres this is A ↦ A^op, and it is how [GHL-fib]'s four variances reduce to two. But fibrewise ° is not a kernel construction: the kernel has no internal duality of objects (`kernel-duality.md` §4.3, route 2). With fibres in a small family, the classifier gives it, as S.3 says.
- Over bases of dimension 3 or more the families at w = ▷ are not in the orbit of the kernel's: ° reverses the cells of every dimension ≥ 2 of the base, and M those of even dimension. So w = ▷ is new there, also in the model.

## 2. Why no derivation is known

**Everything internal keeps w.** Go through what the kernel can do to a family.
- *Base change, composites, the free family, transport, gluing at either type:* the cotensor of the result is the one of the input.
- *D:* it keeps the order of ⊗ (it keeps gaps, `reviews/self-duality-new-rules-check-2026-12-23.md` A1), so it changes v and keeps w.
- *Functions out of a family,* Π(E, Z) (`descent-is-effectivity.md` §1): it changes v and keeps w. That is what §5 there uses, and both of its ends are at w = ◁.
- *The classifier:* only for fibres in a small family. Then every variance glues, since a family is a map into the classifying object. That is not descent for families in general.

The only operation that changes w is the mirror M. M is a meta-operation, like D. It sends every rule of the kernel to a rule of the kernel *except* (effective) (`kernel-soundness.md` S.3, "Where the syntax is one-sided"). So the M-image of a derivation that uses (effective) uses the mirror of (effective), and M transfers nothing.

**At w = ▷ the two signs are one question.** §5 of `descent-is-effectivity.md` derives (effective)⁻ from (effective)⁺ with (DESC-maps)⁺ and Π. Its M-image derives (effective)⁻ at w = ▷ from (effective)⁺ at w = ▷, because the rest of the proof uses no rule outside the M-closed part. So D7's two variances need one statement, (effective)⁺ at w = ▷.

**What descent at w = ▷ says, along which cylinder.** At w = ◁ the rule glues along A ⊗ ⟦D¹⟧, and the datum h is a map over A, which is a lax transformation (Loubaton 4.1.3.28). The matching statement at w = ▷ glues along ⟦D¹⟧ ⊗ A, with h again any map over A. That is the M-image.
- *Along the kernel's cylinder A ⊗ ⟦D¹⟧,* a family at w = ▷ is in the model an oplax transformation, which is not a map of total spaces at w = ▷. This is the mixed case: the L = ⊤ case of the gap rule in `descent-in-any-gap.md` §1, seen through M.
- *For cellular A it is derived from the matching rule.* The M-image of `descent-in-any-gap.md` §2 builds A ⊗ ⟦D¹⟧ from cylinders ⟦D¹⟧ ⊗ Y and pushouts, cell by cell. Example: ⟦D¹⟧ ⊗ ⟦D¹⟧ is the cylinder on ⟦D¹⟧ on either side.
- *For a variable A along A ⊗ ⟦D¹⟧* there is no finite datum (the open question of `descent-in-any-gap.md` §4). D7 and J10 do not need it if each variance is glued along the cylinder on its own side, which is how §3 states it.

## 3. One statement for all variances

```
(effective_w)   w ∈ {◁, ▷}.   At ≡: as now, with Fib^+_w on the pieces.
                At →: S := A ⊗ ⟦D¹⟧ (w = ◁) or ⟦D¹⟧ ⊗ A (w = ▷),
                      E₀, E₁ : Fib^+_w(A), any map h : E₀ → E₁ over A,
                      G_→(h) := P_w(h), with the cylinder on the side of w
                ⟹  the same type as now
```
- w = ◁ is the present rule, and w = ▷ is its M-image. So the schema is closed under M, and also under D, because D keeps w. With it the kernel is closed under all four dualities, as the pasting rule already is.
- **Every variance is a case.** The sign v is derived at each w by §5 of `descent-is-effectivity.md` and its mirror. (universal), (C2), (glue-tr), (DESC) and (DESC-maps) are derived at each w by their present proofs and their M-images. So there is one rule schema for four variances, not a rule per variance.
- **Arity.** The same as now, with the cylinder written on the other side. The checker already has both residuals and cells in every gap, so nothing new is needed to state it.
- **What it gives.** D7: descent for all four variances, over the bases each glues along. J10, at the strength the kernel has for its own variance (the Grothendieck construction over graphs, and with the mirror of `descent-in-any-gap.md` §2 over cellular bases glued along either cylinder). With it, the mirror question of S.3 is closed. What stays open is only the inner gaps, L and R both nonempty, with no finite datum (`descent-in-any-gap.md` §4).

## 4. What a separating model would have to be

A model separates the two sides if it satisfies every rule of the kernel, including (effective) at w = ◁, and fails it at w = ▷.
- The standard model (ω-categories with the Gray tensor) satisfies both, by straightening on either side (Loubaton Thm 4.1.4.2, and its image under co).
- If C is a model, the mirror C^M (the same objects, with A ⊗^M B := B ⊗ A) is a model of the mirrored kernel. So C separates exactly when C and C^M differ on descent. In particular a separating model is not equivalent to its own mirror.
- I know of no such model. I did not search the literature for one.

By standard 1 that is no reason against the schema. By standard 14 the schema is judged by what it gives, and that is §3's list, whether or not it is derivable. If a derivation exists, the schema costs nothing. If not, w = ▷ is the assumption that D7 and J10 need.

## 5. Recommendation and open items

- **Adopt (effective_w) for both w** when the final form of descent is decided. That decision already lies with "Make the kernel uniform in CaTT style" (`descent-in-any-gap.md`, Open items). This note is its input for the mirror.
- **Do not add a rule per variance.** The sign is derived. Only w needs the schema.
- **S.3 item 1 is corrected** by §1: op and co are not automorphisms of Cat_ω with lax cells, and over bases of dimension ≥ 3 the mirror families are a new variance.

| Item | Owner |
|---|---|
| A reading of §§1–3, in particular the dictionary of §1 and the claim that Π keeps w | this thread asks the coordinator for a reader |
| Decide whether descent is stated for both w | "Make the kernel uniform in CaTT style" |
| A derivation of (effective) at w = ▷ from the kernel, or a separating model (§4) | this thread, still open. No route is known |
