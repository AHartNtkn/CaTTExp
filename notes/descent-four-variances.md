# Descent in the four variances of fibration

*2026-12-23, "Settle the kernel mark judgment", item G of S125 (`wanted-results-literature-compared.md` §6, rows D7 and J10). Argument level. Read once: `reviews/descent-four-variances-reading-2026-12-23.md` (holds, with repairs V-1 and V-2, made in §§1 and 6).*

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

So at w = ◁ both signs are covariant in 2-cells. These are the functors B → Cat and B^op → Cat of [GHL-fib] Thm 1. The mirror M is the duality co of Ara–Maltsiniotis, which reverses the cells of every even dimension, keeps arrows, and reverses the order of ⊗: (A ⊗ B)^co ≅ B^co ⊗ A^co, while (A ⊗ B)^op ≅ B^op ⊗ A^op and (A ⊗ B)° ≅ A° ⊗ B°. So D = ° changes v and keeps w, M changes w, and op = D ∘ M. *[V-1: an earlier version said "co at dimension 2". Reversing dimension 2 alone does not interact with ⊗.]* M sends a family at w = ◁ over B^co to a family at w = ▷ over B. So at w = ▷ the families are B^co → Cat and B^coop → Cat: **the two missing variances of D7 are exactly w = ▷.**

**Over a 1-dimensional base the choice of w is invisible.** If X has only invertible cells above dimension 1, lax and oplax squares into X are the same, so the two cotensors of X agree. A family over the point or over ⟦D¹⟧ is the same thing at both w: over ⟦D¹⟧ the total space is ⟦D¹⟧ × E₀ ⊔_{E₀} E₁ either way, because the naturality squares of lifts are invertible. The difference first appears over a base with a 2-cell, and among the bases of descent that is the cylinder A ⊗ ⟦D¹⟧ on an A with an arrow, first the square ⟦D¹⟧ ⊗ ⟦D¹⟧.

**A correction to `kernel-soundness.md` S.3, item 1.** It counts the variances by the automorphisms of Cat_ω, with A ↦ A^op and A ↦ A^co among them, and concludes that the mirror gives "no new variance". But op and co reverse ⊗, so they exchange lax and oplax transformations. Write [A, B]_◁ and [A, B]_▷ for the two function objects, with maps X → [A, B]_◁ the maps X ⊗ A → B, and maps X → [A, B]_▷ the maps A ⊗ X → B. Then

    maps X → [A, B]_▷  =  maps A ⊗ X → B  =  maps X^op ⊗ A^op → B^op  =  maps X → ([A^op, B^op]_◁)^op.

So op is an equivalence from Cat_ω with oplax cells to Cat_ω with lax cells and its homs reversed. It is not an automorphism of Cat_ω with lax cells. Only the identity and ° are (as `dj-over-l.md` says of the dualities that keep the variances). Consequences:
- Over a 2-category the conclusion of S.3 still holds in the model, by fibrewise °: [A, B]_◁ ≃ ([A°, B°]_◁)°, so A ↦ A° moves the 2-cell variance and keeps w. A family at w = ▷ over a 2-category is a family at w = ◁ with its fibres dualised. With (∞,1)-categories as fibres this is A ↦ A^op, and it is how [GHL-fib]'s four variances reduce to two. But fibrewise ° is not a kernel construction: the kernel has no internal duality of objects (`kernel-duality.md` §4.3, route 2). With fibres in a small family, the classifier gives it, as S.3 says.
- Over bases of dimension 3 or more the families at w = ▷ are not in the orbit of the kernel's: ° reverses the cells of every dimension ≥ 2 of the base, and M those of even dimension. So w = ▷ is new there, also in the model.

## 2. Why no derivation is known

*[2026-12-30: this section and the last two rows of §0 describe the sheet before (effective) was stated for both sides. It is now, so the mirror M sends every rule to a rule or a derived one (`spec/kernel-summary.md` §7, Side; `kernel-soundness.md` S.6). Do not cite this section for the present kernel.]*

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
| A reading of §§1–3 | **done**, `reviews/descent-four-variances-reading-2026-12-23.md` |
| V-2: the source X.N at both sides (§6) | this thread: stated in §6; the sheet change goes with the decision below |
| Decide whether descent, and with it the source X.N and (ext), are stated for both w | "Make the kernel uniform in CaTT style" |
| A derivation of (effective) at w = ▷ from the kernel, or a separating model (§4) | this thread, still open. No route is known |
| A reading of §7 (V-3, V-5) | **done**, `reviews/mirror-cells-img-check-2026-12-23.md`. M-1 and M-2 repaired in V-3a (Lemma R) |
| A reading of Lemma R | **read**, `reviews/lemma-r-mirror-disks-check-2026-12-23.md`: open at Lemma G (Hom^◁ of Hom^▷ is Hom^▷ of Hom^◁, ends exchanged), used in the construction and in κ. Both routes are tried in §8 |
| Decide how (cells) and (img) are stated: at both sides, as §8 recommends | "Make the kernel uniform in CaTT style", or whoever the coordinator names |
| Lemma G, which would show that the two sides of (cells) and (img) are equivalent (§8.1) | this thread, open. No route is known |
| Whether (swap) (§9.3) should be adopted | low priority. The cubes made it unnecessary for closure, and the join does not need it (§11) |
| Associativity of the join: the inverse of the comparison of §11 | "List wanted results from the literature" (row D12), with §11 as input |
| Whether f^{op k} is a fibration in the kernel's sense (§12) | the reader of `opposites-and-stabilisation.md` |
| The mirror of the coherence rule | **done**, `reviews/coherence-rule-mirror-check-2026-12-23.md` (read) |

## 6. After the reading: the source X.N, and the separating model again

**V-2, checked against today's sheet.** The reading says that closure under M also needs the source X.N at both sides, because the clause took N in Fib at one side. Since PR 3679 the sheet (§5, "X.N") starts an entry from N ↓ X or X ↓ N along any map n : N → P, with no Fib condition. So half of V-2 is met: the clause no longer names Fib.
- **The other half is not.** In N ↓ X the arrow r : a ; n → b ; x is a cell between maps W → P, so it is a map W ⊗ ⟦D¹⟧ → P, in the last gap. N ↓ X and X ↓ N differ in the direction of r, which is the sign v, not the side w. M sends N ↓ X to the lax pullback whose cell is ⟦D¹⟧ ⊗ W → P, in the first gap, and the sheet does not list it.
- *(ext)* (§11 of the sheet) turns an entry from N ↓ X into one from N ×_P X when N → P is a cocartesian fibration, and X ↓ N for a cartesian one. Both are at w = ◁. Its mirror is the same statement for fibrations at w = ▷ with the mirrored commas.
- **The repair.** Read X.N as one of four lax pullbacks: the two directions of r, each with r in the last or the first gap. Over a groupoid P the four agree. (ext) is read at both w, with the proof mirrored, which needs nothing new once (effective_w) is a schema. So V-2 is a change of text in the clause, not a new rule, and it belongs with the decision of §5. `descent-two-sides-judged.md` §3 reaches the same point for X.N.

**The separating model, by the reading's restatement.** K ⊬ (effective)_▷ exactly when some model C of K has a mirror C^M that fails (effective)_◁, that is, C fails descent along ⟦D¹⟧ ⊗ A while it has it along A ⊗ ⟦D¹⟧. This rules out every model I know:
- Any model with an anti-monoidal involution, an equivalence C ≃ C^M, satisfies both sides. Ω-categories with the Gray tensor have one, co. So do n-categories, (∞,n)-categories and groupoids with the restricted tensor, since co preserves each of those classes.
- So a separating C has to be built from a tensor with no such involution: for example a reflective subcategory of ω-categories closed under A ↦ A ⊗ ⟦D¹⟧ and not under A ↦ ⟦D¹⟧ ⊗ A, or a skew-monoidal variant of the Gray tensor. For such a C one would still have to check every rule of K, and the residuals on both sides and the pasting rule in every gap are strong constraints. I have not found one that passes.
- This is a question about the kernel's own rules, so it cannot be posed to an outside researcher without stating the whole kernel. It stays here, owned by this thread.

## 7. The mirror of (cells), (img), `grpd_k` and `trunc n` (V-3, V-5)

*[Superseded for closure, 2026-12-23: the sheet now states (cubes) in place of (cells), and cubes have no side, so the mirrors of (cubes) and (img) follow without Lemma R or Lemma G (`cubes-in-place-of-disks.md`, read). §§7 to 9 stay as the record of the disk route. Lemma G and (swap) are kept at low priority.]*

*At the coordinator's request, after the second reading (V-3 to V-5). Argument level. Read once (`reviews/mirror-cells-img-check-2026-12-23.md`); V-3a rewritten after it, unread.* These four have one-sided definitions in their types: the disks D are built with a cell after the object, and Img and `grpd_k` use the cotensor at ◁. Their mirror images follow from the present forms and Lemma R below, which identifies the mirror disks with the disks. No new rule is needed.

**V-3a. The mirror disks are the disks.** *[Rewritten after `reviews/mirror-cells-img-check-2026-12-23.md`, M-1 and M-2. The first version used Lemma 3 of `literature-rows-written-out.md` §1, which is the wrong quotient.]*

Let D^M be D with its cell c in the gap before the object. The ends p ; s and p ; t are still constant, so D^M_{n+1} is ⟦D¹⟧ ⊗ D^M_n with {0} ⊗ D^M_n and {1} ⊗ D^M_n collapsed to the points s(n) and t(n). That is the **left suspension** Σ_L D^M_n, and D itself is the right suspension, D_{n+1} = Σ_R D_n. Write Hom^◁_Z(x, y) and Hom^▷_Z(x, y) for the homs that the two cotensors give. A map Σ_L W → Z with ends x, y is a map W → Hom^▷_Z(x, y), and a map Σ_R W → Z is a map W → Hom^◁_Z(x, y).

*The orientation (M-1).* In Σ_L W the cell 1 ⊗ a, for a cell a of W, runs from 1 ⊗ a⁺ to 1 ⊗ a⁻. So Hom^▷ reverses the cells that Hom^◁ keeps, and a map D^M → D cannot keep the faces of the inner disks. It keeps the two points s(n), t(n) of each D_{n+1} and exchanges the faces of the disks inside.

**Lemma R.** There is a map of families over ℕ, φ_n : D_n → Hom^▷_{D_{n+1}}(s(n), t(n)), and it is invertible at every n.

*Construction, by one recursion out of D.* Put Y_n := Hom^▷_{D_{n+1}}(s(n), t(n)), a family over ℕ. Give Y the structure of D's signature:
- *a* is the arrow c_a : s(0) → t(0) of D_1, a point of Y_0.
- *s and t, exchanged.* Over suc, the two points of Y_{n+1} are the arrows c_{s(n)} and c_{t(n)} of D_{n+2}. Take s_Y(n) := c_{t(n)} and t_Y(n) := c_{s(n)}. This exchange is where the reversal is carried: Hom^▷ reverses the direction in which the cells c_x of D run.
- *The cell after the object,* for a point y of Y_n, from s_Y to t_Y in Y_{n+1}. Apply D's own cell to y. That gives c_y in D_{n+2}, which runs c_{s(n)} → c_{t(n)} in Hom^◁ and so c_{t(n)} → c_{s(n)} in Hom^▷, as required. On all of Y this is the map that c : D_{n+1} → Hom^◁_{D_{n+2}}(s, t) induces on homs at ▷. It is a map Y_n → Hom^◁_{Y_{n+1}}(s_Y, t_Y), because iterated homs in two different gaps commute: a cell in the gap before followed by one in the gap after is the same cell of the mixed gap, by (arrow).

D is the first structure, so there is a map φ : D → Y over ℕ. This is the recursion that "carries D_n together with its reversal": the reversal is not a map, but the exchanged structure on Y is.

*Invertibility.* The locus over ℕ where φ is invertible is a monic family.
- It contains 0, since φ_0 is the map ⊤ → Y_0 = Hom^▷_{D_1}(s(0), t(0)), which is ⊤.
- If it contains n, it contains n + 1. At n + 1, D_{n+1} = Σ_R D_n, and Y_{n+1} = Hom^▷_{Σ_R D_{n+1}}(s, t). By the description of the cell above, φ_{n+1} is Σ_R(φ_n) followed by the comparison κ : Σ_R Hom^▷_{D_{n+1}}(s(n), t(n)) → Hom^▷_{D_{n+2}}(s(n+1), t(n+1)), with the two points exchanged. Σ_R preserves equivalences. κ is invertible because D_{n+2} = Σ_R D_{n+1} and D_{n+1} = Σ_R D_n are suspensions: the cells of both sides are the cells c_{c_x} for x in D_n and the arrows c_{s(n)}, c_{t(n)}, with the same faces. *This step is checked on cells, not written as a map of families. It is the step most worth a reader.*

ℕ is the first object with 0 and suc, so the locus is all of ℕ. ∎

*The map of disks.* Through the correspondence between maps out of Σ_L and maps into Hom^▷, φ_n is a map Σ_L D_n → D_{n+1}. So φ is a structure of the mirror signature on D, with a, s and t as they are and c from φ. The first structure D^M then has a morphism r : D^M → D over ℕ.
1. *r is invertible at every n,* by the same induction: r_{n+1} is Σ_L(r_n) followed by φ_n, and both are invertible.
2. *Boundaries.* r keeps the points s(n), t(n) and sends the boundary ∂D^M onto the boundary ∂D, with the faces of the inner disks exchanged. So r is an equivalence of the families of disks with their boundaries as sub-objects, not face by face.

**V-3b. (cells) at ▷.** Cell^M(X) := Core([D^M, X]) is equivalent to Cell(X) by restriction along r, naturally in X. So "Inv(Cell^M(f)) ⟹ Inv(f)", the mirror of (cells), is (cells) after this equivalence.

**V-3c. (img) at ▷.** Img uses the cotensor at ◁ to say that X → L is fully faithful. At ▷ the comparison is the one for the cotensor at ▷.
1. *The two hom objects have the same cells.* A k-cell of the hom at ◁ from x to y is a map out of ⟦D¹⟧-after-D_k with its two ends collapsed to x and y. That is a (k+1)-cell of X, by the definition of D. At ▷ it is a map out of ⟦D¹⟧-before-D_k with the same collapse. That is again a (k+1)-cell of X, by Lemma R, with the faces of the inner disks exchanged. With parameters, over X × X, this gives Cell(Hom^◁) ≃ Cell(Hom^▷), compatible with the maps to L's homs.
2. *Full faithfulness is the same at both sides.* By (cells), the comparison at ◁ is invertible iff it is on Cell, and by step 1 that holds iff the comparison at ▷ is invertible on Cell. By (cells) again, that holds iff it is invertible.
3. So the two signatures of Img have the same structures, since their extra data are properties that coincide by step 2. Their first objects agree: Img^M(g) ≃ Img(g) over L. The mirror of (img) is (img) after this equivalence.

**V-5. The one-sided forms of `grpd_k` and `trunc n` agree.**
- *`grpd_k`* is Inv(ev_k), for the universal level-k cell. At ▷ the universal level-k cell is a map out of the mirror disk. By V-3a it is the same cell of X, up to exchanging the faces of the inner disks. Whether a cell is invertible does not depend on the side, or on the names of its faces: inverse data are cells of type ≡, and these stand in no gap. So the two data are equivalent. For k = 1 this is the groupoid case that `groupoid-on-the-right.md` already treats.
- *`trunc n`* is about δ_n : C_mC → P_{n+2}(C), and both are built from the disks and their boundaries. By V-3a, replacing D by D^M gives equivalent objects, and δ_n up to the exchange of faces, which keeps identities and so keeps δ_n invertible or not. So the two forms of the datum are equivalent.

**What is left of closure under M.** With §§3 and 6, V-3 and V-5, every clause of the sheet has its mirror as a rule or a derived one. The coherence rule was the last step: every instance of (coh′) goes to an instance (`reviews/coherence-rule-mirror-check-2026-12-23.md`, read in `reviews/coherence-rule-mirror-second-reading-2026-12-23.md`).

## 8. Lemma G, and disks without a side

> **Decided 2026-12-23:** none of the options of §§8.3 and 9.3. `cubes-in-place-of-disks.md` derives (cells) and (img) at the other side without Lemma G, through the family of cubes, which has no side. The sheet states the assumption with cubes. "No family without a side" in §8.2 holds for disks only.

*After `reviews/lemma-r-mirror-disks-check-2026-12-23.md`, which found that Lemma R needs Lemma G. At the coordinator's request both of its routes are tried here, and they are judged by whether the sheet gets simpler. Argument level, unread.*

**Result.** Neither route closes. Lemma G is the statement that the two suspensions commute. (arrow) gives it at points, and every attempt for a variable input comes back to the same exchange. A family of disks over ℕ without a side cannot be written with the present formers. What does close the question is the treatment (effective) already has: state (cells) and (img) at either side. That makes the sheet simpler, at the same price as for (effective).

### 8.1 Lemma G is commuting two suspensions

Write Σ_R W for W ⊗ I with W ⊗ {0} and W ⊗ {1} collapsed to points, and Σ_L W for I ⊗ W with the same collapse. A map V → Hom^◁_{Hom^▷_Z(a,b)}(f, g) is a multimap (I₁, V, I₂ ▸ Z). Every input except I₁ is constant at the ends of I₁ (a and b), and every input except I₂ is constant at the ends of I₂ (f and g). After the collapses this is a map out of Σ_L Σ_R V. The other side of Lemma G is in the same way a map out of Σ_R Σ_L V. So:

> **Lemma G, restated.** Σ_L Σ_R V ≃ Σ_R Σ_L V, relative to their 1-skeleta with the two arrows exchanged, naturally in V.

Both sides are quotients of I ⊗ V ⊗ I = (I ⊗ V) ⊗ I = I ⊗ (V ⊗ I). They differ only in which of the two I's becomes the arrows and which becomes the cells above them.
- *V = ⊤.* The two I's are neighbours, and (arrow) at the other side of I exchanges them, with the transposed square and its ends exchanged (`reviews/self-duality-new-rules-check-2026-12-23.md` A2). So Lemma G holds at points, as the review says.
- *V = Σ_R W, by induction.* Σ_L Σ_R Σ_R W against Σ_R Σ_L Σ_R W. Lemma G at W turns the second into Σ_R Σ_R Σ_L W. What is left is to move Σ_L from outside past two Σ_R's to the inside, and that is Lemma G at Σ_R W, the statement being proved. The same happens with Σ_L W. The multimap form says why: the outer I has to pass V as a whole, and splitting V into W and its new I only moves the problem to W, with the collapses no longer of the form that Lemma G at W speaks of.
- *Pushouts and retracts* in V are kept by both sides, so the class of V for which Lemma G holds is closed under them. The induction above is the step that is missing.
- *Why it is hard.* In Cat_ω, Σ_L V ≅ Σ_R(V°), where ° reverses all cells of dimension ≥ 1 (review §3). So Lemma G for every V is the commutation of ° with suspension, and it is proved there by ° itself. The kernel has the mirror only as a symmetry of its rules, not as an operation on objects. For disks, V° ≅ V, but that is Lemma R again.

So Lemma G for all inputs would in effect give a reversal of the cells of an object, and no rule gives that. Lemma G for disks alone needs Lemma R, which needs Lemma G at the generic point of Y_n. This is not a proof that it is underivable.

### 8.2 Disks without a side

(effective) and X.N lost their side because the side was a choice in a statement. In the disks it is a choice in a construction: D over ℕ is made by suspending a variable object, and the new cell of a suspension of a variable object stands in some gap.
- *Both cells at once,* c after the object and c′ before it, with an identification. The identification would be a cell between multimaps with the input lists (X, I) and (I, X). No rule has such a type, and that is again Lemma G at a generic point.
- *The shapes ⟦Dᵏ⟧.* For a fixed k they have no side, since their cells are between maps out of ⊤. But there is no former for ⟦Dᵏ⟧ at a variable k. That is why D over ℕ is defined by suspension.
- *Cells read at both sides,* Core([D, X]) ×_{Core X} Core([D^M, X]) (review §4). As the premise of (cells) this is stronger than either side alone. A derivation that shows Inv(Cell(f)) would also have to show Inv(Cell^M(f)) for the same f, and the mirror of a derivation proves something about the mirror of f, not about f. So every use of (cells) would need a second proof, and the sheet would not get simpler.

So the present formers give no family of disks without a side.

### 8.3 What closes it: (cells) and (img) at either side

State (cells) and (img) the way (effective) is stated, at either side w:

```
(cells_w)   X, Y : ⋆,  f : X → Y,  i : Inv(Cell_w(f))                                  ⟹   Inv(f)
(img_w)     the same arity as (img), with Img_w, the full image for the cotensor at w     ⟹   the same type
```
Cell_◁ := Core([D, X]) as now, and Cell_▷ := Core([D^M, X]) with the mirror disks. `grpd_k` and `trunc n` are definitions. A definition's mirror is a definition, so they need no equivalence for closure: each is read at either side, like Fib, and the rules that mention them, (GRPD-intro) and use_k, are already stated at a shape input in any gap.

*Does the sheet get simpler?* Yes:
- The mirror sentence becomes: *every rule with a side is stated at both sides, and (arrow) gets its other side by derivation.* Lemma R, Lemma G, V-3 and V-5 are no longer needed for closure.
- The mechanism is one the sheet already has, the parameter w, so nothing new is introduced.
- §7 stays as what it is: a proof that the two sides of (cells) and (img) are equivalent, open at Lemma G.

*Price.* As for (effective), the sheet must say that it is not known whether one side follows from the other, and that no separating model is known. Here a positive answer is closer than for (effective): Lemma G at the generic point of Y_n would give it (§7 with the review's §2).

*Standard 14.* The schema gives what the two-sided (effective) was adopted for: every derived statement has its mirror, by the mirrored derivation. It is not a rule per case, and it removes an arbitrary choice, the side of the disks, from the statement of two rules.

**Recommendation.** Put (cells_w) and (img_w) on the sheet, with the reservation, and keep Lemma G open as the question whether the two sides agree. The decision is for whoever holds the sheet's final form, as with (effective).

## 9. Is Lemma G a case of a more general (arrow)?

*At the coordinator's request, for "Make the kernel uniform in CaTT style", which decides the sheet change of §8.3. The sheet is unchanged. Argument level, unread.*

**Answer.** Not of (arrow) in its present form. The obvious generalisation is not well typed. The present rule, applied with the middle input among the other inputs, only moves the question. A sound rule that gives Lemma G has to move one shape input past the others, and it needs a condition on the ends. It would be a new case of (lift) and (unit), not a reading of (arrow).

### 9.1 The obvious generalisation

(arrow) at j ≥ 1 is about a j-cell c : s → t between multimaps (X⃗, I, Y⃗ ▸ A) *in the gap after X⃗*, the gap right before I. It gives c[0], c[1] and c[i], the total cell of c and i, "which stand in neighbouring gaps" (sheet §6). The generalisation would allow c in a gap that is separated from I by inputs V⃗, for example c in the gap after V for multimaps (X⃗, I, V, Y⃗ ▸ A).
- Then c and i stand in two gaps with V between them. A total cell of the two would be a (j+1)-cell that lies in both gaps at once. The kernel has such things only as multimaps with two shape inputs on either side of V. By (shape), that is (X⃗, I, V, ⟦Dʲ⟧, Y⃗ ▸ A), which is c itself.
- So the generalised c[i] is either not a cell, or it is c again. The rule would be ill-typed or circular. The interchanger of the coherence rule is a cell of this mixed kind, but it is a coherence between composites. It does not identify one multimap type with another.

### 9.2 What the present (arrow) gives with the middle input in place

Take Lemma G's left side, a multimap M : (I₁, V, I₂ ▸ Z) with the ends of I₁ at a, b and the ends of I₂ at f, g.
1. (arrow) at j = 0 allows any inputs after I, so it applies at I₁ with Y⃗ := (V, I₂). It gives p, q : (V, I₂ ▸ Z), which are the constants a and b, and a cell r : p → q in the gap before V.
2. To unfold r further one would apply (arrow) at j = 1 to r with respect to I₂. But r is in the gap before V, and I₂ is after V. They are not neighbours, which is the case of §9.1.

The right side, (I₂′, V, I₁′ ▸ Z), unfolds in the same way to a cell r′ in the gap after V, between multimaps whose input I₂′ is before V. So the present rule turns Lemma G into this: *cells in the gap before V between multimaps with a free arrow after V are the same as cells in the gap after V between multimaps with a free arrow before V.* That is Lemma G again, one level down.

*V in the context instead of among the inputs.* In this kernel a generic point of V is the input V itself, the identity of V, and not a variable of the context. Putting V : ⋆ into the context changes nothing, because V still has to be an input for the result to be a map out of V. With a point v : ⊤ → V in place of V, the two shape inputs are neighbours, and (arrow) at the other side of I gives Lemma G at v (§8.1). But a statement at every point is not a map out of V. Getting that map is the step the review found missing, and getting it from points would need (cells) for the map in question, which is what we are trying to mirror.

### 9.3 A rule that does give it

```
(swap)   M : (X⃗, I, V⃗, I′, Y⃗ ▸ A), with the ends of I constant in all other inputs, and those of I′ too
         ⟺   M^σ : (X⃗, I′, V⃗, I, Y⃗ ▸ A), with the same ends, those of I′ exchanged
         by (lift) and (unit) in the form of (arrow): the two are joined by unique-up-to-≡ cells
```
- *What it says.* For V⃗ empty it is (arrow) at the other side of I, read with constant ends: the transposed square. With V⃗ = V it is Lemma G, in the form Σ_L Σ_R V ≃ Σ_R Σ_L V of §8.1, for every V.
- *Soundness.* It is true in Cat_ω. Σ_L V ≅ Σ_R(V°) (`reviews/lemma-r-mirror-disks-check-2026-12-23.md` §3), so both sides are maps out of Σ Σ (V°) with the same collapses, naturally in V.
- *The condition on the ends is needed.* Without it the statement is false already at V⃗ empty: I ⊗ I with its two factors exchanged is the square with its cell reversed, so the exchange is not a map. With the ends constant, the 2-cell between f and g reverses together with the exchange of f and g, and the statement holds.
- *What it gives.* Lemma G for every V, so Lemma R (§7 with the review's §2), and so the mirrors of (cells), (img), `grpd_k` and `trunc n` with (cells) and (img) kept one-sided. It would also settle whether the two sides of (cells) and (img) are equivalent, which the schema of §8.3 leaves open.
- *It is a new assumption.* Under the counting of the sheet it belongs to assumption 4, next to (arrow), as one more case of inputs beside the carrier. I see no derivation. It is Lemma G, and §8.1 found none.

### 9.4 Comparison, by whether the sheet gets simpler

| | (cells) and (img) at either side (§8.3) | (swap) (§9.3) |
|---|---|---|
| Change to the sheet | the phrase "at either side w" on two rules, with the parameter the sheet has | a new case of (lift) and (unit), with a condition on the ends |
| Closure under the mirror | immediate | through Lemma G, Lemma R and §7 |
| Are the two sides of (cells) and (img) equivalent? | open (Lemma G) | yes |
| Strength | an assumption only if the sides differ, which is unknown | a new assumption, true in Cat_ω, with no derivation known |
| Other uses | none beyond closure | every statement that moves a shape input past an object, such as homs of iterated suspensions on both sides |

The schema is the smaller change to the sheet. (swap) is the stronger result: it says something true about the tensor that no rule now says, and it removes the open question for (cells) and (img). By standard 14, (swap) has to earn its place by a wanted result beyond the mirror. I know of none yet. **So I recommend the schema of §8.3, with (swap) recorded as the rule that would prove the two sides equal.** If a wanted result appears that moves a shape input past an object, (swap) should be judged again.

## 10. Do cubes help with (effective) on one side from the other?

*At the coordinator's request, after `cubes-in-place-of-disks.md`. Argument level, unread.*

**Answer: they remove nothing from that question, but they make its first case small.** For (cells) the side was in the *base* of the statement, the disks, and cubes have no side because I ⊗ Q_k ≃ Q_{k+1} ≃ Q_k ⊗ I is just associativity. In (effective) the side is in the *families*: Fib at ◁ uses the comma with the cell after W, and Fib at ▷ the one before. §2's obstacle was that every internal construction keeps the side of a family, and that is not about disks. So cubes do not give a derivation.

**What they do give: the two cylinders agree on cubes.** Over a base A = Q_k, the cylinder of (effective) at ◁, A ⊗ I, and the one at ▷, I ⊗ A, are the same object Q_{k+1}, by Lemma 1 of `cubes-in-place-of-disks.md`. So on cubes the question has no side in its base, only in its families. Families over I are the same at both sides (§1, over a base with no 2-cells). So the first case where (effective) at ▷ says something not obviously given by (effective) at ◁ is A = I, the base being the square Q₂:

> *Do families at ▷ over the square I ⊗ I glue, along the first factor, from two families at ▷ over I and any map between them over I?*

Here a family at ▷ over I is a functor E₀ → E₁, and (effective) at ◁ glues families at ◁ over the same square along the second factor. That is a finite question about one square, so it can be attacked by hand: either a derivation for this A, or a model that satisfies the kernel and fails it here. Neither is done. A derivation for A = I would not yet give the general case: (effective) is about a variable A, and families over a variable base are not determined by their restrictions to cubes.

**Status.** The question stays open, owned by this thread. The next step is the square.

## 11. Associativity of the join: is it the obstacle of Lemma G?

*At the coordinator's request, for "List wanted results from the literature" (row D12; `remaining-literature-rows.md`, "the join is associative"). Argument level, unread.*

**Answer.** It meets the same *step* as Lemma G, a cell that is not next to the free arrow it has to be unfolded along. But it is a different statement, and neither (swap) nor Lemma G gives it. One of the two comparison maps is derived here, by a connection. Its inverse is what is open. So no wanted result needs (swap) yet.

**The two data.** By the residuals, a map out of (A ⋆ B) ⋆ C, and one out of A ⋆ (B ⋆ C), are maps a, b, c from A, B, C, multimaps n_AB : (A, I, B ▸ X), n_BC : (B, I′, C ▸ X), n_AC, and one multimap (A, I, B, I′, C ▸ X). The input lists are the same. Only the faces differ.

| face | (A ⋆ B) ⋆ C, pattern 1 | A ⋆ (B ⋆ C), pattern 2 |
|---|---|---|
| i = 0 | n_AC, constant in B | a, constant in B, I′, C |
| i = 1 | n_BC, constant in A | n_BC, constant in A |
| i′ = 0 | n_AB, constant in C | n_AB, constant in C |
| i′ = 1 | c, constant in A, I, B | n_AC, constant in B |

**Unfolding at I.** (arrow) at j = 0, with the later inputs (B, I′, C), turns the 5-ary multimap into its two ends and a cell in the gap after A, between multimaps (A, B, I′, C ▸ X):
- pattern 1: r : n_AC → n_BC, with r at i′ = 0 equal to n_AB and r at i′ = 1 the identity of c;
- pattern 2: r′ : a → n_BC, with r′ at i′ = 0 equal to n_AB and r′ at i′ = 1 equal to n_AC.

To go on, one would unfold r along I′. But r is in the gap after A and I′ stands after B, so they are not neighbours. That is the step of §9.1, and in this sense the obstacle is the same.

**Why (swap) and Lemma G do not give it.**
- Neither exchanges anything here. The input list stays (A, I, B, I′, C). What changes is which faces are collapsed, a reparametrisation of the two arrows, not a transposition.
- (swap) needs the ends of both arrows constant in *all* other inputs. The join's faces forget only some inputs: n_AC at i = 0 still depends on A, I′ and C.
- In Cat_ω, associativity of the join needs no reversal of cells: the join of Steiner complexes is strictly associative (Ara–Maltsiniotis). Lemma G does, since it is proved by °. So the two are different facts, and a rule for one is not a rule for the other.

**One comparison is derived, by a connection.** Let Γ : (I, I′ ▸ I′) be the map of the square with Γ(0, i′) = 0, Γ(1, i′) = i′, Γ(i, 0) = 0 and Γ(i, 1) = i, and with the identity cell. It exists by (arrow): its edges are given, and the cell between the two paths, both equal to i, is the identity. Put ρ := n_AC ∘ (A, Γ, C), a cell a → n_AC in the gap after A between multimaps (A, I′, C ▸ X). Its faces are: at i′ = 0 the identity of a, and at i′ = 1 n_AC itself.

    r ↦ r′ := (ρ whiskered by B) · r

This is a composite of two cells in the same gap, so the coherence rule gives it, and it is natural in B because B is only whiskered. Its faces are: at i′ = 0, 1 · n_AB = n_AB, and at i′ = 1, n_AC · 1 = n_AC. So it is a pattern-2 datum. By Yoneda this gives a map A ⋆ (B ⋆ C) → (A ⋆ B) ⋆ C under A, B and C, for all A, B, C.

**Its inverse** *(derived since, for all A, B, C, by another route: `last-literature-rows.md` Theorem 12, read).* The inverse would reparametrise r′ by the other connection, (i, i′) ↦ (max(i, i′), i′). That mixes I and I′ across B, which no rule does. Equivalently, every r′ out of a factors uniquely as ρ · r, a lifting property along I′ for a cell that is not next to I′. Two ways to try it:
- *By homs.* Show the map invertible by (cubes) or by homs, with the homs of a join. Those are derived for cellular B (`descent-in-any-gap.md` §3), so this would give associativity for cellular B. For a variable B the homs of the join need the gap rule, which is open.
- *By a rule.* A rule that unfolds a cell along a free arrow across an input would give both this and Lemma G. §9.1 shows that it has no form as one cell. A form as a lifting property, "ρ is cocartesian for the restriction to the faces of I′", would be the thing to state. It is not written.

**Cubes.** They remove nothing here. They work for (cells) because no face is collapsed, so the exchange is associativity of ⊗. The join is defined by its collapses, and the two bracketings differ only in them.

**Consequence for §9.4.** Associativity of the join is not a use of (swap). A rule that would give it is the lifting property just described, and it would also give Lemma G. If that rule is stated, (swap) should be judged as a case of it.

## 12. The opposites of `opposites-and-stabilisation.md`

*At the coordinator's request. That note (PR 3778, unread) gives C^{op k}, the cells of one dimension k reversed, for every external k. Argument level, unread.*

1. **Lemma G, (swap) and the join.** Lemma G is proved in Cat_ω with V°, which reverses *every* dimension ≥ 1 of a variable V. The note's Theorem 2 gives one dimension at a time, and says that the induction does not end for an infinite set of dimensions. So it does not give V° for a variable V, and not Lemma G. For V of bounded dimension n, V° would be op 1 ∘ … ∘ op n. But Lemma G also needs Σ_L V ≅ Σ_R(V°), a statement about ⊗, and Theorem 2 says nothing about how op k meets ⊗. The join (§11) needs no reversal at all.
2. **(effective) at ▷ from ◁ by opposites.** The sides are exchanged by co, which reverses every even dimension. That is an infinite set, so Theorem 2 does not give it. Even for objects of bounded dimension it would need (A ⊗ B)^co ≅ B^co ⊗ A^co. Ara–Maltsiniotis show that, of the dualities of ω-categories, only the identity, op, co and ° are compatible with the Gray tensor. So a single op k, for k ≥ 2, does not meet ⊗ well, and a finite product of them meets it only up to the dimension where it agrees with co. Also, A ⊗ I has dimension one more than A, so a bound does not survive the cylinder. So this does not give (effective) at ▷ for ω-categories, and the kernel still needs both sides as stated.
3. **Circularity.** The construction uses Theorems C and D of `segal-families-by-modules.md` and `directed-classifier.md`. Both use (effective) for cocartesian families at ◁ (and (img)). So using opposites to get ▷ would not be circular. It just does not reach far enough.

**A point for the reader of that note.** Theorem 2 says that f^{op k} is a fibration of the same variance as f, for k ≥ 2, and checks this on homs, arrow by arrow. The kernel's Fib asks the cocartesian condition for whole objects W of arrows and their cells, and that condition is stated with cells in a gap, so it involves ⊗. Since op k, for k ≥ 2 and not part of co, is not compatible with ⊗, the check on homs may not give Fib in the kernel's sense, and the side of the result should be stated. I have not decided whether the claim holds.

## 13. Does the method of the join give Lemma G?

*At the coordinator's request, after Theorem 12 of `last-literature-rows.md` (PR 3805), which proves the comparison κ of §11 invertible. Argument level, unread.*

**The method.** Curry the middle input: a multimap (I, B, I′ ▸ X) is a map B → I\X/I′, and the faces are equations. So κ becomes a map κ* : P₁(X) → P₂(X) between two objects that do not mention B. B is good iff maps out of B do not tell P₁ and P₂ apart. That holds for disks, by induction on the cone, and then κ* is invertible by (cells). So the method has two parts: **a map κ* that exists for every X**, and a check of it on disks.

**Lemma G in the same form.** Curry V in the same way:
- the left side of Lemma G is the object P₁(Z) := Hom^◁_{Hom^▷_Z(a,b)}(f, g), whose W-points are the multimaps (I₁, W, I₂ ▸ Z) with the ends of I₁ at a, b and those of I₂ at f, g;
- the right side is P₂(Z) := Hom^▷_{Hom^◁_Z(a,b)}(g, f), whose W-points are the multimaps (I₂, W, I₁ ▸ Z) with the same ends, those of I₂ exchanged.

So Lemma G says P₁(Z) ≃ P₂(Z). The check on disks holds: at W = Dₖ the two free arrows and the disk are shapes, and (arrow) with (shape) unfolds both sides into the same cells of Z. That is Lemma G at points, one dimension at a time.

**What is missing is the first part, the map.** For the join, κ was built by composing two cells in the *same* gap (§11), and the input list (A, I, B, I′, C) was the same on both sides. In Lemma G the two free arrows stand in the *opposite order* around W. A map P₁(Z) → P₂(Z) is a multimap (I₂, P₁(Z), I₁ ▸ Z) with these ends, and the only multimap we have on P₁(Z) is its evaluation (I₁, P₁(Z), I₂ ▸ Z). Turning one into the other moves a free arrow across P₁(Z), which is Lemma G at the generic point. Composing in one gap, which is what made κ, never changes the order of the inputs. So there is no candidate map for (cells) to make invertible, and checking on disks does not help.

In the model the map exists, but only through V ↦ V°, which reverses the cells of a variable object (§8.1). So the obstacle is the same one as before, now stated sharply: **Lemma G is the construction of one map P₁(Z) → P₂(Z), natural in Z.** Once one is given, (cells) and the check on disks would show it invertible, as for the join.

**(effective) at ▷.** The method needs a comparison map in the same way. Here the statements to prove are invertibility statements: the candidate total object P(h), glued along ⟦D¹⟧ ⊗ A, has to be a fibration at ▷, so certain maps χ(a) have to be invertible, and those maps exist. But the lifts themselves have to be given first, as a cell on the whole comma at ▷, P ×_S [⟦D¹⟧, S]_▷. Computing maps out of that comma over the glued base S is itself a gluing statement at ▷. So here too the first part, the data to be checked, is what is missing, and §2's observation that every internal construction keeps the side is the reason.

**Status.** Lemma G is reduced to constructing one map P₁(Z) → P₂(Z). It stays at low priority, since closure no longer needs it. The square case of §10 is next for (effective).
