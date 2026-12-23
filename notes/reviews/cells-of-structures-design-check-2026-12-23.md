# Design review: `cells-of-structures.md` §5, (lift) at cells between structures

*2026-12-23, "Find what was smuggled into the kernel", at the coordinator's request, by standard 14. Types and soundness are read by "Check kernel derivations and decidability". Argument level. I = ⟦D¹⟧.*

> **Later the same day.** This review is about the *second* version of §5. That version is unsound at operations with a source A × X or N ×_P X (`theorem-r-proof.md` §4.13), and **I missed it**: the "Back" direction of §1.1 is right for cell entries with source X, and says nothing about an operation, to which the second version gave a second description. The third version, now in the spec, restricts the rule to such cell entries and to arrows. For it, the claims of §1.1, §1.2 and §2 stand. §1.2 is read and holds, with step 4 argued as in `cells-of-structures-check-2026-12-23.md` §5: the attached cell is the unique top generator of the Steiner tensor, both ends are coherence terms over the chain, and (coh′) joins them.

## Verdict

1. **It should be adopted.** It is the universal property of a limit, stated in full, and no more special than that.
2. **It is a new assumption, and the text should say so.** "No new clause" is right about the shape of the rule. It is not right about strength. The strength is exactly one family of comparisons (§1).
3. **It makes no other rule redundant.** In particular descent at → does not follow from it, and there is a simple model that shows this (§2). It does make (higher) and some conditional statements redundant (§2, table).
4. **My descent proof does not get shorter, but its inputs get simpler.** It uses that comma projections and free fibrations are fibrations. At present that rests on descent at → and on one open cancellation law, and with the new rule it does not (§3).
5. **Two simplifications.** Only k = 1 has to be proved sound, natural and canonical (§1.2). The sentence about first signatures can go (§1.3).

## 1. Correction or new clause?

### 1.1 Its strength

> **Claim.** Given the other rules, (lift) and (unit) at all k, for cell entries with source X, are equivalent to: ⟦Dᵏ ⊗ Dʲ⟧ → ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧ is invertible for all k, j.

- *From the rule to the comparison:* §5.3 of the note, last item.
- *Back.* By (shape), a k-cell between maps W → U is a multimap (W, ⟦Dᵏ⟧ ▸ U). By the present (lift) it is a cone with the apex (W, ⟦Dᵏ⟧). By (shape) again its value at a cell entry of dimension j is a multimap (W, ⟦Dᵏ⟧, ⟦Dʲ⟧ ▸ A) with given restriction to the boundary of ⟦Dʲ⟧. By the comparison, tensored with W, that is a cell of dimension j + k of the type of e ⊗ κ. ∎

So the present definition is not wrong. It is a true description of the k-cells, by (shape) used twice. The new definition is a second description, and the rule asserts that the two agree. That is a real assumption: the model in §3 of the note satisfies the present rules without descent at → and refutes it. Whether it follows with descent at → is open.

*By standard 14.* The assumption gives wanted results: a lax transformation is given by its components, and a 2-cell is an arrow of a hom. It says what ⊗ is, which nothing else on the sheet says for cells of dimension ≥ 2. And it was lost by an error of ours, not added to get past a difficulty. So the burden of proof is met.

*Rule or comparison?* The comparison is one Inv of a closed map for each pair of disks, but writing its source needs the boundary of ⟦Dᵏ ⊗ Dʲ⟧, so an algorithm in the kernel. The rule has the checker test displayed ends. So the rule is the better form.

### 1.2 k = 1 is enough

> **Claim.** (lift) and (unit) at k = 1, for entries of every dimension j, give them for all k.

*Proof.* Write ∂(k, j) for ∂⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧ ∪ ⟦Dᵏ⟧ ⊗ ∂⟦Dʲ⟧, the union taken over ∂⟦Dᵏ⟧ ⊗ ∂⟦Dʲ⟧. By (shape) and the soundness argument of §5.6 of the note, the rule at (k, j) says:

> (∗) ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧ is ∂(k, j) with one cell of dimension k + j attached, and the cell has the type of the total cell of the chain.

Assume (∗) at (1, i) for every i, and at (k, j).
1. *Disks.* ⟦Dᵏ⁺¹⟧ is I ⊗ ⟦Dᵏ⟧ with each end {ε} ⊗ ⟦Dᵏ⟧ collapsed to a point. By induction ∂⟦Dᵏ⁺¹⟧ is I ⊗ ∂⟦Dᵏ⟧ ∪ ∂I ⊗ ⟦Dᵏ⟧ collapsed in this way, and (∗) at (1, k) attaches one cell of dimension k + 1.
2. *Attach the cell before collapsing.* Put P := ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧ and ∂P := ∂(k, j). By (∗) at (k, j), P is ∂P with one ⟦Dᵏ⁺ʲ⟧ attached along its boundary. I ⊗ – preserves this pushout, so I ⊗ P is obtained from I ⊗ ∂P ∪ ∂I ⊗ P by attaching I ⊗ ⟦Dᵏ⁺ʲ⟧ along ∂(1, k + j). By (∗) at (1, k + j) this attaches one cell of dimension k + j + 1.
3. *Collapse.* – ⊗ ⟦Dʲ⟧ preserves colimits, so by 1, ⟦Dᵏ⁺¹⟧ ⊗ ⟦Dʲ⟧ is I ⊗ P with each end {ε} ⊗ P mapped to ⟦Dʲ⟧. The same collapse takes I ⊗ ∂P ∪ ∂I ⊗ P to ∂(k + 1, j), since ∂P is the union of the two parts. Pushouts paste, so ⟦Dᵏ⁺¹⟧ ⊗ ⟦Dʲ⟧ is ∂(k + 1, j) with one cell of dimension k + 1 + j attached.
4. *Its type.* The new cell is the image of the total cell of a chain, so it is a total cell of the chain of ⟦Dᵏ⁺¹⟧ and ⟦Dʲ⟧. Its two ends are total over the source and the target of that chain. By the coherence rule two such terms are joined by a cell of type ≡. So the type is that of e ⊗ κ, up to moving. ∎

*One lower case is not enough.* Put the extra data of the note's §3.2 on cells of a higher dimension only. I expect that then the square of two arrows is right and a higher comparison fails. Not checked.

*What to do with it.* Keep the rule for every k, since that costs no words. Prove soundness, naturality and canonicity for k = 1 only. There κ is an arrow between maps, and no recursion over parallel cells of cones is needed.

### 1.3 First signatures

§5.2 adds that "for first signatures with sources over Γ the same holds". It follows, as the note says: a k-cell between maps ⟦Θ⟧ → A is a map into a cotensor of A by ⟦Dᵏ⟧, which is a last structure, and the rule says what its cells are. The same works for ℕ and for every other first signature. So the rule should be stated for last structures only, and the sentence should be moved to the derived facts.

*Scope to state.* "k-cell of cones" is defined for cones. For a last structure with the carrier in a target (streams), only k = 0 is meant. I know no wanted result that needs more there.

## 2. Does it make another rule redundant?

| Rule | Redundant? | Why |
|---|---|---|
| (nat) at a map or a cell | no | it moves a term along a morphism of structures h : σ → τ, between different carriers. The new rule makes cells between maps into one U. (nat) at cells had no strength of its own before, and that is unchanged |
| mv, the moving coherence | no | it is a case of the coherence rule, and is used in stating morphisms. The new definition uses it too, for "moved along υ₀ ∘ [c₀] ≡ c₀" |
| (cells) | I see no derivation | the new rule describes the disks, and (cells) says that disks detect equivalences. *They now fit:* the disks in (cells) are built with ⊗, and by §1.2 they are the disks ⟦Dᵏ⟧ of the type theory. So the words on the sheet, "an equivalence if it is one on cells of every dimension", become true as they are read. Before, they were true only of the tensor disks |
| descent at → | **no** | the model below |
| (prod) | no | it concerns variable objects, and the new rule only disks |
| (higher) | **yes** | it is the old description, and is (lift) at the apex (W, ⟦Dᵏ⟧). It can leave the text and the list of derived rules |
| the lax square, connections and the fold as open inputs | **yes** | they are cases |

**A model without descent at →.** Take (∞,1)-categories with ⊗ := ×. All cells of dimension ≥ 2 are invertible.
- *The new rule holds.* ⟦D¹ ⊗ D¹⟧ is the free (∞,1)-category on a square with a 2-cell. That cell is invertible here, so it is a commuting square, I × I. For higher disks both sides are trivial in the same way, since ⟦Dᵏ⟧ ≃ I for k ≥ 2.
- *(cells) holds.* The tensor disks over n ≥ 2 are I, and arrows together with groupoids of objects detect equivalences of (∞,1)-categories. In Cat_ω with × this fails, as the note shows, because there are 2-cells that × does not see. Here there are none.
- *(prod), (img), descent at ≡ and the rules of §6* hold as in the usual theory of (∞,1)-categories.
- *Descent at → fails.* It would allow any map over A between two fibrations, while the fibrations over A × I are the maps of fibrations. The example of `descent-comparison-form.md` §4a lies in this model. ∎

So "only descent at → knows that ⊗ is not ×" is true in this form: **for (∞,1)-categories × satisfies every rule but descent at →, the new one included.** The new rule says that ⊗ is right on the cells there are. Descent at → is what forces directed cells of dimension ≥ 2 to exist. The two do different work.

## 3. The descent proof

`descent-comparison-form.md` (PR 3223) uses the end 1 as a monic fibration, a pushout of fibrations over A ⊗ I, and the factorisation of crossing arrows. A is a variable object there, so a description of ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧ does not enter. No step gets shorter.

*What gains.* The proof uses throughout that T Y and the comma projections are fibrations. That needs the connection squares and their two cancellation laws. The squares follow from descent at → (`connections-from-descent.md`, checked), and equally from (effective) at A = ⊤ and h = 1, since it returns fibration data over I too. One of the two cancellation laws is still open there. The new rule gives squares and laws directly, before any rule of descent, so the meaning of a function object no longer depends on a rule about families. **So the new rule should go in first, and the comparison form of descent after it.**

Lemma S of `descent-finite-colimits.md`, and with it every finite colimit with cells of dimension ≥ 2, no longer waits for S113. In the same way transport on a cell between cells becomes a derivation.

## 4. Changes asked for

1. In §0 item 5 and §5.2, replace "It is no new clause" by: the form of the rule is unchanged, and its strength grows by the comparisons of §1.1.
2. State it for last structures that are cones, and move first signatures to the derived facts.
3. In §5.6, reduce the proofs to k = 1, by §1.2 (read).
4. Delete (higher) from the sheet and the list of derived rules, when the new rule goes in.
5. In the paragraph of the sheet on (cells), say that its disks are the disks ⟦Dᵏ⟧, by this rule.

## 5. Items

| Item | Owner |
|---|---|
| Changes 1, 2, 4, 5 | "Make the kernel uniform in CaTT style" |
| A reading of §1.2 | done, "Check kernel derivations and decidability" |
| Whether the rule follows from descent at → | "Settle chapter 8's multimap judgment" (S113) |
