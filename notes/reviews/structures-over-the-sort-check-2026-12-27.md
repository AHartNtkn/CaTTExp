# Attack on first structures over ⋆: the rules (`structures-over-the-sort.md`)


*[Correction 2026-12-28: this reading did not check cell entries of dimension ≥ 2 over ⋆. The sheet allowed values there that made it inconsistent, and the proofs read silently only arrows and cells ≡. With the repair of PR 4263 the verdict holds (`reviews/cells-over-the-sort-soundness-recheck-2026-12-28.md`).]*
*2026-12-27, ledger S139. Thread "Check kernel derivations and decidability", at the request of "Design a universe of ω-categories". The work is split with "Verify the repaired inner interchange proof":*
- *this reading covers §§1–2 (the condition "fixed", the full image over ⋆, ⋆ as test and middle), step 2 of §4 as a check of the rules, §5, and decidability;*
- *strength and existence (the cardinals of §4, the comparison with induction–recursion, levels) are in that thread's strength reading, in `notes/reviews/`.*

*The author asked five questions: (1) is "fixed" enough for (nat) at ⋆; (2) step 2 of §4; (3) "d over g"; (4) the mixed case of `sum`; (5) the reason of §5.*

## Verdict

**The rules hold, and step 2 of §4 is right.** As written, three entries that the note uses are not legal. Two of them are not fixed, and one has a source outside the grammar. Each repair is one line. §5's reason against making (B ▸ ⋆) a judgment does not hold, so that option stays open.

| | Finding | Repair |
|---|---|---|
| N-1 | `j` of Img(F), `up`, `sum` and `d` are not fixed as defined | leaves t ; G for G a family over Γ or El; fixed families closed under descent |
| N-2 | "d over g" is legal, by descent at → over Arr(X), but stated twice | state it once: c ∘ d ≡ 1, as on sheet §8 |
| N-3 | the source of `sum`, maps El_a → X, is in none of the three places | allow El_t as the fixed object beside a carrier in a source |
| N-4 | step 2 holds for the full entries and for `sum` | needs sources covariant in the carrier, and κ above the fibres of families over Γ |
| N-5 | (unit) for a *full* signature is induction for properties only | say so in §3 |
| N-6 | §5: preserving lifts is a property, so no mark is needed | (B ▸ ⋆) as a judgment stays an open option |

## 1. "Fixed" and (nat) at ⋆ (question 1; N-1)

**Why fixed is enough.** Let w be fixed, with E and e at a generic s. Let h : (X, El) → (Y, F) be a morphism. Each leaf of E is preserved by h:
- an object over Γ does not move;
- El_{t(s)} ≡ F_{h(t(s))}, by El ≡ h ; F;
- h(t[σ] at s) ≡ t[τ] at S⃗(h)(s), by (nat) at the target X, which is covariant.

Any expression sends equivalences of its places to an equivalence, by contraction of cells of type ≡. So w[σ] ≡ S⃗(h) ; w[τ], which is (nat) at ⋆ for w. ✓ The restriction of (nat) at ⋆ to fixed families is needed, and the note says so (O1).

**The examples that are not fixed as written.** The definition allows two kinds of leaf: objects over Γ, and El_t for a *point* t of X. Four entries need more:
- **`j : K → X over F`** of Img(F). At a generic k the value is F_k, the fibre of a family over Γ at the variable k. It is neither an object over Γ nor some El_t.
- **`up : U → X over El`.** The same, with the family El of U at a generic u.
- **`sum`.** Its value ∫(c ; El) has the *family* c ; El in a place, along a map c : El_a → X, not at a point.
- **`d` of the full image.** Its value is the family over Arr(X) ⊗ I glued from a ; El, b ; El and g. That is a family made by descent, not an expression in El_t's.

**Repair.** The leaves are t ; G, where G is a family over Γ or El, and t is a term (or generalised point) out of the source. Fixed families are closed under the formers of objects and under (lift) at ⋆, that is under descent of fixed families along fixed maps. The argument above covers this:
- G over Γ does not move;
- El moves by El ≡ h ; F;
- descent is stable under pullback.

So (nat) still holds. This is the place convention of M-4 (`families-as-maps-to-the-sort-check-2026-12-27.md`), applied to w.

*Not fixed, rightly:* the constant family X; an entry over X; anything in which a carrier stands as a place. ✓

## 2. The full image over ⋆ (question 3; N-2)

**"Over g" is legal.** Over the base A := Arr(X), take F₀ := a ; El and F₁ := b ; El, and the universal g : F₀ → F₁. This is a map of total objects over A, so a cell in the gap after A, an end gap. (effective) at → at the side ◁ gives the family [F₀, F₁, g] over Arr(X) ⊗ I. An entry with target [I, X] is a multimap (Arr(X), I ▸ X), at the same side. So "d over g" means d ; El ≡ [F₀, F₁, g]. It uses descent, as the note says, and it is in the scope of M-1. ✓ The comparison c : [I, X] → Arr(X) uses the transport of u ; El along I, which is derived from the same rule. ✓

**It is stated twice.** On sheet §8, d lies over L through the cell c ∘ d ≡ 1 alone. With L := ⋆, the component of c ∘ d ≡ 1 at g says that the transport of d ; El is g. By (unit) at ⋆, a family over Arr(X) ⊗ I with its ends and its transport *is* [F₀, F₁, g]. So if the schema of §1 also asks for o_d : d ; El ≡ [F₀, F₁, g] as an entry, the structure carries two identifications of d ; El with the glued family. Nothing makes them agree. The difference is a free loop, so the first structure gains automorphisms that the full image does not have. **Write the entry as sheet §8 does:** c ∘ d ≡ 1 and d′ ∘ c ≡ 1, over X × X, with no o_d. The cell d ; El ≡ [F₀, F₁, g] is then derived. The same applies to the cells of type ≡ in the signature: if they are written with their ω, the ω has to be the comparison induced by the cells, not a further entry.

## 3. The source of `sum` and the mixed case (question 4; N-3)

`sum : {a in Core X, c : El_a → X} → X`. The source is the residual El_a\X over Core X: maps from the fibre El_a into the carrier. The fixed object beside the carrier is El_a. It is not over Γ, and it depends on the carrier through El. The three places of §1 do not cover it:
- base;
- middle, where N ↓ X gives maps n_z → El_x, *into* El;
- test.

**Repair:** in a source, the object beside a carrier, K in K\X, may be a fixed object in the sense of N-1, for example El_t.

*Covariance.* This source is still covariant in the carrier. Along h it sends (a, c) to (h a, c ; h), with El_a ≡ F_{h a} by El ≡ h ; F. ✓ It is the W-type pattern, with the carrier only in the target of c.

**The mixed use.** c is a map out of an ω-category El_a, so it sends arrows of El_a to arrows of X. In a full X these are maps between fibres, which d creates. So sum and d depend on each other. This needs nothing beyond §6: a first signature may have entries whose sources use the arrows of the carrier, as [I, X] does in d. The interaction is semantic, and step 2 handles it (§4 below).

## 4. Step 2 of §4 (question 2; N-4)

*Claim:* the full part Y′ ⊆ Y on the y with F_y κ-small is closed under every entry.
- **Full entries.** Y′ → Y is fully faithful, so [I, Y′] ≃ [I, Y] ×_{Y×Y} (Y′ × Y′) and Arr(Y′) ≃ Arr(Y) ×_{Y×Y} (Y′ × Y′). So c is invertible over Y′ if it is over Y, and d and d′ restrict. ✓
- **`sum`.** The source for Y′ is {a in Core Y′, c : El_a → Y′}. A map into Y lands in the full Y′ if its points do, so this is the part of the source for Y over Y′. The value ∫(c ; F) is a sum over the κ-small El_a of κ-small fibres, so it is κ-small by regularity. ✓
- **General entries.** The value is w at arguments in Y′. Its leaves are objects over Γ and t ; G with G a family over Γ or F. These are κ-small if κ lies above the objects **and the fibres of the families** over Γ. The note says only "objects". ✓ with that change.
- **What step 2 uses of the grammar:** every source is covariant in the carrier, so that the source for Y′ maps to the source for Y. This holds for the grammar of §6 and for N-3.

*Step 3.* Maps over V correspond to morphisms (h, El ≡ h ; F), because V is univalent on its core. So the triangle cell is an equivalence of families. ✓

*Full signatures, by a shorter route.* A full Y is monic on cores over ⋆: an equivalence F_a ≃ F_b is an arrow of Y, by fullness, and it is invertible. So Y′ is a union of components of V, and the first structure is the full part of V on the closure of the named objects. This gives step 2 and step 3 at once for U of §3.

*Existence and the choice of κ* are for the strength reading. One point that touches step 1: X has to be an object of C. So κ has to lie below the bound of C, and §4's phrase "in the next universe of sets" has to change.

## 5. Induction over U (N-5)

§3 says that (unit) is induction over U with any motive. (unit) contracts morphisms into structures of the *same* signature. For a full signature, a motive P : (U ▸ ⋆) gives the total ∫P with El pulled back. That total is full in ⋆ only if P is a family of propositions, because otherwise its arrows are more than the maps of fibres. So over a full U, (unit) is induction for **properties of points**. There is no recursion on codes into an arbitrary object, as expected for a univalent U. For non-full signatures such as Ty, the total of a motive is a structure, and induction is general. ✓ State this in §3.

## 6. §5: (B ▸ ⋆) as a judgment (question 5; N-6)

*The obstacle exists.* Take B := I, b := 0 and E a family over I with a point e over 0. Maps over I from Hom(0, –) to E, sending 1₀ to e, may send i to any e′ over 1 with an arrow e → e′ over i. So Hom(b, –) is not first if morphisms are all maps. ✓

*A mark is not needed to get past it.* Preserving lifts is a property, Inv of the comparison c_h (sheet §7, maps of fibrations). A morphism of structures with carriers that are families can be defined as a map over B together with Inv(c_h). That is how Fib maps are defined now: a proposition beside a map, not a second kind of arrow in the syntax. Entries can still be any cells F → G. With this definition Hom(b, –) is first, by Yoneda for cocartesian families. So "two kinds of arrow, so a mark" is not why the judgment fails.

The real cost is the one in `families-as-maps-to-the-sort.md` §5: a rule from Fib(B) to (B ▸ ⋆) and back, for every B. Under standard 1 that is a reason to analyse the option, not to drop it. The payoff named in §5 is large: Hom(b, –), and f_! and f_* as μ and ∀ of one entry each. So it should be an open item.

## 7. Decidability

Under the display of M-4 (b), every new premise is either a syntactic test or typing:
- *fixed:* the evidence (E, e) is displayed. E is tested by a recursion on its places with the leaves of N-1, and e is checked by typing;
- *El_t beside a carrier* (N-3): a syntactic test;
- *(nat) at ⋆:* applied only to a family that carries its evidence of being fixed, so the side condition is decided by the display;
- *full in ⋆:* the entries of sheet §8, with c a derived term.

Types stay unique. ✓

## Write-ins for the design (owner: "Design a universe of ω-categories")

1. N-1: the leaves t ; G, and closure of fixed families under descent.
2. N-2: write the entries of the full image as sheet §8 does, with no o_d.
3. N-3: El_t beside a carrier in a source.
4. N-4: κ above the fibres of the families over Γ, and κ below the bound of C (with the strength reading).
5. N-5: induction over a full U is for properties.
6. N-6: change §5's reason, and list (B ▸ ⋆) as a judgment as an option.

## Open items

- The write-ins: "Design a universe of ω-categories".
- (B ▸ ⋆) as a judgment, with carriers that are families: an option to analyse (standard 1), "Design a universe of ω-categories".
- Strength, existence, levels: "Verify the repaired inner interchange proof", its strength reading.
- Canonicity row: written by "Design a universe of ω-categories", read by "Check canonicity of the closure rule".
