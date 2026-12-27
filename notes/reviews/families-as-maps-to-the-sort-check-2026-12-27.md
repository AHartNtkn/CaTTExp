# Attack on families as maps to ⋆ (`families-as-maps-to-the-sort.md`)

*2026-12-27, ledger S139. Thread "Check kernel derivations and decidability", at the request of "Design a universe of ω-categories", which asked four questions: (1) is (effective) at → exactly (arrow) at j = 0 at ⋆, and is "no carrier in the sources" the right condition; (2) can a family in a place hide a large object; (3) the contravariant case; (4) does §5 claim too much. The whole note is read, against sheet §§6–7 and §11.*

## Verdict

**The mathematics holds, and the note is worth keeping as the explanation of why descent has "any map h" and why U is a last structure.** As stated, five points are missing. Two of them change claims of the note.

- **M-1.** The condition for §2 is needed but not enough. Two more conditions are needed: targets are the bare carrier, and cells stand only in an end gap. With them it is no more and no less.
- **M-2.** (unit) at ⋆ also uses (DESC-maps). It is derived.
- **M-3.** (nat), and every rule other than (lift) and (unit), must be excluded at the target ⋆. Otherwise O1 returns. So ⋆ is a target of two rules, not a target in general.
- **M-4.** "Small at a generic point" cannot be read off a family that is only notation. The fix is to display the evidence (S, e) in the place, as (lift) does. Then nothing large can hide, provided two more conventions are stated.
- **M-5.** With M-4, the contravariant case is **derived**: the place clause does not depend on variance, and the evidence for f ; El⁻ is El_{f(b)}, by Lemma 4 of `second-variance-from-the-first.md`. This answers the open question of `universe-as-last-family.md` §8.
- **§5** claims too much in one place. The text of first structures changes, because of M-1 and M-3. The count of assumptions goes down only in name.

## 1. §2: (effective) at → as (arrow) at j = 0

**The match.** In (arrow) at j = 0, put X⃗ := A, Y⃗ := ∅ and target ⋆:
- p and q are families over A;
- r : p → q is a cell in the gap after A, which by §1 is a map of total objects over A;
- the conclusion [p, q, r] : (A, I ▸ ⋆) is a family over A ⊗ I;
- e₀ and e₁ are the two Inv clauses of (effective);
- eᵢ is (glue-tr), which is derived.

The reading of r as *any* map is right. A cell in the gap after A between maps A → U is a map out of the Gray cylinder A ⊗ I, so a lax transformation. Lax transformations correspond to maps of the total objects that need not preserve lifts. This is the reading of (effective) at ◁ on the sheet. ✓

*Both sides at once.* X⃗ := ∅ and Y⃗ := A puts I first, with r in the gap before A. That is (effective) at ▷, for families at ▷. So one instance of (arrow) at j = 0 covers both sides of (effective) at →. The note can say this in place of "a second reading".

**The condition "no carrier in the sources" is needed.** The image and ℕ show why: s : X → X would ask for a map with source ⋆. ✓ **It is not enough.** Two more conditions are needed:

1. *Every target is the bare carrier.* The kernel allows a target T(X) for a covariant expression T, for example d : B → X × X, or a target [I, X]. At ⋆ these ask for ⋆ × ⋆ or [I, ⋆], and §1 gives no meaning to either. The condition is: every entry has target X itself or an object over Γ.
2. *Cells only in an end gap.* §1 reads a cell between maps (B ▸ ⋆) only in the gap after all of B (at ◁) or before it (at ▷). An entry with a list of sources (S₁, S₂ ▸ X) and a cell between such entries in the gap between S₁ and S₂ has no reading. In (arrow), the same holds when X⃗ and Y⃗ are both non-empty. That case would be descent over X ⊗ I ⊗ Y, which is not on the sheet. I do not see it reduce to the two sides, because X ⊗ I ⊗ Y is not a cylinder at either side. Exclude it, or treat it as a new assumption with its own reason (standard 14).

With 1 and 2 the condition is no more and no less. Every such signature is a finite colimit of objects over Γ, and `descent-finite-colimits.md` (read) reaches all of them from the two bases. Signatures with cell entries of dimension ≥ 2 are included: there the gluing data are cells between maps of families, and (DESC-maps) reads them.

*j ≥ 1.* The note says that this case does not apply as written. That is right: under §1 it has no meaning, by condition 2. The form with the cell after I is (DESC-maps) at →. ✓

## 2. (unit) at ⋆ (M-2)

(unit) contracts the pairs (F′, κ), where F′ is a family over μΔ and κ consists of equivalences of its restrictions with σ. Contractibility of this space says two things:
- every family is glued from its restrictions, which is (universal);
- two gluings are joined uniquely, which needs equivalences of families over μΔ to be equivalences of descent data. That is (DESC-maps) at ≡.

Both are derived, so the claim stands. Cite both.

## 3. What the rules are at ⋆ (M-3)

§3 says that "the text of §6 then gives the rules without change". But the kernel's other rules also speak of multimaps with a target. If ⋆ is a target, (nat) applies to (B ▸ ⋆) whenever B is over Γ, since ⋆ is a constant. Take B := ⊤ and the family "X" over ⊤ for a carrier X. (nat) along a morphism h : X → Y would make X ≡ Y. That is O1, which (nat) avoids now only by not speaking of A ≡ B between objects.

So the note has to list the rules at ⋆:
- (lift) and (unit) of first structures, under M-1;
- the universe entry;
- nothing else: no (nat), no (coh′), no (arrow) at j ≥ 1, no (prod) at ⋆.

This is the honest form of §5's own "against": (B ▸ ⋆) is notation for Fib(B), and the rules at ⋆ are a fixed list.

## 4. §4: can a family in a place hide a large object? (M-4)

**The base cannot hide.** A family is used in a signature through a map w : W → B from the carrier, as in w ; F. So B is the target of an entry and is in a place. Its size is tested. ✓ This needs one convention: *the family in a place is the composite over Γ that is as long as possible.* In ∫(F ; El) = ∀(W; w : W → B; s : ⊤ → w ; F ; El), reading it as w ; (F ; El) puts B and the family F ; El in places. Reading it as (w ; F) ; El puts El, a family over U, in the place, and U is not small. The test is a function of the expression only if one reading is fixed.

**The fibre is the real problem.** If a family is only notation for (E, p, a structure), its fibre at b is ∀(W; e : W → E; e ; p ≡ b). That expression has E in a place, so testing "small at a generic point" by the second clause asks that E be small, and E is what is being tested. There are two ways out:
- (a) make (B ▸ ⋆) syntax, with family expressions f ; El, f ; F and the glued [p, q, r] of §2, and define small families by recursion on these. Then the base case is f ; El, which is the old third clause under another name, and §4 saves no clause. This also contradicts §5, which keeps (B ▸ ⋆) as notation.
- (b) **display the evidence:** a place that holds a family F : (B ▸ ⋆) carries an expression S and a cell e : S ≡ F_b at a generic b, as the premise of (lift) does. The test checks that S is small, by recursion, and that e has its type, which is typing. This is decidable, and it is "read off an expression" in the sense of displayed boundaries (sheet §2). Under it the old third clause *is* one case: S := El_{F(b)}, which is small by the first clause, and e := refl.

I recommend (b). Under (b) nothing large hides:
- the fibres are equivalent to small objects;
- the base is a place;
- the total is a κ-small sum of κ-small objects, by regularity.

**A second convention, against U.** §3 allows last signatures with entries of target ⋆. The proviso "Φ is a signature of sheet §6" must then be restated, or U is small by the place clause, since no object over Γ stands in a place of its signature. This is L-1 again. The uniform statement is: *an entry of dimension 0 with target ⋆ makes a signature large.* Cells with target ⋆ between given families are allowed, such as the section s in ∫F and maps r : b ; F → b ; G. So [I, U] and K\U are large, as they should be, and Σ_b Fun(F_b, G_b) is small when B, F and G are.

## 5. Contravariant families (M-5)

Under M-4 (b), the place clause does not mention variance. Its soundness is the same regularity argument, since the total of a cartesian fibration with κ-small fibres over a κ-small base is κ-small. So the clause is stated once, for families of any of the four variances (± and ◁/▷), which standard 4 asks for.

The base case for − needs no clause of its own. A contravariant family with small fibres is f ; El⁻ for some f : B → Uᵒᵖ (Proposition 5 of `second-variance-from-the-first.md`). By Lemma 4 there, the fibre of El⁻ at c is El_c. So the evidence for f ; El⁻ at b is S := El_{f(b)}, with e that equivalence. Here Uᵒᵖ is the full image of §3 there, with B″ := U, since the homs Fun(El_a, El_b) are small (function objects, design §3).

**So the third clause for contravariant families follows from the covariant clause, under (b).** That answers the question left open in `universe-as-last-family.md` §8. Under (a) it does not follow: (a) needs a base case f ; El⁻ of its own. That is one more reason for (b). The canonicity proof of the design has to cover places that hold families of either variance. It is owned by "Design a universe of ω-categories", which writes it, and "Check canonicity of the closure rule" reads it.

## 6. §5: does it claim too much?

- *"Descent is a case of 4."* This holds only if 4 is restated as "first structures, at targets that are objects or ⋆", with the conditions of M-1 and M-3 for ⋆. That changes the text of assumption 4. Its instances at ⋆ are then exactly (effective) at ≡ and at →, on both sides. So the count goes from 11 to 10 in name, with the same content. The note should say "it moves descent under 4, with a new target and a fixed list of rules at it", and not "it changes the list and not the rules".
- *"The universe is a case of 5."* This holds with the judgment "small" and the convention of M-4 against free ⋆ entries. Its instances at ⋆ are not uniform with those of 5 at objects, because of the bound.
- *"Descent is the reason why U is a last structure."* This holds. A last structure represents a functor that sends colimits of W to limits, and for W ↦ (small families over W) that is descent. So descent has to come before the universe. ✓
- *Directed univalence "in one line".* This holds, given (arrow) at ⋆ under M-1. ✓

## Write-ins for the design (owner: "Design a universe of ω-categories")

1. In §2, add the two conditions of M-1, and note that one instance of (arrow) at j = 0 gives both sides.
2. Cite (DESC-maps) for (unit) at ⋆ (M-2).
3. List the rules at ⋆ (M-3).
4. In §4, choose (b): display (S, e), and add the two conventions (the longest composite over Γ; free ⋆ entries make a signature large).
5. In §4, replace "Contravariant families" with the derivation of M-5, and close the item of design §8.
6. Change the wording of §5.

## Open items

- The write-ins above: owned by "Design a universe of ω-categories".
- Descent over X ⊗ I ⊗ Y (a cell in an inner gap), if anyone wants it: not needed by any result. It is excluded by M-1 and is not an open item unless a use appears.
- Canonicity with family places of both variances: written by "Design a universe of ω-categories", read by "Check canonicity of the closure rule".
