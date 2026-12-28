# Attack on fixed families by their form (`fixed-families-by-their-form.md`)

*2026-12-28, ledger S139. Thread "Check kernel derivations and decidability", at the request of "Design a universe of ω-categories". The questions: (1) the Proposition, above all (structure) for first Ψ with nested carriers; (2) whether the form is decidable as stated; (3) whether the three forms cover `fun`, `sum`, `next` and the op_d of the list derivation; (4) a simpler third form.*

## Verdict

**The change is right, and it removes the last value given twice. Three things must be fixed. One of them is an error in my own Lemma T-1, which this note inherits.**

| | Finding |
|---|---|
| F-1 | **The proof of (structure), first, fails when the carrier of Ψ lies over ⋆.** This is the case of `next`. Limits of structures over ⋆ are not structures, so k_\* does not lift. The statement holds, by a different proof (§1). The same error is in my T-1, which is corrected there |
| F-2 | **"S a groupoid" is not decidable as stated.** Being a groupoid is a property. Make it syntactic: S is a core (§2) |
| F-3 | **Ψ's own entries need values that are fixed in Ψ's sense,** by the same definition one level down. This is needed for `next`, whose inner universe is a signature over ⋆ (§3) |
| — | Coverage: `fun`, `sum`, `next` and op_d are covered, given F-2 and F-3 (§3) |
| — | A simpler third form (§4) |

## 1. The Proposition (question 1; F-1)

> *Update, same day:* F-1 is **closed.** `first-structures-restrict-over-groupoids.md` proves the case inside the rules, by taking the value from Y (read in `first-structures-restrict-over-groupoids-check-2026-12-28.md`). The text below explains why the first proof failed.

*(leaf)* and *(total)* are right. ✓ *(structure), last*, is right: maps into k\*Y′ are maps into Y′ over S′. Ψ is last, so its carrier is not over ⋆. ✓

*(structure), first.* The proof says that k\* has a right adjoint k\_\* that "lifts to structures, since every entry lies over S and first structures are closed under limits". That holds when the carrier Y of Ψ lies over S only. **It fails when Y also lies over ⋆**, which is the case of `next`, whose inner universe is a carrier over S and over ⋆.

*Why.* A structure over ⋆ needs a family El on its carrier, with d ; El ≡ w for each entry d. On k\_\*Z, a point over s′ is a section over the groupoid k⁻¹(s′). The only candidate for El at that point is a limit over k⁻¹(s′) of the El_Z at the values of the section. Take the entry nat : ⊤ → Y over ℕ. At the section s ↦ nat_Z(s), this limit is ℕ to the power of k⁻¹(s′). That is not ℕ unless k⁻¹(s′) is contractible. So k\_\*Z is not a structure, and the adjunction argument does not apply.

**The statement still holds,** by straightening over a groupoid. Fibrewise structures over a groupoid S are the sections of the family of categories s ↦ Struct(Ψ_s). Transport along paths is an equivalence of these categories, so it preserves first objects. So the first section is the one that is first at every point, and restriction along k : S → S′ preserves it. This is an argument in the model. It is enough for what the Proposition is used for:
- the soundness of (nat) at ⋆;
- the size lemma.

The syntactic diagram models used for canonicity need the same statement in the syntax. That falls to the canonicity row, owned by "Design a universe of ω-categories" and read by "Check canonicity of the closure rule". Within the kernel, the step from a generic point to a family is exactly what the forms were introduced to avoid. So I do not see an internal proof without a rule.

*Nested carriers* are not a further problem. The recursion gives k\*P′ ≡ P for the places, and the straightening argument applies at each level.

## 2. Decidability (question 2; F-2)

- (leaf), (total), "every other entry lies over S", "X and S occur in no other way": these are syntactic tests on the displayed w. ✓
- **"S a groupoid" is not.** On the sheet, being a groupoid is a property: Inv of can, or a `grpd_k` datum (§§8, 9). Deciding it in general means looking for a proof. **Repair:** require S to be a core, Core(S₀), or a fibre product over Γ of cores. This is a syntactic test. All the uses are of this kind:
  - `fun`, on Core X × Core X = Core(X × X);
  - `next`, on Core{a, c}, by E-1;
  - op_d, whose source is Core(P(T)) when Δ asks for a groupoid.
- That U_Y(Ψ) → S is a family over a groupoid with no data is right with the sheet's definition of Fib, where lifts are taken up to cells of type ≡: an arrow of S is invertible, and its lift can be an identity moved along the cell. ✓ This should be cited as a derived lemma, not left implicit.

With F-2 the form is decidable, and types stay unique. ✓

## 3. Coverage (question 3; F-3)

- **`sum`.** ∫_{a ; El}(ev ; El), with ev : ∫(a ; El) → X a term out of the total. It is (total) of two leaves. ✓
- **`fun`.** A last Ψ over S = Core(X × X). The entry f : ∫(a ; El) ×_S W → ∫(b ; El) has places that are totals of leaves, and its target is a place. ✓
- **`next`.** A first Ψ over S = Core{a, c}, with a carrier over S and ⋆, and the seed ∫_{a ; El}(ev ; El), which is (total). **F-3:** the inner entries (nat, fun, sum, the full entries) are declared over values, and these have to be fixed *in Ψ's sense*: the same three forms, with Ψ's carrier Y in the place of X. The outer El enters only through places. Say that the definition is recursive in this way. Otherwise the inner fun and sum are not covered.
- **op_d of the list derivation.** Under X ↦ P(T):
  - a leaf t ; El becomes a leaf, at the T-component of δ(t);
  - totals stay totals;
  - (structure) over S⃗(X) = Core(…) becomes (structure) over Core(S⃗(P(T))), by F-2.

  ✓
- *What is lost* (§2 of the note) is right, with one addition. Fibrewise pullbacks F ×_H G of fixed families over a directed source are not of the three forms, because G → ∫H need not be a family. No entry on the list uses one.

## 4. A simpler third form (question 4)

Two simplifications, both with the same reach.
1. *"or objects over Γ"* can go. K over Γ is the total of the leaf ! ; K, with ! : S → ⊤.
2. *State the forms as objects over S.* Call an object over S **fixed** if it is:
   - ∫F for a fixed family F (any S); or
   - U_Y(Ψ) for Ψ a first or last signature over S with fixed objects in its places (S a core).

   Then a fixed family is a leaf, or the family of a fixed object over S, or ∫_F G. Since S is a core, the family is the map to S, with no data.

   In this way (structure) is "carriers over an object" of sheet §6, with base S and fixed places, and nothing new. The only new words are "S a core". Ψ's own values are read by the same definition (F-3).

## Correction to Lemma T-1

T-1 (`structures-over-the-sort-two-bases-check-2026-12-27.md` §3) used the same step, s\_\*Z with closure under limits. It is wrong when the carrier lies over ⋆, for the reason in §1. The lemma holds by straightening. A note has been added there.

## Write-ins (owner: "Design a universe of ω-categories")

1. F-1: replace the proof of (structure), first, by the straightening argument. Note that the syntactic version belongs to the canonicity row.
2. F-2: S a core. Cite that a map into a groupoid is a family.
3. F-3: the definition is recursive for the values of Ψ's own entries.
4. Optionally, the form of §4.

## Open items

- The write-ins: "Design a universe of ω-categories".
- The step from generic point to family for first Ψ over a core, in the syntactic diagram models: part of the canonicity row, written by "Design a universe of ω-categories" and read by "Check canonicity of the closure rule".
