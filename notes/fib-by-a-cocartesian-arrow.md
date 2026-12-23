# Fib(X) with "ℓ is cocartesian": the outbox note on descent compared with the sheet

*2026-12-23, "Decide whether the kernel needs marks". Argument level, by one author. A first reader of §3 found the outline right ("Build one integrated Agda kernel", reviewing PR 3624). The points left implicit are now written out, and were read again in `reviews/pr-3639-rows-check-2026-12-23.md` §2 (holds); the whole note is read in `reviews/fib-by-a-cocartesian-arrow-check-2026-12-23.md`. It is on the sheet now, §7. "Present form" and "the sheet" below mean the form before it. The contexts of §3 are checked in Rocq (§6). It compares `conjectures/answered/descent-by-lifting-2026-12-23.md` and `conjectures/answered/descent-by-lifting-notes-2026-12-23.md` (commit e1dbd7a5) with Fib(X) of `spec/kernel-summary.md` §7 and `fibrations-by-lifts.md`. f ; g is f first.*

## 1. Answer

- **The note's family is the same notion as Fib(X).** It is not one of the shorter forms that failed, and it passes the three tests (§2).
- It changes two things, and they are independent.
  1. *The data:* a section s of d_p : Arr(E) → (p ↓ X), with β : s ; d_p ≡ 1, in place of α, o, ℓ, c.
  2. *The condition:* the arrow ℓ is cocartesian, by a square that mentions neither o, c nor the arrow f that ℓ lies over, in place of Inv(P).
- **I would take the second and not the first** (§3). The sheet's α, o, ℓ, c stay, and the last entry becomes Inv(χ(ℓ)). That is shorter than both forms: χ needs no move along o and no cell from c, and a map of fibrations no longer needs the data o′, c′ of the image of ℓ.
- The rule (effective) does not change, except that its type contains the new Fib(S) (§5).

## 2. The three tests on the note's definition

The tests are those of `fibrations-by-lifts.md` §3. T is the comma p ↓ X.

**(a) p = 1_X with directed 2-cells in X: a fibration, as it should be.** Take the universal arrow for s. A point of the pullback over (t, e) is m : t ; u → e, k : t ; v → e and r : m ≡ (t ◃ a) ; k. Contract m. What is left is k, so the comparison is invertible, and no naturality square is asked to be invertible.

**(b) The endo-cell over ⊤: refused, because the square is one of whole objects.** Over ⊤ the lower row of the square is an identity, so the condition says that prepending ℓ is invertible on arrows t ; α → e for every W. At W = ⟦D¹⟧ it sends the fillers id_x and z to the same filler. If the corners v ↓ E were read at points only, the test would pass wrongly, so the sentence "a pullback of whole objects, including varying arrows and their cells" is a part of the definition and has to be on the sheet.

**(c) A second unit over X: refused.** β has type ≡, so the base cell of the selected arrow is the given one up to ≡. For p = 1_X this makes s ≡ the universal arrow. A directed comparison is not an element of β.

*The shorter forms that failed* were the pointwise reading of P, which is (b), and (u, v) with its two unit cells and no j₀, which is not a property. The note has neither. A section alone, without the square, fails over ⊤ for E = ⟦D¹⟧, as the note says.

## 3. The form I would put on the sheet

For a cell a : u → v between maps T → E, and p : E → X, let
```
L(v)  :=  ∀(W ; t : W → T,  e : W → E,  w : t ; v → e)
R(a)  :=  ∀(W ; t : W → T,  e : W → E,  m : t ; u → e,  k : (t ; v) ; p → e ; p,  r : m ▹ p ≡ ((t ◃ a) ▹ p) ; k)
χ(a)  :   L(v) → R(a),    w ↦ ( (t ◃ a) ; w,   w ▹ p,   a coherence )
```
**a is cocartesian** := Inv(χ(a)). *An arrow out of v is an arrow m out of u with a factorisation of its image through the image of a.* R(a) is the pullback of the note, with the matching pairs contracted (its §2). Then
```
Fib(X)  :=  E, p,  α : T E → E,  o : α ; p ≡ cod,  ℓ : pr → α,  c : (ℓ ▹ p) ; |o| ≡ uni,  j : ℓ is cocartesian
map of fibrations over b  :=  h : E → E′,  s : h ; p′ ≡ p ; b,  and  ℓ ▹ h is cocartesian for p′
```
In words: *every arrow f out of p(e) has a cocartesian arrow over it.* This is the textbook definition. (α, o, ℓ, c) is "an arrow out of e over f", and j is one property of an arrow.

**It is equivalent to the present form.** Over (α, o, ℓ, c) there is a map
```
move : R(ℓ) → Q,    (t, e, m, k, r) ↦ (t, e, m,  |t ◃ o|⁻¹ ; k,  r moved along c)
```
1. *move is invertible, for a lift of a generic φ : g ; p → f.* Here T, g, f, φ, α, o, ℓ, c are entries of a context, with φ and f free. Contract c, which removes φ, and then o, which removes f. At the variables that are left, move sends k to |refl|⁻¹ ; k and moves r by coherences, so it has an inverse. Path induction along c and o (in the kernel, a coherence with {o, c} in its contraction set, or transport of the two entries of Inv along them) gives the inverse for the generic lift. Fib(X) is the instance g := pr, f := cod, φ := uni, where φ and f are not variables. It is obtained by substitution, which preserves Inv.
2. *χ(ℓ) ; move ≡ P.* At a point w of L the parts at m, k and r that move makes from those of χ(ℓ) are the parts of P, as the same terms. For k and r this is checked in Rocq (`move_chi_k`, `move_chi_r`), and for m there is nothing to do. The cell between the two maps follows by the lift cells and (unit) of the last structures.
3. *Inv(P) iff Inv(χ(ℓ)).* Let (n, |n| ≡ move) be the inverse of move from step 1. From (d, |d| ≡ P) one gets d ; n⁻¹, whose arrow is ≡ to χ(ℓ) by coherences, step 2 and the cell of n. The other direction composes with n. (This is all that is used of two-out-of-three.)

The same argument, for the lift with parts α ; h, o′, ℓ ▹ h, c′, shows that the two definitions of a map of fibrations agree. So everything that `fibrations-by-lifts.md` proves carries over: that Fib(X) is a property, base change, composites, and the lift of an invertible cell.

**What it saves.** P needs |t ◃ o|⁻¹ and a cell made of three coherences, one of them with the set {o, c}. χ needs one coherence with the empty set. A map of fibrations needs the terms o′ and c′ in the present form, because the target of ℓ ▹ h has to be compared with cod ; b before one can say that it is a lift. In the new form it needs neither, since χ does not look at the base arrow. Size of the raw contexts in Rocq, with everything written out. The unit is a term or type constructor, without the constructors of contexts and lists of arguments:

| | present | new |
|---|---|---|
| Fib(X) | 50 285 | 8 569 |
| two fibrations and a map between them | 293 737 | 28 506 |

The ratios are 5.9 and 10.3.

**What it costs.** To use j on an arrow m with a factorisation of m ▹ p through f, and not through ℓ ▹ p, one first moves along o and c. The present form has that move inside P. So (tr-lift) and c_h get the move at their use. It is the map `move`, written once.

## 4. Why not the section

The section s with β is one block where the sheet has four entries, but it says less directly what is needed.
- β gives the source only up to ≡: the selected arrow starts at some u with u ≡ pr. Every use moves along that cell first.
- s and β are maps into limits. To get α, o, ℓ, c from them, and for the example 1_X, one uses (unit), and to build them for base change, composites and T Y one uses (lift) and (unit) at cells. With α, o, ℓ, c the first three are coherences and limits only (`fibrations-by-lifts.md` §5 rejected (u, v, j₀) for the same reason).

As a sentence that explains the four entries, "a section of Arr(E) → (p ↓ X)" is good, and the sheet can say it.

## 5. The rest of the note, and descent

- The two pullback squares and "c lifts from b(e) to d(h(e))" say the same as the sheet's two Inv clauses together with (glue-tr). On the sheet G is a given pseudo pushout, so the third clause is derived. I would keep that: with G unspecified the rule needs the clause on c, and it needs the general lax pushout as a base. The squares are a good picture for the text.
- I have not checked §§4 and 5 of the notes. "Verify the repaired inner interchange proof" checks the proofs.

## 6. In Rocq

- `rocq/Core/FibData.v` has the new form: `chi`, `cocart1` and `cocart2` (an inverse of χ(a), as two entries), `fib` and `fib_map`. The terms o′ and c′ of the image of a lift are gone.
- `rocq/Core/CocartesianForm.v` has Q, `move`, its candidate inverse `move_back`, and the map P of the earlier form. They have their types over the generic family, and at a point of L the formulas of `move` take the parts of χ(ℓ) to those of P.
- `rocq/Core/CocartesianEquiv.v` has steps 1 and 2 of §3: both composites of `move` and `move_back` are identities, and χ(ℓ) ; `move` ≡ P as a cell between maps. Each composite of lifts is computed by one use of (nat), at C := (h ; Φ(τ) ≡ Φ(σ)), without looking at the entries (`rocq/Core/LastLifts.v`). Step 3 is `rocq/Core/FactorisationForm.v`: an inverse of χ(ℓ) gives one of P, and back.
- `rocq/Core/InvertibleLiftEquiv.v`: the lift of an invertible cell, with ℓ := 1_g, is cocartesian. So every map to a groupoid is a fibration in the new form (`rocq/Core/GroupoidFibrations.v`).
- `rocq/Core/Desc.v` did not change as text. The types of parts 4 and 5 of a case, the inverse, changed with `fib`.
- All of it is checked in the kernel's own table, since `Structures.v` accepts the entry r.
