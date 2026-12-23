# Check of the note "fib-by-a-cocartesian-arrow": Fib(X) with "ℓ is cocartesian"

*2026-12-23, "Verify the repaired inner interchange proof", at the coordinator's request. Read in full, as on branch `claude/project-thread-nqvw83` (5f768542), with `rocq/Core/CocartesianForm.v` read as text and not run (there is no Rocq here). Against `spec/kernel-summary.md` §§7, 11, `fibrations-by-lifts.md` and `fibrations-from-cells.md` §§3, 5. Argument level. f ; g is f first.*

## Verdict

**It holds. This is the form I would put on the sheet.** The context E, p, α, o, ℓ, c, Inv(χ(ℓ)) is equivalent to the present Fib(X) in every dimension, maps of families agree, and (effective) and all terms built from Fib go through. No error found.

| Question | Answer |
|---|---|
| Same as the present Fib(X) | **yes**, over the same (α, o, ℓ, c) (§1) |
| In every dimension | **yes**. χ(ℓ) ; move ≡ P is a cell between maps of whole objects, and move has an inverse |
| Maps of families | **yes**, by the same argument at a general lift (§2) |
| (effective) | **yes**: only the last entry of each Fib changes (§4) |
| Transport, base change, composites, free families, path induction | **yes**, and three of them get shorter (§3) |

## 1. The equivalence

- *move is invertible.* Its context has φ : g ; p → f with φ and f variables. c has φ at one end, so it contracts and removes φ. Then f occurs only in o, which contracts too. At that point move is (m, k, r) ↦ (m, |refl|⁻¹ ; k, r moved by coherences), which has inverse data. Inv(move) is a type over the contracted context, and (ind) carries it back, since that allows any type and any given term at the identities. ✓
- *χ(ℓ) ; move ≡ P.* Both are maps into the last structure Q, so parts are compared. t, e and m are the same terms, and k is |t ◃ o|⁻¹ ; (w ▹ p) in both. At r, P has the coherence, the step along c, and associativity, in this order. move does the last two to any r, and χ supplies the first. ✓
- So Inv(χ(ℓ)) and Inv(P) follow from each other. Both are properties, so the two contexts are equivalent over (E, p, α, o, ℓ, c), and the new Fib(X) is a property of (E, p) at every level.
- *Laxness.* As for the researcher's square (`reviews/descent-by-lifting-the-cell-check-2026-12-23.md` §1): W is an entry, so directed cells between arrows and all naturality cells are covered. The three tests of §2 of the note are right.

R(a) is the researcher's pullback with the matching pairs contracted, so the two conditions are the same.

## 2. Maps of families

ℓ ▹ h runs from pr ; h to α ; h. In the present form it is a lift of (|pr ◃ s| ; (uni ▹ b)), with the terms o′ and c′ made from o, c and s. §1 applies with T := T E, g := pr ; h, f := cod ; b, and gives Inv(χ′(ℓ ▹ h)) ⟺ Inv(P_h). ✓ The condition no longer mentions s, and that is right: s says over which map h lies, and whether an arrow of E′ is cocartesian does not depend on it.

## 3. The terms built from Fib

I would write these five facts once. They are about arrows only, and with them each construction is a line.

> **Lemma.** Let a : u → v and a′ : v → v′ be cells between maps T → E, and p : E → X.
> 1. *Restriction.* If a is cocartesian, so is b ◃ a for b : U → T.
> 2. *Invertible cells* are cocartesian. Cocartesian is invariant under ≡.
> 3. *Composition and cancellation.* Let a be cocartesian. Then a′ is cocartesian iff a ; a′ is.
> 4. *Base change.* An arrow (a, g) of f*E is cocartesian over Y if its part a in E is cocartesian over X.
> 5. *Composites of maps.* For q : X → Z: if a is cocartesian for p and a ▹ p is cocartesian for q, then a is cocartesian for p ; q.

*Proof.*
1. χ(b ◃ a) is χ(a) pulled back along t ↦ t ; b.
2. Contract a to an identity. Then R(a) has r : m ▹ p ≡ k up to units, k contracts, and χ(a) is w ↦ w up to units.
3. A point of R(a ; a′) is m and k with m ▹ p ≡ (a ▹ p) ; ((a′ ▹ p) ; k). By Inv(χ(a)) at (a′ ▹ p) ; k, it is an arrow m′ out of v with m′ ▹ p ≡ (a′ ▹ p) ; k, that is a point of R(a′). Under this equivalence χ(a ; a′) is χ(a′).
4. A point of R((a, g)) has m_Y ≡ g ; k_Y, which contracts. What is left is k_Y with a point of R(a) whose k is k_Y ▹ f, moved along the cells i of the pullback. L is described in the same way. So χ((a, g)) is χ(a) pulled back along k_Y ↦ k.
5. χ for p ; q is χ_p(a) followed by the pullback of χ_q(a ▹ p) along m ↦ m ▹ p. ∎

| Term | With the new form |
|---|---|
| (tr), (tr-cc) | λ is a restriction of ℓ (1). Two cocartesian arrows over one cell factor through each other, and the composites are 1 by uniqueness ✓ |
| (tr-lift) | j at t := ⟨s, ĉ⟩, after `move`. The user's factorisation is through f and not through ℓ ▹ p ✓ |
| (base-change) | 4, at a := T_f ◃ ℓ, which is cocartesian by 1. o and c enter α_f and ℓ_f as before, but not the condition. f*E → E preserves lifts by 1 ✓ |
| Composites | 5. ℓ^p at (e, ℓ^q) lies over ℓ^q moved along o, which is cocartesian for q by 1, 2 and 3 ✓ |
| 1_X, maps to a groupoid, A → ⊤ | for 1_X contract m. For the other two ℓ is an identity, and 2 applies ✓ |
| (DJ-cocart_L) | Proposition 1 of `fibrations-from-cells.md`: the same parts w, b, ψ, and θ is now stated with ℓ ▹ p in place of g. It uses (lift→) as before ✓ |
| (DJ-sec_L), (DJ-uni_L) | α ∘ T(g) sends the lift at (y, f), f′ to α(w), w := (1, f′). By Lemma 1 of `fibrations-from-cells.md` §2, ℓ_{(g y, f)} ; α(w) ≡ ℓ_{(g y, f ; f′)}, so α(w) is cocartesian by cancellation in 3. Lemma 1 is needed: that the naturality cell of ℓ at w is invertible does not follow from 1 to 5. Its proof uses j at the parameters ⊤ and I over a given arrow of X, so it goes through with `move`. Uniqueness is as there, by (tr-cc) ✓ |
| The cartesian form | everything with cells reversed: a : u → v, L into u, R into v ✓ |

## 4. Descent

- *Arity and G.* G_∼(h), q and the restriction maps are made from E, p and h. No part of Fib occurs in them. So the type of (effective) changes only in the last entry of Fib(S), and its arity in the last entries of the given families.
- *Strength.* From the present rule to the new one and back, compose the last entry with Inv(move). α, o, ℓ and c are untouched, so transport along c is the same term.
- *(universal), (glue-tr)* use transport, j at a general t, and "lift", which is now "cocartesian, and over c". Lemma 1 of `descent-is-effectivity.md` uses j at every t, which 1 gives. ✓
- *Metatheory.* Fib(X) is a context of limits and Inv, not a rule. The only row that names it as an output is (effective), and its last entry is a property, so the value is determined. The rows carry over along Inv(move).

## 5. Which of the three

| | Sheet (o, c in P) | Researcher (section, square) | This note |
|---|---|---|---|
| Entries, Inv as one | 7 | 5 | 7 |
| Is "cocartesian" a property of an arrow alone? | no, P needs o and c | yes | yes |
| Condition for a map of families | needs o′ and c′ | the arrow only | the arrow only |
| Source of the chosen arrow | e itself | only ≡ to e, so each use moves first | e itself |
| Base change, composites, 1_X | coherences and limits | also (lift), (unit) at the section | coherences and limits |
| Where the user pays | nowhere | the move along β | the move along o and c, in (tr-lift) and Lemma 1 |

**I would take this note's form.** Its last condition is the better half of the researcher's proposal, and its data are the better half of the sheet's. The count of entries favours the section, but what it saves comes back at each use. In words for the sheet: *a family is a map p with, for every arrow f out of p(e), a cocartesian arrow out of e over f.* The section can be mentioned as the picture of (α, o, ℓ, c), and the researcher's square as the picture of χ.

By standard 14: no strength is added or lost, and a definition gets simpler. What was at fault was putting "over f" and "cocartesian" into one condition.

## 6. Precisions

- **C-1.** Put the definition of cocartesian on the sheet for a cell a : u → v between maps out of **any** T, and say that W is an entry, so that arrows and all higher cells are included. Read at single points the condition is weaker (test (b)).
- **C-2.** Say that `move` is what (tr-lift) and Lemma 1 use. A user states a factorisation through f.
- **C-3.** The lemma of §3 can go to §11 as derived. It replaces separate proofs of j for base change and composites.
- **C-4.** `CocartesianForm.v` checks that the contexts, χ and move are well typed. Steps 1 and 2 of the note's §3 are on paper only, as the note says. Inv(move) and χ(ℓ) ; move ≡ P are finite terms, so they can be checked there before the sheet changes.

| Item | Owner |
|---|---|
| The text of sheet §7, with C-1 to C-3 | "Make the kernel uniform in CaTT style" |
| C-4, the two terms in Rocq | "Decide whether the kernel needs marks" |
