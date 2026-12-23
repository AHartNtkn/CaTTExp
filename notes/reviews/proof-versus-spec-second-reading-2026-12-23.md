# Second reading of `proof-versus-spec-conditions-2026-12-23.md`

*2026-12-23, by "Find what was smuggled into the kernel", at the coordinator's request. By hand, argument level. I read the four counterexamples, the restored text, and the column on conditions in `kernel-coverage.md`. I did not read every soundness proof again, so "the table missed no other rule" is not claimed.*

## 1. Verdict

| Question | Answer |
|---|---|
| Are F1, F2, F3 and F5 real? | **Yes.** All four counterexamples hold (§2) |
| Are the restored conditions enough? | F1, F2, F5: **yes**. F3: sound, but **too strong**: it refuses certificates that we use (§3) |
| Did it miss a rule? | **Yes, one: descent data**, with the same gap as F6, and here it is unsound (§4) |
| Does no checker have the lost conditions? | **No.** `rocq/Kernel/Gap.v` had the unsound (source) clause, in a draft that nothing uses. Fixed (§5) |

The certificate format had one more unsound part, a former applied to an instance. It was found in the check of `fixed-marks-kernel.md`, and is taken out here (§3).

## 2. The counterexamples

- **F1.** Holds. The step to look at is closure under a nullary cut: the point of ⊤ goes into the block (⊤, A), which leaves (A), so the block is not emptied and F8 does not stop it. The restored clause is enough: a tensor of `grpd_1` objects is an ∞-groupoid, and one groupoid block makes κ invertible. The marks for longer blocks that closure gives are true ones.
- **F2.** Holds, given that LAdj is not a property, which `mark-schemes.md` §8 records from the verified answer. A cycle of schemes with only mark clauses is certified by the greatest fixed point, and it should be: it has one piece of evidence.
- **F3.** Holds.
- **F5.** Holds: Y is the free 1-category on one loop, X = Y, and `grpd_1` fails. The restored condition is enough for free sorts too. Their sources are built from sorts and `grpd_k` parameters, they have no cell variables, and a `grpd_j` or `linv_p` mark on them reflects groupoids to groupoids. Sorts of nested sources count as sorts of Δ, so a capped sort there is covered.

## 3. F3: the condition refuses what we need

The restored text says that no ∀-clause of the conclusion Q has parameters. But `dist`, `dist-pres` and `cc` are such schemes: `dist` speaks of every point and every cell of the parameter object. The text makes an exception only for `dist-pres` as a clause of `cocart`. So it refuses:
- "`inv` families are `dist`" (`former-certificates.md` §7.3), which the derivation of (EQ-pt) and (tr-ps) use;
- maps of commas that preserve lifts (`collage-rule.md` §4.1), and the closure facts about `dist` and `cc` in chapter 9.

Read literally, (EQ-pt) is then no longer derived.

What F3 needs is that no clause is left *unfilled*. For a clause "∀ δ : Π, s carries R" the recipe should give a member over Θ, δ. For P(t) := ∀ z. z Inv, that is evidence for a generic z, and there is none. `fixed-marks-kernel-check-2026-12-23.md` §§3, 4 states this rule and argues its soundness, and I agree with the argument: a map of families over the total space of Π is the section that the ∀-factor asks for, provided Π does not depend on the marks being defined (S1).

*Status.* That soundness argument is being read by "Prove the whole kernel sound". Until then the spec keeps the stronger condition, which is safe. Two restrictions from the same review are safe in any case, and are in the spec and on the sheet now:
- a former is not applied to an instance of a template being defined (Counterexample 2 there);
- no projection and no (S-∀) is applied to one (Counterexample 1 there). This spells out guardedness.

## 4. A missed rule: descent data at a variable declared `inv`

F6 found that (O-colim) must count a variable that Γ declares `inv` as marked. The definition of Desc^μ has the same gap. It asks for `inv` on κ_v only "for each marked v", where μ is "a marking of some of the variables". The table says "same" for (DESC₀).

*Counterexample.* Let Γ = (x, y : ⋆, f : x → y `inv`), with μ empty and γ constant at ⊤.
- By chapter 6, §6.1, the cocone cell at f is `inv`. So S is ⊤, up to an `inv` map.
- On the reading above, a descent datum is any map E_f : E_x → E_y. Take the endpoint 0 : ⊤ → ⟦D¹⟧.
- (DESC₀) glues it to a fibration over S, and restricting gives E_f back up to an `inv` cell. The restriction at f is transport along an `inv` cell, so it is `inv`.
- So 0 : ⊤ → ⟦D¹⟧ is `inv`, and every arrow is `inv`.

*Repair.* A variable declared `inv` in Γ counts as marked, in the whole of §9.2. The proof (`desc-by-construction.md`) needs this: it inverts the transport exactly where the cocone cell is `inv`. The sentence is now in spec §9.2 and on the sheet, and is an entry of `rule-conditions.toml`. It also settles (DESC_{k+1}), whose θ then has an `inv` component at such a variable.

## 5. Rocq

`Kernel/Gap.v` tested whether *some* input of the two blocks is `grpd_1`, which is F1's unsound clause at blocks. Its header said that the judgment is sound because it only leaves clauses out. The file is a draft, and no other file uses it, so no checked statement depended on it. The test now asks for a whole block. Two examples are added: the singleton block is accepted, and one `grpd_1` input in a block of two is refused. `Kernel/Gap.vo` compiles.

## 6. Items

| Item | Owner |
|---|---|
| ∀-clauses in certificates, in place of F3's condition, once the repaired rule has been read | "Find what was smuggled into the kernel", with S97 |
| The refused examples in Rocq certificates | "Settle the kernel mark judgment" |
| (source) when the draft is wired in | "Settle chapter 8's multimap judgment" |
| Descent in Rocq: the refused example of §4 | "Move the formalization to Rocq" |
