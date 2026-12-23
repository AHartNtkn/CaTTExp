# A whole reading of `spec/kernel-summary.md` (2026-12-23, about 03:45 UTC)

*Thread "Review the conservativity reduction proof", at the coordinator's request. The sheet was read end to end as by someone who knows CaTT but not this project, at main after the single descent rule was merged. For each rule I checked four things: that every symbol is defined before it is used, that the premises suffice to form the conclusion, that no text describes an earlier version, and that nothing listed as a rule is derived elsewhere. I also looked for rules that are special cases of others. Items marked **W** are wording, for "Rewrite the kernel summary sheet". Items marked **R** concern a rule, for "Make the kernel uniform in CaTT style".*

*Status: W-1 to W-15 are applied ("Rewrite the kernel summary sheet"). R-1 and R-2 are with "Make the kernel uniform in CaTT style".*

## Verdict

No rule is ill-formed. Every conclusion can be formed from its premises. The problems are stale text left by tonight's edits, a few symbols that are undefined or used for two things, and two questions about rules (R-1, R-2).

## Rules

- **R-1. The clause for arrows into a limit (§6) is equivalent to one statement about shapes, and could be stated as that statement.** The sheet says so itself: "This clause is an assumption about ⊗: it says that ⟦D¹ ⊗ Dʲ⟧ → ⟦D¹⟧ ⊗ ⟦Dʲ⟧ is invertible". Conversely, the clause at (1, j) follows from Inv(c_j) given the other rules (`reviews/cells-of-structures-design-check-2026-12-23.md` §§1.1–1.2; T-1 of `reviews/t5-rows-for-new-rules-check-2026-12-23.md`). As an operation symbol "Inv(c_j : ⟦D¹ ⊗ Dʲ⟧ → ⟦D¹⟧ ⊗ ⟦Dʲ⟧), j ≥ 1", it would have the form of (prod), (img), (cells) and (effective): a map the kernel can write down is invertible. The clause, its terms [κ, m] and its ∂(κ, r) computation would then be derived. The trusted base would shrink too: the checker would no longer compute ∂(κ, r). By standard 14 the simpler form should be preferred, unless the clause's form is needed for strictness in Theorem R. It is not: the T5 rows already go through c_j.
- **R-2. (prod) is listed for every n, but only n = 0 and n = 2 are assumed.** §8 says that n = 1 is derivable and that n ≥ 3 follows from n = 2. So most instances of the rule are derived. Either state the rule at n ∈ {0, 2} and move the other n to §11, or keep one statement for every n and say in §11 which instances are redundant. As written, it contradicts "nothing listed as a rule is derived".
- *Checked, not special cases:* (img) and (cells) are separate (whether (img) is derivable is owned by another thread). (A1) and (C1′) are independent (§8's models). (effective) at ≡ and → are independent (§7). Core and |W| are instances of §6.

## Wording (W)

**Stale text after the single descent rule.**
- W-1. §5's list of operation symbols still says "the descent comparisons (universal) and (effective) (§7)". It should say "(effective) (§7)". The arrows-into-limit clause is not an operation symbol, so it is not listed there. That is right as long as it stays a clause of (lift).
- W-2. §11 heading "Descent as operations (from (universal) and (effective) of §7)" should be "(from (effective) of §7 and the derived (universal))". §11 "Derived again with descent" already says "(so from (effective))". ✓
- W-3. §11 lists (DESC) and (DESC-maps) with v ∈ {+, −} and the line "Until 2026-12-23 these two were the rules of §7". That is fine, but it should add that v = − is derived (`descent-is-effectivity.md` §5).
- W-4. §11 "Derived again with descent" ends with "and INIT". INIT is the name of a removed rule. It should be "first structures (§6)".

**Symbols used before they are defined, or not at all.**
- W-5. §1, "Displayed boundaries": "⟨h; π⟩ carries W, the lift ᾱ carries the faces of its argument". Neither ⟨h; π⟩ nor ᾱ is in the grammar or anywhere else on the sheet. They are FULL's terms (`notes/chosen-cells.md` rows FULL-uni, FULL-lift), and FULL is gone. Replace with the present terms: [σ]_e(κ) carries the structure σ, and [κ, m] its arrow and its cell.
- W-6. §1 grammar: the terms of the arrows-into-limit clause, [κ, m] and its (unit), are not listed. Say that they are [σ]_e(κ) and unit_e(κ; f) at that clause, or add them.
- W-7. §11 (tr): ĉ is not defined there. The only ĉ on the sheet is in another context. §11 (tr-lift): T′ is not defined.
- W-8. §4, "Notation for data", first sentence: "A map with a retraction is invertible as soon as it has a section …". It is about the `trunc n` data of §9, which come later. Say "(as for the data of §9, where δ_n has a retraction)".
- W-9. §4 uses ⟦D¹⟧, ⊗, residuals and evaluation (pseudo, gap) before §8 defines them, and §6's clause uses "cone" before its Notation paragraph defines it. A forward pointer in each place would do.

**One symbol for several things.**
- W-10. **κ** has three meanings: the signature with its direction (§1 grammar, U_X(κ)), the contraction substitution (§4), and the arrow into U₀ (§6, the clause). Rename the last one, for example to a.
- W-11. **I** is the unit μ(X, x : ( ▸ X)) in §8 (A1) and the interval ⟦D¹⟧ in §7. Rename one.
- W-12. **T** has several meanings: the lax comma T E, the gluing type T ∈ {→, ≡}, the target T of an entry, and "T := E₀" in §7's last clause. Also "Orientation: at T = → and A = S" uses S, which is the base. These are local, but a CaTT reader will trip on the §7 clause, where three of the meanings stand in one line.

**Tables.**
- W-13. §10's implementation table has no row for §7 (Fib by lifts, (effective)) and none for the arrows-into-limit clause. Both are "no / no", and they should be listed.

## §7 (read last, at main after PR 3395)

**The rule.** (effective) has two clauses, a fibration structure on G_T(h) → S and Inv of the maps from the given total objects into the restrictions, at T ∈ {≡, →}. It is well formed. G_T(h) is a definite expression (a finite limit and a pushout), and the maps in the type are given as terms. Theorem R §4.9′ (c′) and the T5 row for (effective) now cover this form, with one case fewer than before.

**W-14. What can move out of §7 to the notes.** The sheet should state only the current system. Of §7 as it stands, these paragraphs are history, rationale or derived results:
- *"The older form …"* and the sentence after it, on Inv(α · ρ) and the free groupoid, at the end of *Tests*. They describe an earlier definition. Move them to `notes/fib-two-forms-agree.md`.
- *Tests (a)–(c).* These are rationale for the definition. One sentence with a pointer to `notes/fibrations-by-lifts.md` §3 is enough.
- *"Proposition B and the other steps of the proof of descent are also done directly for lifts …"*. This is history. Move it to the notes.
- *Why only this, Why two types, Why one variance.* These are rationale. Keep one line each: the first half of descent is a theorem; neither type follows from the other; cartesian is a theorem. Move the arguments and citations to `notes/descent-is-effectivity.md`.
- *What it gives* and *Every finite colimit.* These are derived results and belong in §11, next to (DESC) and (DESC-maps).
- *Orientation.* Keep one sentence, because it fixes a convention: the cylinder is S ⊗ ⟦D¹⟧ with S on the left. The H-review reference moves.
- *Not stated.* Its content is lemmas and an open item. Move it to §11 (derived) and to `notes/open-issues.md` (DESC-tr).
- *Status.* This is review history. Move it to `notes/descent-is-effectivity.md` or `notes/open-issues.md`. The sheet keeps only "argument level, read" with one pointer.

**W-15.** The arrows-into-limit clause in §6 also carries rationale ("With the datum the clause would be false …", "A cell entry … with another source …"). If R-1 is adopted, the clause goes. If not, these sentences can move to `notes/cells-of-structures.md`.
