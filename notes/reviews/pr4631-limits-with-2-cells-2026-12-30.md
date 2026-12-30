# Review of PR 4631: limits with 2-cells, Trunc(C, 1), and Mu as First

Reviewer: the thread "Review new images, groupoids and limits", 2026-12-30. Head `881c2c38a`, compared with main `918b553fc`.

**Verdict: the code holds. Merge once L-1, a correction to the note, is in.** No rule is added, and the old code for `Mu` is gone. The author asked four questions, answered in §§1 to 4.

## 1. Does it accept anything that the sheet does not derive?

I found nothing.
- **`cone_brep_of`.** It only writes a last signature, which `check_brep` then checks like any other. The cell at α : u → v is P(v) → P(u) ; (a_x ◃ θ_α), as in spec §5.4. A `Lim` with one 2-cell is literally the `Last{…}` that I wrote by hand, and not the one with that cell reversed.
- **`lim_check`.** It lets `pi`, `Lam` and β at a leg through for one carrier W with legs into fixed objects. These are the terms υ, [σ] and a component of [σ], which the rules give for every last signature.
- **`run_own`.** `trunc1.ktt` is read after the checker's own prelude, with nothing of the user in scope, and every item is checked. It may not declare a `symbol`. A user's own `P3`, `sy`, `abs` and `comp` neither change it nor are changed by it.
- **`Mu{Δ}`** goes through the same check as `First{Δ}`. The carrier in the exponent of a cotensor is refused, on either side (vignettes 24 and 25).

## 2. Is the datum the one of sheet §9?

Yes. I wrote P₃(C) and C₁C as last signatures and δ₁ as a lift. `t.s : P₃(C) → C₁C` and `t.e : t.s ; δ₁ ≡ 1` have literally these types, and Rocq agrees on all 60 items of that file.

**Registration is checked.** These pairs all stop the file: one of another type, a step from level 1 to level 2, and one whose two lets have different parameters. The step from 0 to 1 is used only if vignette 199 is imported. With it, `Trunc(C, 1)` is found at an object with a datum of level 0 or −2, at ‖A‖₁ and at a product of sets. It is not found at a product of 1-types (left for the author's next PR), a product with one leg without a datum, a free loop on an object or a variable.

## 3. Are the Inv entries built from entries of the signature only?

Yes. `sig_inv_entries` asks for c : u ≡ v and, right after it, d : |c| ≡ x, with x an entry u → v of the same signature. Refused: d written the other way round, and the inverse of another cell between the same ends.

**Data of outer objects.** The PR now allows `Grpd` inside a signature, so I tried to register a datum for an object outside it. `Grpd(C, 1)` for a fixed C in a `First{…}` is refused as an entry ("not first"), also when the rest of the term uses it. So is `Inv(m)` for an outer cell m, and `Grpd(X, 1)` at the carrier of a last signature.

## 4. Do the restated items lose anything?

Most don't. Vignettes 06 and 07 say more than before, since the inverses are written out. Four kinds are weaker than what they replace:

| Vignette | Before | Now |
|---|---|---|
| 13, 22, 24, 25, 26 | the cone rule with the action S(h) written out | uniqueness at a `Mor{…}`. The statement no longer shows what S(h) is. The note says so for 13 and 24 only |
| 04 | β at an arrow of the pseudo pullback, a 3-cell | β at a leg |
| 27 | X × X → X with both inverses, and recursion out of it | formation only, with a left inverse only |
| 21 | rewriting in a comma object with one invertible arrow | the same with both arrows lax |

None of these four did pass on main, so no accepted item is lost.

## 5. Corpus and Rocq

- All 197 numbered vignettes: 193 pass in full, against 178 on main. No item that main accepts fails, and no refused item is now accepted. 08, 29, 40 and 75 still have failing items, and PR 4630 repairs 29.
- I read the refusal of each new `fail` item in the changed vignettes. All are refused at the place that the label names. In 06 and in 22 ("a model needs the filler") that is the number of terms, and "recursion from ‖A‖₀ needs a set" stops at the missing groupoid datum of C.
- Rocq has no other verdict on 04, 06, 07, 13, 14, 21, 22, 24, 25, 26 and 27, and an answer for every item. 22 includes the lets of `trunc1.ktt`. I did not rerun 41, 187, 199 and 201 in Rocq; the author is running the first three.

## Findings

- **L-1 (before the merge).** `checker-lim-mu-retirement.md` says that *all* items of the listed vignettes are back, and that β at cell entries over a cone with entries ≡ is needed by "none now". By §4 that is not so: 04 needs it, and its item was replaced. Name the items of 04, 21 and 27 as left, and 22, 25 and 26 beside 13 and 24 for S(h).
- **L-2.** The same note gives ‖A‖₁ in hub form to another thread because it needs grpd₂ entries. PR 4630 builds these ("Build higher groupoid conditions"), so once both PRs are in, the two items of 22 can come back. Owner: "Add limits with 2-cells to checker".
- **L-3.** The table "What is implemented" in the sheet (§10) still calls `trunc n` "a mark with a filler". It is a datum now. Same owner.
- **L-4 (wording).** A failed search for a datum of level 1 is reported as "the datum of trunc 0 at A is not built". The message should name level 1 too. Same owner.
