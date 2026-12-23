# Reading: what the derived rows rest on (`what-the-rows-rest-on.md`, S125-D2) (2026-12-23)

*By "Find what was smuggled into the kernel", at the coordinator's request. I compared with the written proofs: the entries of L1 to L10 in `tools/row_dependencies.py`, ten rows drawn at random, and the rows that the note corrected in `wanted-results.md` §3. I also read the note for places where a use is called a need. The counts below come from running the script's closure on changed copies of its data. The data and the note are not changed here: their owner is "List wanted results from the literature".*

## 0. Verdict

| Part | Verdict |
|---|---|
| Ten random rows | **All ten agree** with their proofs, up to R-1, which reaches B3 through L8. |
| L1 to L10 | L2, L3, L6 and L9 agree. **L4, L5, L7, L8 and L10 need a change** and L1 should be split (§1) |
| The corrected rows of `wanted-results.md` §3 | **The corrections are right.** For the same reasons (tensor) is missing in four more rows of that table (§3) |
| Three rows outside the sample | **E21, G9 and G13 have wrong entries** (§2). I met them while checking L1 and G4 |
| Wording | §0 and §3.2 state the difference between use and need. **Six places do not keep to it** (§4) |

The main statement of the note stands: every assumption is used by at least 91 rows. The largest change to a count is (prod) for two factors, 96 to 99, if R-1 is settled that way.

## 1. The lemmas

**R-1. L8 leaves out how the cylinder is pulled back.** The proof from (cubes) reads a family of (k+1)-cubes over a groupoid W → ℕ as a map (Q ×_ℕ W) ⊗ I → X. That needs (Q ⊗ I) ×_ℕ W ≃ (Q ×_ℕ W) ⊗ I, and ⊗ I need not preserve pullbacks. There are two written arguments:
- `full-faithfulness-on-objects-check`, step 2: W × Z ≃ W ⊗ Z for the groupoid W. This is the last part of L10, so **(prod) for two factors**.
- `cubes-in-place-of-disks-check` §2: (C2) for W → ℕ. This rests on **(effective) at →**, and it is a part of L12. L12 uses L9, and L9 uses L8, so one has to say that this part of L12 does not use L9.

With the first, L8 uses L10. Then A5, B3 and C4 get prod₂, and the count goes from 96 to 99. In §2.3, L8 has to come after (prod) for two factors, not before it. With the second the counts stay, and L8 waits for the (C2) part of L12. The place given for the proof should also name `cubes-in-place-of-disks.md` §3, Proposition 2. `gen-from-cells.md` §0 argues from (cells).

**R-2. L4 has no lemma listed, but in general it uses L2.** Its proof uses a last entry with source E ×_S X. On the present sheet that source is derived, (ext), and `extension-by-comma.md` §2 makes it with (lift→). The note says so itself in §2.1. When S is a groupoid, E ×_S X is a source of the sheet directly, and (ext) is not used. But that S is a groupoid is L27, which uses L2 through L3. So either way (arrow) at j ≥ 1 is used. **H4** gets arrow₊, and the count goes from 127 to 128.

**R-3. L5 is two lemmas.** (DESC-maps) at ≡ over a general base uses (effective) at → over ⊤, for the cylinder of a map, and Proposition B of `lost-results-still-wanted.md` §2 (`what-could-still-go.md` §2, step 2). Over a groupoid or a coproduct it uses neither (`wanted-rows-by-the-single-rule.md` §§1, 2).
- No row changes. The twelve rows that have D≡ without D→ glue over groupoids or over ℕ only.
- The statement of L5 is the general one, so its "Needs" has to name (effective) at → and Proposition B. In §2.3 it cannot be done at step 5, before (effective) at →. The version over a groupoid can, and it is the one that L8 needs for ℕ ≃ ⊤ ⊔ ℕ.

**R-4. L7 uses the first part of L10** (Theorem C′, invertible mixed cells), where maps from a groupoid are factored through the core. L10 has the rule prod₂ in the data. Its first part does not use it. So L10 should be split in the data too, as §2.1 does in words. No count changes.

**R-5. L1 joins two lemmas with different rules.** Induction along ≡ uses (coh′) and (coh-β). That inverse data are a property uses (eqv). A row that uses only induction is counted under (eqv). This matters for G13 (§2).

## 2. The rows

Drawn with Python's `random.seed(20261223)` and `random.sample(…, 10)` from the sorted rows:

| Row | Against its proof |
|---|---|
| A18 | Agrees. The proof also uses an adjunction (L21) and that a family of groupoids is one (L27). Both add no rule |
| B2 | Agrees |
| B3 | Agrees, up to R-1 |
| B7 | Agrees |
| B19 | Agrees |
| C23 | Agrees |
| F10 | Agrees. Exact sequences come from F4, which adds no rule |
| G4 | Agrees. "M is a groupoid" is where L7 is used |
| G5 | Agrees |
| G6 | Agrees |

Outside the sample:
- **G13 (Hedberg)** has only L1. The statement has a coproduct, ∅ and X × X, and the proof goes by cases on the coproduct. So it uses first and last structures. It uses induction and not (eqv).
- **E21** has only L1. Its Iso(V, W) and the monoidal 1-categories themselves are given by structures: first and last, and arrow₀ for the homs. By the note's rule in §3.1, "a row that states an object with a rule counts as using it".
- **G9 (interaction trees)** has last structures and induction. The proof of Proposition 35a goes by cases on derivations of step(tau t, u), and the case (ret r, ret r) is excluded because ret r ≢ tau t. That is disjointness of coproducts, so **D≡**, and arrow₊ with it by R-2.

So step 1 of the table in §2.3 has five rows and not seven: B1, C2, C3, D27, F2. *Not checked:* G12. It uses the order of ℚ, whose decidability and set-ness come from disjoint coproducts, so it probably has D≡ as well.

**Counts after R-2 and these three rows:** first structures without (arrow) 147 to 149, last 147 to 149, (nat) and (nat-β) 154 to 156, arrow₀ 131 to 133, arrow₊ 127 to 129, D≡ 106 to 107, prod₀ 107 to 108. (eqv) stays at 131: G13 goes and G9 comes.

## 3. The corrections in `wanted-results.md` §3

**All are right.** Adjunctions use commas as fibrations, so L2. ΩS¹, van Kampen, effective quotients, coverings and Freudenthal use that a glued groupoid is a groupoid, whose proof has a free fibration. Pointwise Kan extension over a general B glues along arrows (`pointwise-kan-extension.md` §2, step 1).

*The number.* The note says seven rows and two rows, the ledger says six and one. Both are right, for different tables: A4 and B4 are one row of `wanted-results.md`, and so are B14 and D17. §0 item 4 speaks of `wanted-results.md`, so it should say six and one.

**R-6. The same reasons apply to four more rows of that table,** which have D≡ without tensor:

| Row | Where (tensor) enters |
|---|---|
| Coproducts are disjoint and stable | `descent-and-what-it-gives.md` §4.6 uses freeness of [I, A] over any A, which is Yoneda (L6) |
| ℕ, ℤ, Bool are sets | §4.7 there uses that ℕ is a groupoid |
| Families by recursion on ℕ | through the row on coproducts |
| Finite sets, BAut(F) | B is glued from stages, and step 1 of the proof is that it is a groupoid. The script already gives this lemma (L37) arrow₊ |

Then the count of rows with (tensor) there is 31 and not 27. The three rows that have cells and D≡ (fully faithful, components, full subcategories) are covered by the paragraph on the cores. R-1 applies to them.

## 4. Use and need

1. **§0, "So the counts are upper bounds"**, and a few lines later "Then a count is too low". A forgotten lemma makes a count too low, as in R-2 and §2. Better: "A count says how many of our proofs use the rule. A better proof can lower it, and a use that I missed would raise it."
2. **§3.2, last column, "A row that goes" and "a row that is lost without it".** For first structures, last structures and (coh′) the note names no model, so by its own test the loss is not shown. What is true is that the statement of the row (ℕ, limits, composition) is written with the rule. The column could be called "A row that is lost, or cannot be stated".
3. **(coh-β): "F1, ΩS¹ ≃ ℤ".** The same cell says that M2 changes no equation between maps or objects. Then ΩS¹ ≃ ℤ holds in M2, and F1 is not lost. What is shown is that our proof uses (coh-β).
4. **(prod) with no factors: "map objects, so B27".** The model 𝒢 shows that the rule does not follow. That B27 fails there is not shown: the type of (effective) cannot be written without the rule (`what-could-still-go.md` §3a). So this is "cannot be stated".
5. **(eqv): B3.** The row says that being an isomorphism is a proposition and that isomorphisms of functors are pointwise. In ω-categories that are not complete both are still true with invertible arrows. What fails is that an invertible arrow is a cell ≡, which is the rule itself. E21 is a better example: a monoidal equivalence gives an identification.
6. **§2.1, L10, "For W = ⟦Dʲ⟧ this needs no (prod)".** Here a proof without the rule exists, so the claim is right. "Uses no" would match the rest.

The headings "*Needs:*" in §2.1 are about what Rocq lacks, and §2 says so. "Most of the 96 have it through L9, whose older proof uses (effective) at → in its place" is right, and is a good example of the difference.

`wanted-results.md` §3.2, finding 1, says "needed by a row" for what is there defined as used by our proof. It would be clearer with "used".

## 5. Items

| Item | Owner |
|---|---|
| R-1 to R-6, the entries of E21, G9 and G13, a look at G12, and the wording of §4 | "List wanted results from the literature" |
