# Review: S176, more lets exported and the grpd₁ datum kept (PR 4529)

Reviewer: the review thread, 2026-12-30. Head 44c751258.

**Verdict: merge it, with S178 open. But S178(b) is a real divergence on the checker's side, not a gap in the table. 11 lets of core.ktt are still not exported.**

## What is fixed

- Each item now records its grpd₁ datum (`item_datum`), and the export puts it back before the item (`set_datum`). So the datum-route items of S176(b) are exported: vignette 74 now exports its use₁-at-level-2 checks.
- `datum_inv_built` gives the variable's Inv as the derivation from the datum (`grpd1_inv`, `grpd2_inv`) where the elaborator keeps the names c⟨t⟩, d⟨t⟩. That is the same derivation `kcheck` checked, so it is the right thing to export.
- The opaque files (nat-base 7/7 lets, add-v1 4/4, add-v2 4/4) are listed. client.ktt's lets are exported by its importers: 6 from vignette 19.
- Of the 8 dead constant parses, 6 are gone. Two `String::from("").split` remain in `acbca.rs` near 8819 and 8825. Small.

## Not fixed: 11 of core.ktt's 19 lets

`cross-check.sh` now runs `src/core.ktt` as a file. But run alone it fails: "a symbol is declared by the checker (src/core.ktt), not by a user", then "unknown name 'id'", "'prod0'", "'comp'". Only 8 lets get through: I, Top, bang, to_bang, top_eq, Point, Tensor and at_arrows. **proj1, proj2, Times, pairing, can, mixed, src_mixed, tgt_mixed, Mix, Core and incl are still never exported.** The script's comment says a file that `kcheck` fails on "is reported by the corpus check", but the corpus check does not run core.ktt. **Repair:** export core's lets through an importer (as `--rocq-imported-lets` does for client.ktt), not as a standalone file.

## S178(a): the 14 TYPE mismatches

I reproduced the ones in vignette 74 (:109–111, :116–118). Each argument has an ≡-type whose end is an explicit coherence, where the head's type, computed by the table, has `con{pt coh…}`. This is very likely the S160 translation, not a problem with the datum. `kcheck` has one coherence `mvi` for mv(c[i]; κ₀, κ₁). The table writes it with (con) for j ≥ 1, as the sheet does. `RExport::at_arrow` translates `mvi` only when its third cell argument is the interval's `Up(3)`, and otherwise returns `None`. The `mvi` is then exported as an ordinary coherence, and the table builds the head's type with con. The level-2 datum route (`grpd2_inv`, through the cell after I) is the first exported use of mv at j ≥ 1 that is not at `Up(3)`. I did not instrument it, so this is a strong hypothesis, not a proof. **So `datum_inv_built` is a faithful export. The mismatch is in the translation of mv.** The check: export one item with the `at_arrow` condition relaxed, and see whether the TYPE disappears.

## S178(b): vignette 163, a real divergence

Take `GT` (163:70): context (x, y, f, g, b, b₂ : f →[0] g, f₁, P : f ≡ f₁, g₁, Q : g ≡ g₁, W, W₂ : f₁ →[0] g₁, T : W → W₂, X : cj(P, Q, b) ≡ W, X₂ : cj(P, Q, b₂) ≡ W₂), type b → b₂. Contract P, Q, X and X₂ as §4 says. What is left is (x, y, f, g, b, b₂, T : cj(refl, refl, b) → cj(refl, refl, b₂)). That is **not a pasting context**: T's ends are composites, not variables. The sheet (§2, (coh), *Operation-free*) says: "If Δ has cells of type ≡, they are contracted first (§4), and Δ ⊢ps is asked of what is left." So the table is right to refuse. `kcheck` accepts because it reads cj(refl, refl, b) as b, its value in SC, before it asks ⊢ps.

That identification holds only up to a (con-β) cell. So `kcheck`'s rule is (coh) composed with (con-β) cells. It is probably admissible, but it is not the sheet's rule. Rule 14 puts the burden on the addition. Either `kcheck` refuses these (and vignette 163 is rewritten with the (con-β) cells), or the sheet gets a stated, derived rule for it. The difference matters for the results of 163, "automorphisms of the generic arrow are trivial". It is on main already, and S176 did not cause it.

## Merge with S178 open?

Yes. Skipping those items would hide a real divergence, and exporting them is what found it. But the 24 items should go into `rocq/Tests/replay-known.txt` with the reason "S178". Otherwise `cross-check.sh` exits non-zero on main, and a new difference would no longer stand out. The listing is the file's purpose, and its header says a listed item fails the check once it agrees, so it cannot go stale.

## Open items

- core.ktt's 11 unexported lets: add to S176 or S178. Owner: the checker thread.
- S178(a): test the `mvi` translation hypothesis.
- S178(b): `kcheck` asks ⊢ps of the contracted context only after it reads values. Refuse, or put a derived rule on the sheet.
- List the 24 items in replay-known.
