# Correction to our answer on nested structures over Core

*To the formalization team, 2026-12-30. Send this only if the first version of the answer was sent before. The second version of `nested-structures-over-core-answer.md` contains all of it.*

The rule and the change to `cov_form` and `cov_step` stay the same. Three points of the text change.

1. **`cov_form` is wider than the rule, and the text did not say so.** It does not ask the nested signature Δ′ for `over_core` and `sliced`. So it lets a nested carrier over an object B that is no Core, and over ⋆, pass. The term is still refused, because the side condition of (form) at Δ′ itself fails. The patch now contains a test for this, `Tests/NestedCoreSignatures.v`: the placement of Δ passes, and the check of the term stops at Δ′. Please do not add `sliced` to `cov_form` with the entries around Δ′ as places. The motive for S(h) gives the carriers B without their projections, so your example would then be refused again.

2. **Row 3 of the table (another Core around).** There Core(Y) is an ordinary base of T, and T is not over ⋆. So a : S → T may lie over any map S → Core(Y) given over the earlier entries (§6, *Carriers over a base*). If T is over ⋆ too, §8 applies. Then S needs its projection to Core(Y) and has none, and the signature is refused. We ran both cases in both checkers.
   In the same way there is no separate exception inside a term U(Ψ) over Core(Z). A source there needs its projection to Core(Z), by `lies_over`. Read the last sentence of the new text for sheet §6 so: "Inside a term U(Ψ), and in a signature over Core(Z) and ⋆, a source also needs its projection to Core(Z) (§8)."

3. **Option 1.** We said that it also leaves a gap at (mor). We had not run this, and we take it back. The reason against option 1 is that it refuses rows 2 and 3, which the sheet allows.

One condition was missing in the argument for S(h): the map w that an entry f : T → V lies over is a term over the entries of Δ, so (nat) applies to it. This always holds.
