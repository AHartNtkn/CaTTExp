# Nested structures over Core as targets of (nat): the rule for Definition 11

*Answer to the formalization team, 2026-12-30, second version. It is about `Tests/CoreSliceLiftCounterexample.v` at `fb6578eb7`. Your counterexample is right.*

## 1. The rule

> **A nested signature Δ′ is first or last by itself.** An expression μΔ′ or ∀Δ′ is covariant if Δ′ is first or last, with the carriers around it in its open places only. Δ′ may be a signature over Core(Z′), for any Z′ over Γ. It does not matter whether the signature Δ around it is over the same Core, over another one, or over none.
>
> The target of C in an ordinary (nat) motive is such an expression, and so is a source or a target of an entry. It is one notion for all of them.

Two other conditions stay as they are, and they are not part of this notion:

- **Formation.** The object μΔ′ is formed by its own (form), so Δ′ has to satisfy `first_or_last` in the context that holds the entries around it. There Δ′ is an ordinary signature, or one over Core(Z′) with `over_core` and `sliced`.
- **Sources inside a term U(Ψ) over Core(Z), or in a signature over Core(Z) and ⋆.** By §8 each of them needs its projection to Core(Z) (`lies_over`). A nested signature over another Core has none, so it is refused there by this clause and not by covariance.

## 2. The change in Rocq

`displayed_maps` does not change. Base `None` is right there, since C is not inside a term U(Ψ). The error is one step below, in `cov_form`. It hands the base of Δ down to Δ′, so Δ′ can be over Core only if Δ is. In `Kernel/Places.v`:

```coq
| cov_form vis hid bz b P i m : carrier_at (entries P) (sg_size P - 1 - i) -> i < sg_size P ->
    m = match dir_of P with First => FirstOnly | Last => LastOnly end ->
    b = bz \/ bz = None ->
    placed m vis hid b P -> cov vis hid bz (gen P i)
```

In `cov_step` of `Checker/Check.v`, the test of `gen P i` becomes:

```coq
(let m := match dir_of P with First => FirstOnly | Last => LastOnly end in
  check_placed previous m vis hid bz P ||
  match bz with None => check_placed previous m vis hid (Some top) P | Some _ => false end)
```

`Some top` stands for every Z′. The base `None` occurs only outside of terms U(Ψ), where `hid` is empty. There a base Z′ is over Γ, and Core(Z′) and the constant values are fixed objects by `fixed_over` already.

**`cov_form` alone is wider than the rule, and this is intended.** It does not ask Δ′ for `over_core` and `sliced`. For example, it lets a nested carrier over any object B over Γ and over ⋆ pass. Such a term is still refused, because the side condition of (form) at Δ′ itself fails (§4, row 6). So no judgment that the sheet refuses becomes derivable by this. Please do not add `sliced` to `cov_form` with the entries around Δ′ as places: in the motive for S(h) the carriers B are given without their projections, so your example would be refused again, and so would rows 2 and 3.

## 3. Why this rule

- **It is what the sheet says.** The grammar of §6 is F ::= K | X | μΔ′ | ∀Δ′ with "Δ′ first or last", and §8 says that a Ψ over Core(Z) with Z over Γ is a first signature over Γ for all rules. The condition on C refers to the same F. The Rocq rule had an extra premise.
- **No projection has to be compared.** The nested signature is checked by (form) when the type of C is formed. That check includes `over_core` and `sliced`. There the carrier T around it is a variable of the context, so it counts as fixed, and an entry f : T → V may lie over any map w : T → Core(Z′).
- **It is sound, and S(h) exists already.** Let h : σ → τ, and let Δ′ be first with an entry f : T → V over w. Here w is a term over the entries of Δ, as every map into Core(Z′) in Δ′ is, so (nat) applies to it. Then h_T ; f_τ is an entry over w_σ, because h_T ; w_τ ≡ w_σ. This is (nat) at a type with the fixed target Core(Z′). So μΔ′[τ] has a structure of Δ′[σ], and (lift) gives μΔ′[σ] → μΔ′[τ]. The families El of Δ′ do not change. For a last Δ′ the same works with its targets. This is an argument by hand, not a Rocq proof.
- **Theorem 6 needs it.** S(h) is typed at the motive (S(σ) ▸ S(τ)). So whatever is allowed as a source has to be allowed as the target of C. With one notion this holds by definition.

## 4. What is accepted and what is refused

Let In(Z, T, w) := μ(U over Core(Z) and over ⋆;  V over Core(Z);  f : T → V over w), for w : T → Core(Z). This is your inner signature. In each row S is the source of an entry a : S → T, and the target of the motive for S(h).

| Signature around S | S | Now | With the rule |
|---|---|---|---|
| T over Core(Z) by t (your example) | In(Z, T, t) | the signature is accepted, and the type of its lift is not | both accepted |
| T alone, with a point z₀ of Core(Z) over Γ | In(Z, T, ! ; z₀) | the signature is refused | both accepted |
| T over the base Core(Y), without ⋆, with a point z₀ of Core(Z) over Γ | In(Z, T, ! ; z₀) | the signature is refused | both accepted |
| T alone | a signature over Core(T) | refused | **refused**: Core(T) is not over Γ |
| T alone | ∀(W; g : (T, W ▸ Z)) | refused | **refused**: T stands in a closed place |
| T alone, or T over Z | U over Z and over ⋆, where Z is no Core | refused | **refused** by (form) at Δ′: a carrier has two bases only over a Core. The same Δ′ without ⋆ is accepted |
| T over Core(Y) and over ⋆, with a point z₀ | In(Z, T, ! ; z₀) | refused | **refused**: S has no projection to Core(Y) (§8) |
| T over Core(Z) and over ⋆ | In(Z, T, t) | accepted | accepted |

In row 3 the base Core(Y) is an ordinary base of T, an object over Γ (§6, *Carriers over a base*). There a : S → T may lie over any map S → Core(Y) given over the earlier entries, and `ordinary_signature` accepts Δ. The clauses of §8 apply only if a carrier is over ⋆ too, as in row 7.

## 5. The three options

1. **Allow a nested signature over the same Core as the recorded prefix, with its projections checked.** This repairs the counterexample but is too narrow. It keeps the wrong dependence on the signature around Δ′, so rows 2 and 3 stay refused, against the sheet.
2. **Also allow an ambient Core when the record ends before its projection.** This accepts the right terms for such prefixes, but as a second case. No second case is needed: Core(Z′) over Γ is always ambient, also in your example. The projection t matters only as the map w that f lies over, and the record contains it because S mentions it.
3. **Keep the motive rule and restrict the sources.** This is wrong. The sources are allowed by the sheet and have the action S(h), see §3. It would remove signatures only because a rule cannot type their morphisms.

## 6. What we ran

We made the change in a copy of your rules at `1f0a2a794`, and the same change in the native checker.

- All rows of §4 have the verdicts of the last column in both checkers. For rows 1 to 3 this includes the type of the lift at a, and in row 1 also at the cell after a. The test is `refl` at the lift, which needs its type. For row 6 the Rocq test is `Tests/NestedCoreSignatures.v` in the patch: the placement check of Δ passes, and the full check of the term stops at the side condition of Δ′.
- With the present rules, the Rocq checker refuses these items of row 1 with a failed `j_natural`, as your proof says.
- On 23 vignettes about signatures, families, Core and universes, Rocq gives the same verdicts as before: 2,154 accepted, 82 refused, 4 without an answer in 20 seconds. In the native checker this rule changes no verdict on its 176 vignettes. (To take row 1 at all, it first needed a repair of its own: it refused a map w : S → Core(Z) over Γ for most S, against §8 of the sheet. That is our error, not yours.)
- Your 23 quick test groups pass, and so do the slow groups 1, 4 and 5.
- **Your proofs:** `PlaceChecks.v`, `PlacesAmbientPlacement.v`, `StructuredHiddenPlacement.v`, `UnfoldingPlacement.v` and `LastCommaCovariance.v` need one more case each, and we checked that this is enough. Then the audited proofs of Theorems 1, 2, 3, 5, 7 and 13 and of the parts of Theorem 6 compile again, and so does the soundness of the checker. The changes are in [`nested-structures-over-core.patch`](nested-structures-over-core.patch). Use them or not, as you like. `RelativePlacementTransport.v` needs its frame for a base b other than `bz`. We did not do that, so the 73 files that wait for it are not checked. The groupoid clause of Theorem 25 is among them.
- `CoreSliceLiftCounterexample.v` should then fail to compile. Please turn it into a positive test, and keep rows 4 to 7 as refused tests.

## 7. Text of the sheet and of the list

*Sheet §6, after "The condition":* "Δ′ is first or last by itself. So it may be a signature over Core(Z′) (§8) with Z′ over Γ, whether Δ is over the same Core, over another one or over none. This holds for the sources and targets of entries and for the target of C in (nat). Inside a term U(Ψ), and in a signature over Core(Z) and ⋆, a source also needs its projection to Core(Z) (§8)."

*List, Def 11 (mor),* after "the target is a covariant expression in the carriers B": "(the same notion as for the sources and targets of entries, Def 13)".

*List, Def 13,* after "with nested signatures to any depth": the sheet's sentence above.

These changes are made in `spec/kernel-summary.md` and `complete-rocq-formalization.md`. Theorems 4 and 6 stay as they are stated.
