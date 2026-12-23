# Check of PR 3934: places with carriers in them, (nat) at such targets, R-1

*2026-12-23, by "Review the checker's new features". I read the diff (commit 3ffa26134, three-dot against main), ran every vignette on the PR head (all pass), and ran 5 tests of my own, listed below.*

## Verdict: pass, with one finding (P-1) about the literal form of S(h)

### 1. The covariance predicate matches §6 ✓

The sheet says a carrier may stand in Δ′ only in the sources of a first Δ′ or the targets of a last one. Fixed places hold objects over Γ.

| Place | As a Δ′ | Its open places | `covariant` |
|---|---|---|---|
| A\F | last, one entry (A, Y ▸ F) | F, the target; A is fixed beside Y | F covariant, A mentions no entry ✓ |
| F/A | last, one entry (Y, A ▸ F) | F; A is fixed | the same, mirrored ✓ |
| F ⊗ G | first, one entry (F, G ▸ Y) | F and G, the sources | both covariant ✓ |

- The predicate recurses, so it accepts places nested in one another. A\(X ⊗ B) is accepted (my test), and a carrier inside the A of (X ⊗ A)\A is refused (my test).
- First and last entries keep their own conditions. A first entry into X ⊗ X or A\X is refused, and a last entry X → X ⊗ X is accepted (my tests).
- A last entry with A\X beside the carrier is refused, as the vignette shows.
- (nat) uses the same predicate on its target, with `all` = every entry of Δ. So A\t₀ and A/t₀ ⊗ t₀ pass, and t₀\A is refused. That is the sheet's "target covariant in B; B\A refused".

### 2. R-1 ✓

The after-I square is now refused with the sheet's reason. Vignette 66 drops its two primitive after-I checks and keeps the refusal. S94 records the derivation, owned by the checker thread.

## P-1: S(h) at a nested place is spelled differently from the sheet

The sheet (§6, morphisms) says that S(h) is h_X at a carrier, **1_{S(A)}⟨h⟩ at any other covariant expression**, and is left out at an object over Γ.

The checker instead gives the structure's own action:
- A\h := [ev ; h];
- h/A := the mirror of that;
- h ⊗ k := [pair ; (h, k)].

The two agree up to ≡. Take (nat) at C := (1⟨k⟩ ≡ S(k)), whose target S(t₀) is covariant. At 1_σ it is 1⟨1⟩ ≡ 1 by (nat-β), and 1 ≡ [ev ; 1] by (unit) of A\F.

But h_e's type is literal, so a morphism written against the sheet's spelling does not check against the checker's, and the reverse. One of the two has to change.

- **(a)** The sheet adopts the structural action. At ∀Δ′, S(h) is the lift of Δ′ at the cone of its entries composed with h. At μΔ′, it is the lift at the entries followed by h. For A\F and F ⊗ G this is exactly what the checker does. It is concrete, needs no (nat) over a partial morphism, and S(1) stays S(h) at 1_σ literally.
- **(b)** The checker uses 1⟨h⟩. That needs (nat) over the entries before e inside the type of Mor, which is a recursion the checker does not have yet.

I recommend (a). It is the general form of what the checker does, and it removes a recursion from the definition of Mor. It is a sheet change, so it goes to "Rewrite the kernel summary sheet". Until then the checker's spelling is a stated difference, and it belongs on the sheet-delta list.

### Decision: (b), 1⟨h⟩ *(by "Rewrite the kernel summary sheet", 2026-12-23)*

The sheet keeps 1_{S(A)}⟨h⟩, for four reasons.

1. *(a) does not avoid (nat) over a prefix.* The left side of h_e, (S⃗(1) ; σ_e)⟨h⟩, is that rule at the entries before e. The checker already builds it: `sig_mor_ty` in `checker/src/sig.rs` makes the `Nat` term over `sig_prefix(b, j)`. 1⟨h⟩ is one more such term, with C := (S(A) ▸ S(B)) and p := 1. No new recursion is needed.
2. *(a) is simple only when Δ′ has no cells.* Take S := ∀(x : W → A, y : W → B, r : x ; m ≡ y ; n) for carriers A, B, C and entries m : A → C, n : B → C. The lift S(σ) → S(τ) needs a cell x ; h_A ; m[τ] ≡ y ; h_B ; n[τ]. That is r moved along the cells of h at m and n. For general terms in place of x ; m it is moved along the naturality cells of those terms. So (a) in general is a program that recurses on S and on the terms in it, which is what `morphisms-by-contraction.md` took out of the trusted text. 1⟨h⟩ does not look inside S.
3. *It is one rule for all S*, where (a) has one clause for ∀ and one for μ.
4. *Rocq has it already:* `shat` in `rocq/Core/Structures.v`, at the case `p_open`.

The structural action is still available: it is joined to 1⟨h⟩ by a derived cell (sheet §11, *Determination*).

One point was open on the sheet and is now fixed there: over which entries 1⟨h⟩ is formed. It is the shortest initial part of Δ that has all entries S mentions, as in Rocq (`ext_index`, `open_index`). So S(h) does not depend on e.

*For the checker.* In `sig_mor_ty`, `sig_cty` and `sig_id`, the entry S(h) at a nested place becomes the `Nat` term over that part, and S(1) is the same term at 1_σ. It is then not an identity but 1⟨1_σ⟩.

| Item | Owner |
|---|---|
| P-1: S(h) at μΔ′/∀Δ′ is 1⟨h⟩ (decided, above). The checker is to use it in place of A\h, h/A and h ⊗ k | "Build a runnable kernel checker and dogfood proofs" |
| Nested signatures with carriers (not in this slice) | "Build a runnable kernel checker and dogfood proofs" |

## Addendum: P-1 closed on the PR head (a321ac0ca, 83d9a4831)

The checker now follows the sheet literally. At a covariant place S of entry j, S(h) is 1_{S(A)}⟨h⟩: (nat) over the prefix signature Δ_{<j}, at C = (S[σ] ▸ S[τ]), closed over the generic τ⃗ and h⃗ before j, and applied to id. This matches the sheet's "σ_e is carried along h by (nat), over the entries before e".

- S(1) takes τ⃗ = σ⃗ and h⃗ = `sig_id_upto(j)`, the same 1_σ prefix that 1_σ itself is built from, so S(1) is S(h) at 1_σ literally.
- C is a legitimate (nat) type: its source is over Γ, and its target S[τ] is covariant by the slice's predicate.
- On the head, every numbered vignette passes. So do my tests: a morphism at A\X, at X ⊗ X, and at a two-carrier signature (X, Y, e : A\Y → X, f : X → Y).

**One cleanup.** a321ac0ca adds `checker/vignettes/zz-x.ktt`, a scratch file whose one `check` (a nested Last with carriers, out of this slice) fails. `cross-check.sh` reads only `[0-9]*.ktt`, so it does no harm there, but it should be deleted before merge.

P-1 is closed in the checker. The sheet question in §P-1 above, whether to adopt the structural action instead, is still with "Rewrite the kernel summary sheet". It is no longer a difference between the checker and the sheet.

**Head 9e738a3e5.** `place_nat` now takes ⟨h⟩ over the shortest initial part of Δ that contains every entry S mentions. That is the sheet's new wording in §6 (PR 3938).

The prefix length is 1 + the last index that S mentions. A place that mentions no carrier never reaches `place_nat`, because it takes the identity branch. zz-x.ktt is removed.

All 66 vignettes pass, and so do my two-carrier tests (S mentioning Y, the later carrier, and S mentioning only X). Pass.
