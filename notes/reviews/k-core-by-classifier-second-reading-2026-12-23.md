# Second reading of `k-core-by-classifier.md`: the (∞,k)-core for k ≥ 2

*2026-12-23, by "Prove the whole kernel sound", at the coordinator's request. I read the note as on main, including §4.1, which is new and was unread, against sheet §§6, 7 and 11 with the new Core (S122). The first reading is `k-core-by-classifier-check-2026-12-23.md`. I was asked to press on Lemma G as corrected, and on the induction from k = 1. Argument level. f ; g is f first.*

## Verdict

**The theorem holds.** The induction from k = 1 goes through with the new Core. §4.1, the counterexample over a base, is correct. **Lemma G ⇐ has one gap in its justification.** The conclusion stands, and the repair uses only rules already on the sheet (P-1). There are two smaller precisions (P-2, P-3).

| Point | Verdict |
|---|---|
| Lemma F | holds. P-2: cite Theorem C′ at Dʲ, not Theorem 1 at I |
| Lemma G ⇒ | holds |
| Lemma G ⇐ | **gap in the justification (P-1)**. The pullback formula for R([Dᵏ, T]) is shown only on points from a groupoid W, but Lemma F needs R(σ) invertible as a map of objects. Repaired by the two-sided fibration [I, T] → T² |
| The induction, base m = 1 with the new Core | holds (§2) |
| T_m of a family over a groupoid is fibrewise | holds; it should be written out (§2) |
| Props. 1, 2, Lemma P | hold |
| §4.1, no last structure over a general base | **holds**, first reading (§3) |
| Hidden use of a k-core or of the removed clause | none found |

## 1. Lemma G

**⇒** is restriction along C(T)² → T², and it holds.

**⇐: the gap (P-1).** The proof applies Lemma F to σ : [Dᵐ, T] → [Dᵏ, T]. Lemma F needs C(σ) invertible, and **R(σ) invertible as a map of objects**. Its own proof uses R(f) on the probes V ⊗ D_n for groupoids V, through Cell(Z) over suc n = Core([D_n, R(Z)]). Those probes are not groupoids.

The note computes R([Dᵏ, T]) by saying what an arrow between two k-cells is "over a groupoid", that is, on maps out of W ⊗ I ⊗ Dᵏ with W a groupoid. On such probes the decomposition into (u, v, Φ) is clear. For a general W, the two ends u, v : W ⊗ I → T are arbitrary families of arrows. Then "a map W ⊗ (I ⊗ Dᵐ) → R(T) over (x, y′)" does not follow just from the shape of W ⊗ I ⊗ ΣDᵐ.

**Repair.** The decomposition holds for every W, by the fibration property of [I, T] → T × T:
- cod is a cocartesian fibration, by (DJ-cocart_L);
- dom is a cartesian one, by its dual;
- base change and composites of fibrations are available (sheet §11).

A cell of [I, T] lying over (u, v) in T² is then the same as a cell in the fibre over (x, y′) between the two transports, u ; t′ and t ; v. This is the lift property, which Fib states at a generic apex W, so it holds at every W.

Apply it once to the A = Dᵐ direction:
```
R([ΣDᵐ, T])  ≃  { t, t′ : [Dᵐ, R(T)],  u, v : R(T),  Φ : [I ⊗ Dᵐ, R(T)] over (x, y′),  ∂Φ = (t ; v, u ; t′) }
```
This is an equivalence of objects. Then R(σ) is the pullback of the σ of R(T), of [I, σ] and of identities, as the note says. So it is invertible. No new input is used: (DJ-cocart_L), base change and the derived lift property are all on the sheet.

**P-3.** As displayed, the formula leaves out the endpoints t and t′. "The pullback of R(T)² and [I ⊗ Dᵐ, R(T)] over [Dᵐ, R(T)]²" has to include [Dᵐ, R(T)]² × R(T)² mapping by (t, t′, u, v) ↦ (t ; v, u ; t′), as above. With that, σ acts by (σt, σt′, u, v, [I, σ]Φ), and the composition commutes with σ by naturality.

**C-1 (order) is right.** Maps W → [K, Z] are (W, K ▸ Z). So an arrow of [Dᵏ, T] is (I, Dᵏ ▸ T), and its hom part is I ⊗ Dᵐ, with I on the left. The first reading's check at A = ⊤ (the lax square) and A = I (the cylinder of D²) agrees with this. ✓

**P-2.** The C-3 footnote of Lemma F cites `signature-places.md` Theorem 1 for V ⊗ I ≃ V × I. It needs V ⊗ D_n ≃ V × D_n for every n. That is Theorem C′ of `groupoid-on-the-left.md` at W := ⟦D_n⟧, which needs no (C1′). Theorem 1 is only the case n = 1.

## 2. The induction from k = 1

- **Base m = 1** (k = 2): K := T₁(H) = Core(H), the new Core.
  - Property 1: Core(H) is a groupoid, by (core-grpd).
  - Property 2: a groupoid W has inverse data for can_W, by Theorem C′ at I. So (W, h) is a structure of Core's signature, and (lift) gives the factorisation. (unit) gives its uniqueness. ✓

  No use of the old universal property remains.
- **Fibrewise over a groupoid.** The note uses "K_{cc′} has the property of the Theorem for H_{cc′}, also when (c, c′) runs through a groupoid". This should be written out. Let H → C² be a family over a groupoid, and K = T_m(H), with the restriction K_{cc′} := K ×_{C²} (c, c′).
  - K_{cc′} is `grpd_m`, as a limit of `grpd_m` objects: K, a point, and the groupoid C².
  - K_{cc′} → H_{cc′} is monic, by base change.
  - A `grpd_m` object W with a map to H_{cc′} maps to H, so it factors through K, and that factorisation lies over (c, c′).

  So K_{cc′} = T_m(H_{cc′}). The same holds with a groupoid of parameters in place of the point (c, c′). ✓
- **Other inputs.** The classifier B and λ (`directed-classifier.md`), (cells) and (img) use Core only through "Core(Y) is a groupoid" and "maps from groupoids factor". Both are (core-grpd) with (lift) for the new Core. Lemma P uses the homs of ΣW from descent at →, which does not mention Core. ✓

## 3. §4.1: no last structure over a general base (first reading)

The k = 1 proof:
- B is the walking retract (b ; b′ ≡ 1_0), and Y is the free composable pair f : x → y, g : y → z, over b and b′.
- (I, b) and (I, b′) have the relative datum, because the only arrows of I over identities are identities. So f and g lift to X.
- ⊤ has the datum, so the lifts of y are unique up to an invertible cell e, and that cell maps to 1_y.
- So f̃ ; e ; g̃ lies over f ; g, and over b ; b′ ≡ 1 in B. By the datum of X it is invertible, so f ; g is invertible in Y. It is not, since Y is free.

✓ The suspension argument for k ≥ 2 has the same shape. This confirms what my check of `signature-places.md` §2.4 said in passing: there is no relative form of §3, and a relative `grpd_k` datum on a last carrier would be unsound. The reason is that it is not closed under colimits. That is the same test as for `trunc n`.

## 4. No circle, and what rests on it

I followed the table of §4 of the note. `grpd_j` with j ≥ 2 occurs only as a property of given objects. No last signature with a `grpd_k` entry is used, and Core enters only through (core-grpd) and (lift).

The rows that rest on (k-core): "the (∞,k)-core for k ≥ 2" and "colimits and localisations of (∞,k)-categories". They now rest on (img), (cells), (prod), (arrow) (which gives the old (tensor)), and both cases of descent. Lemma G cites (tensor), which is now derived from (arrow). That is fine.

## Items

| Item | Owner |
|---|---|
| P-1, P-2, P-3, and the fibrewise paragraph of §2, written into the note | "Check the strict inner interchange proof", which wrote it |
| `kernel-soundness.md` S.2 and `kernel-coverage.md`: (k-core) read twice | this thread, with this PR |
