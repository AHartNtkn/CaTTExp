# Review of PR 4625: truncation from homs, over any base and for all levels at once

*2026-12-30, thread "Review the checker's new features". Read at head e79bca104. The author has since renamed 204-parallel-3-cells-over-a-base.ktt to 213 and changed nothing else. This is an independent reading of vignettes 204 (now 213) and 205–207, the opaque blocks added in 196, 197 and 200, the reworded `fail` items in 198 and 201, and §§1, 3 and 5 of `notes/truncation-from-homs-by-cubes.md`.*

**Verdict: it holds.** The four points I was asked to check are answered below. There is nothing to repair.

## 1. The hypotheses of cS1/mS1 against the note's theorem (vignette 205)

**The definition.** "The hom from u to v is `trunc 0` over L" is the pair of cells c and m at the last object W3(L, B, u, v) of triples (h : W → L, k : W → P₃(B), with the ends of k over h;u and h;v) (`W3`, `kk` in 213).
- `ceq` and `gq` read c and m back at every h : V → L. So the two cells say exactly (c) and (m) of the note for every h. The note's (c) is stated with one 2-cell, while the cell is stated with a parallel pair. `ceq` uses the pair (r, r), so the two readings agree.
- For L = ⊤ this is the datum of `trunc 0` on Hom_B(u, v), as the note says.

**The theorem.** `cS1` and `mS1` take:
- c and m for e over LW(K, W, q), the pairs of points of K over one point of W;
- E : P → [I, C], s : P → S, n : S → W;
- k₀, k₁ : P → K with w₀, w₁ : the ends of E ≡ kᵢ ; e;
- r₀, r₁ : kᵢ ; q ≡ s ; n.

They conclude c and m for E over LW(P, S, s). This is the note's theorem word for word, and its conclusion has the form of its hypothesis, so it can be repeated (206 does it twice). K, W, P and S are arbitrary objects. Nothing asks for a set as base.

The `fail` item at the end of 205 is refused as a type mismatch. It shows that the term needs both ends, not that the theorem fails with only one (the same remark as in my earlier reviews; it is harmless).

**Lemma 3 (`g3p`).** Parallel 3-cells over h are equal. This is vignette 191's proof (reviewed in PR 4617), run over h. New is the point of L over V ⊗ I, constant along I (`tvm`, `pcr`). Its statement is the one the note gives, and both checkers accept it.

## 2. The shift data of vignette 207

The data are:
- ρ : K₊ → [I, T], with k₀, k₁ : K₊ → K, w₀, w₁ (the ends of ρ are kᵢ ; e) and r₀, r₁ (kᵢ lie over the predecessor `kww`);
- λ : [I, T] → T with hl : ρ ; λ ≡ (the point) ; e;
- φf, φg, φa, φb on DD with hf, hg, hA, hB: the last pair of parallel 2-cells between images of λ lifts along λ.

**Is it real data?** It is data of T_{n+1} = [I, T_n] and assumes nothing about truncation. For the intended family T = Σₙ [Qₙ, C] over ℕ, λ is the inclusion [I, T] ≃ Σₙ T_{n+1} ↪ T. That inclusion is full on arrows and 2-cells because ℕ is a set: arrows of T lie over identities of ℕ. ρ is the inverse on points over a successor.

**Is the conclusion assumed?** None of the data mentions c, m, P₃ of T at a fixed level, or any cell of type ≡ between arrows of T. The only P₃ in them is the universal pair DD, and there only to say that λ lifts it. Fullness is all that `zC` and `zM` use: lift F and G (or α and β) to [I, T], apply `cRk`/`mRk` of 205 with W = N′, then push back along λ. Faithfulness is not needed and not assumed, which is correct.

## 3. sucC and sucM against indC and indM

- `indC` and `indM` take `c0'`, `m0'` (zero) and `cs`, `ms` (successor) over the object `QI` of points of ℕ at which (c) and (m) hold.
- In `cAll` and `mAll`, `cs` and `ms` are filled by `sucC` and `sucM`, built from the shift data and `stC`/`stM`.
- `c0'` and `m0'` stay hypotheses: they are (c) and (m) at the points over zero. So only zero is left open, as the note says.

The induction itself is recursion out of N (`nto`) and its uniqueness (`ntu`, `hIn`). That N is a set is used once, to read an arrow of N as a cell ≡ (`QI` is stated with an arrow f : e ; n → b ; ν, a comma object).

The `fail` items 118 ("zero is needed") and 119 are type-level refusals again.

## 4. §5's claim about ∀(q, Q ↓ W → C)

An arrow of [Q, C] over k is a map from the walking arrow, so W = I with q constant at k. Then Q ↓ I is the pullback of Q → ℕ along I → ℕ, which is I × Q_k: the cartesian product, since ↓ is a pullback (the sheet's §8). T needs maps out of I ⊗ Q_k. So the claim reads right, and the candidate W ⊗_ℕ Q is the natural repair. It stays open and is correctly listed as left (item 1), together with (fill) in the native checker, the side of the cubes, and n ≥ 2.

## The rest of the diff

- **§1 of the note** now says that (cubes) reads the cubes at every groupoid G, so step 1 is needed over a groupoid base, and that the induction over k is "for all C at once". These were two of my precisions on PR 4621.
- **The opaque blocks** in 196, 197, 200, 204 and 205 only wrap existing `let`s. Their statements are checked unchanged, and only the export shares the bodies. The export of 201 went from more than 12 GB to 360 MB, as the README says.
- **The fail items of 198 and 201** are reworded to "the term needs …". That matches what they show.
- **open-issues.md S94** is updated consistently.

## Runs

- **Native** (this head): 196 (13 items), 197 (13), 198 (16), 200 (14), 204 (17), 205 (18), 206 (18), 207 (20), all as expected.
- **Rocq** (`cross-check.sh`, 300 s per item, 3 GB): vignettes 204–207 together give 2,807 items accepted by both, 16 refused by both, no difference and none without an answer.
- 201 was not re-run here. The author reports it accepted after the opaque change.
