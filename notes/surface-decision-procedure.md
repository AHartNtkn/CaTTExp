# Deciding ≈, and turning a ≈-step into the cell the elaborator inserts

*2026-12-23, thread "Settle what the surface may identify", at the coordinator's request. Ledger S66. The algorithm that goes with `surface-faithfulness.md` §1, and a prototype in the native checker (`checker/src/approx.rs`, pragma `-- kcheck: surface`), run on real proofs (vignettes 49 and 50). The prototype is for the kernel the checker implements today, with arrows only; §2 says what changes for cells of type ≡.*

## 0. In short

- **Deciding ≈.** Read every term as a word over atoms, and compare normal forms. The normal form is (NF′) of `rocq/Surface/NormalForm.v`, ported line by line, so the two machine-checked facts carry over: words equal by (A), (U), (D₀) have literally one normal form (`nf_equal`), and typed words with one normal form are equal (`equal_iff_nf`).
- **Inserting.** At a mismatch, the elaborator closes the gap only if the two ends have one normal form. It closes it with **one coherence**, over the generalisation of the two ends, and moves lower-dimensional gaps by whiskering, or under a binder by Λ on cells.
- **Definitions** are used by name. An opaque name is an atom with the normal forms of its arguments. It is never unfolded for a comparison, and its body's normal form is never computed. Transparent `let`s are shared by hash-consing, and the normal form of each node is computed once.
- **Dogfood.** The pentagon, the triangle and associator naturality are checked as identities. A lemma stated at one bracketing is used at another. Vignette 5, associativity of addition on ℕ by Freyd's argument, goes through with **all seven** of its written associators and unitors removed. Interchange is refused, as it must be.
- **Where a user still writes something:** interchange, by design. And one gap of the prototype: an opaque name or a former applied to rebracketed arguments. That is ≈ by congruence, but the checker cannot yet produce the cell (§4).

## 1. The normal form

### 1.1 Terms as words

| Term | Read as |
|---|---|
| a variable | an atom |
| an operation-case head whose pasting context is **linear** | the word of its pasting, with the words of its arguments put in |
| a coherence-case head whose generic ends have one normal form over its own context | the identity on its source: clause (ii), decided before σ |
| an opaque name o[σ] | the atom (o, normal forms of σ) |
| Λ(W; c) over an initial model | the atom (Λ, normal form of W, normal form of c at the generic model): congruence under the binder |
| an operation-case head that is not linear, a coherence with different generic ends (an interchanger) | an atom, compared by its head literally and by the normal forms of its arguments |
| any other former | an atom, compared **literally** in the prototype (`reviews/approx-port-check-2026-12-23.md`, N-2). Congruence in a former's arguments is ≈, but the prototype does not decide it yet: item 1 of §5 |

*Linear.* `NormalForm.v` composes a p-cell and a q-cell along min(p, q) − 1. A pasting context is read as a word when every composite along dimension d in it has at most one factor above d + 1. So comp, comp3, vcomp, vcomp3, the whiskers, and every unbiased composite of that shape are words, and comp3(f, g, h) ≈ comp(comp(f, g), h). The horizontal composite of two 2-cells is not linear: it is its own operation, and identifying it with either layering would be interchange. The test is a recursion on the pasting tree, the same as the strict normal form in `fill.rs`, with a check on the dimensions at each composite.

*Clause (ii).* A coherence-case head is trivial when its two ends, read over its own context with the entries as generic atoms, have one normal form. This is computed once per head. The interchanger, whose generic ends are a;g · f′;b and f;b · a;g′, is an atom. The associator, unitors, the pentagon, the triangle, and the naturality of the associator are identities.

### 1.2 Cost and definitions

- The normal form is memoised per hash-consed term node. A `let` used many times at the same arguments is one node, so its normal form is computed once.
- *Opaque names* are atoms. A proof that uses a large opaque lemma at ≈ arguments compares the arguments, never the body.
- *A cache that is not worth it.* A `let` body's normal form can be computed once at its parameters, and the values of the arguments put in. This was built and measured (2026-12-30). It gave the same normal form as the direct computation at all 146,336 instances of a `let` in the vignettes, all read with the strict surface on. It saved no time on the files measured. On a file made for it, with 400 instances of a body of 150 associator pairs, it saved a fifth. The reason is that the kernel term of the instance has to be built and checked anyway, and it has the same size. So the checker does not have it.

## 2. For the kernel with cells of type ≡

1. **One normal form for both sorts.** A word w of cells of type ≡ is read through its arrow |w|. By "two cells with one arrow" (check, §5), w ≈ w′ iff |w| ≈ |w′|. So the normal form of w is that of |w|, with |c| an atom for each atomic c. (u) and (i≡) then hold by construction: |refl_t| is read as 1_t, |c · d| as |c| ; |d|, and |f ▷ c| as f ▷ |c|. Mixed whiskers are composites of a 1-cell word with a cell, as in §1.1.
2. **Clause (ii) with its two conditions.** A coherence over Δ accepted through the pattern (Θ, A₀) is trivial when its generic ends have one normal form over Δ **and** u₀, v₀ have one over Θ. Both are computed once per head. The self-braiding χ(α, |α|) fails the second test, so it stays an atom.
3. **Mixed coherences** are atoms by head and arguments, as in §1.1. c⁻¹ is one.
4. **Inserting.** The gap at the top is one coherence at type u ≡ v (or u → v). Lower gaps are moved by mv, the one generic moving coherence per dimension of chapter 9 §9.3, instead of by whiskering. Gaps in an atom's arguments are moved by the derived induction, a single instance of (coh). So every gap is closed by a fixed number of coherences, with no search.

## 3. From a ≈-step to the inserted cell

The inserter (`checker/src/insert.rs`) already produces the cells. The new part is the gate: it acts only when the two ends have one normal form. A gap the kernel would close but ≈ does not, such as an interchanger in its allowed direction, is reported with both normal forms.

| Where the gap is | What is inserted |
|---|---|
| at the top boundary of a term's type | one coherence p : s′ → s, or q : u → u′, composed on |
| one or more levels down | whiskered by the coherence at the lowest level where the boundaries differ, then again at the next level (Theorem B's recursion). For ≡, mv |
| between a head's arguments | the argument is coerced to the boundary that the earlier ones fix |
| between a `let`'s arguments (*new*) | implicit parameters match up to ≈. The first occurrence fixes the parameter, and later arguments are coerced to it |
| under a binder, Λ(W; c) against Λ(W; c′) (*new*) | Λ on cells of the cell c ⇝ c′ at the generic model (row (b) of `surface-faithfulness.md` §3.2) |
| inside an opaque name or a former's argument | the action of the atom along the cell, row (a): (con) at ≡, one argument at a time (`gap.rs`, 2026-12-30; `surface-producers.md` §6) |

Each inserted cell is an ordinary kernel term, and the kernel re-checks it. The inserter is untrusted (`notes/trust-policy.md`).

## 4. Results on real proofs

All 51 vignettes still pass. The existing insertion vignettes, run under the gate, are refused only at interchangers.

| Proof | Written by the user | Result |
|---|---|---|
| vertical composite across (f ; g) ; h and f ; (g ; h) | vcomp(a, b) | ≈, one associator inserted |
| f ◁ a at a cell between composites | whiskL(f, a) | ≈ |
| units on both sides, a whisker by a composite, comp3 against comp ∘ comp | the cell itself | ≈ |
| vertical associativity, and (D₀) at 2-cells | the cell, id3 | ≈ |
| the pentagon, the triangle, associator naturality | an identity 3-cell | ≈. Each is a coherence between coherences that (ii) makes identities |
| a lemma about (p ; q) ; (r ; s) used at p ; (q ; (r ; s)) | the lemma | ≈ |
| an interchanger at a rebracketed argument | ich(a, b ▷ k) | the interchanger is written. The rebracketing around it is inserted |
| an interchanger atom at ≈ arguments | the cell | ≈ by congruence, closed by one coherence |
| a `let` with implicit arguments that meet at two bracketings | lem(a, b) | ≈. *Was refused before, fixed* |
| **vignette 5, associativity of addition on ℕ** (vignette 50) | the proof with all 7 associators and unitors removed, one of them under Λ | ≈. *The one under Λ was refused before, fixed* |
| interchange, in its allowed direction | id3 | **refused**, with both normal forms. The user writes ich |
| an opaque name at rebracketed arguments | the cell | ≈. *Was refused before 2026-12-30, fixed* (vignettes 49 and 215) |

**Where a user still writes something:**
1. *Interchange,* also with an invertible factor. By design.
2. ~~*An opaque name or a former at ≈ arguments.*~~ Done 2026-12-30: the comparison is a congruence by (con) at ≡, and later arguments that depend on the changed one are moved along (`surface-producers.md` §6). An *object* whose index is rebracketed still needs a map, which is not inserted (row 4 of §5).
3. *Whisker distribution in a signature entry of dimension ≥ 3.* The spec has the elaborator insert the re-indexing. The checker does not do this yet. No vignette needs it.

Nothing else in the vignettes needed a written associator.

## 5. Open, with owners

| # | Item | Owner |
|---|---|---|
| 1 | The atom action (row (a)) in the inserter, for opaque names and formers | **done** 2026-12-30, by (con) at ≡ (`checker/src/gap.rs`, vignettes 49 and 215) |
| 2 | §2 in the checker, with cells of type ≡ and clause (ii)'s pattern condition | **done** 2026-12-30 (`approx.rs`): cells of type ≡ are read through their arrows, and a coherence is an identity if its ends agree after its contraction |
| 3 | A `let` body's normal form computed once at its parameters (§1.2) | **done** 2026-12-30: built, measured, and left out, since it saves no time |
| 4 | The inserted re-indexing for signatures: a map between two objects whose indexes are ≈ | **done** 2026-12-30 (`checker/src/indexnf.rs`, vignette 244, `surface-producers.md` §6): one kernel object where the boundaries can be put in normal form, and an inserted map elsewhere |
| 5 | A reading of `approx.rs` against `NormalForm.v` (the port), and of the linearity test | **done**: `reviews/approx-port-check-2026-12-23.md`, faithful; N-1 (early exit) and N-2 (formers literal) are done (2026-12-30): the arguments of a former are compared by their normal forms |
