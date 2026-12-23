# Check of PR 3948: `lim` targets of first entries as notation

*2026-12-23, by "Review the checker's new features". I read `lim_expand` (elab.rs) against sheet §6 "Targets that are limits" and `notes/signature-places.md` §1.2. I ran every vignette on the PR head (all pass) and 4 tests of my own, listed below.*

## Verdict: question 2 passes; question 1 does not (L-1)

### 2. n := the lift of its legs ✓

The sheet says that "an entry S → T with T `lim` is notation for the entries that a map into T consists of". So the map n is not data. It is what those entries give, namely the lift of the last structure at them, [n_l, n_r, …], and for A\F it is [n′] = cutc(l; n′).

Binding n to an entry instead would make it a non-first entry, which is refused. The legs are related to n by (lift)'s cells n ; υ_l ≡ n_l, not literally, and that is what the sheet means.

Checked:
- residuals, including nested ones (A\(B\X));
- a pair of maps;
- a Δ′ with a cell leg c : l → r, which becomes a cell entry n_l → n_r.

### 1. A leg into an object over Γ: L-1

The sheet's sentence ("A leg into an object over Γ is given by the map to B") comes from `signature-places.md` §1.2: "An arrow part that ends in an object over Γ is given by the display of §2, and otherwise it is determined ('an operation into a fixed A adds nothing')". So such a leg is **not an entry**. It is a term: the source's map to B.

The PR instead expands the leg into an entry n_l : S → K, and then relies on the carriers-over-B rule. That goes wrong two ways (my tests):

- **(a) A carrier silently becomes based.** Take `First{ (X : *) (d : X -> Last{ (W : *) (l : W -> A) (r : W -> X) }) (o : comp(d_r, d_l) == d_l) }`. It is **accepted**. d_l lands right after X, so it is read as p : X → A, and X becomes a carrier over A. The user wrote one entry into a limit and never declared X over A.
- **(b) The case the sentence is about is refused.** With X : ⋆ over B (p, z, o_z), take a later entry `d : X -> Last{ (W : *) (l : W -> B) (r : W -> X) }`. It is refused, because "d_l is not first". By the sheet, the leg into B is given by the map to B: here d_l := p, and only d_r is an entry.

**Fix.** In `lim_expand`, a leg of Δ′ whose type ends in an object K over Γ becomes a bound term, not an entry:
- **S's map to B, when K = B.** That is p for S = X. For a fixed S there is no such map, so refuse.
- **Otherwise, refuse.** The leg is "determined", but this slice has nothing to determine it from.

Cells of Δ′ that mention that leg are then entries, with the term substituted.

After the fix, (a) is refused with a message ("a leg into an object over Γ is given by the map to B; X is not over A"). (b) is accepted with d_l bound to p. The vignette's fail case should then fail for that reason, not for the missing o cell.

### Scope note

A first entry with several sources into a last Δ′, (X, X ▸ ∀Δ′), is refused. The sheet writes these entries with one source S. A list would have to be read through the tensor of the sources, which the sheet does not say. Refusing it is right for now.

| Item | Owner |
|---|---|
| L-1: legs into objects over Γ are terms (the map to B), not entries | "Build a runnable kernel checker and dogfood proofs" |

## Addendum: commit 655f63b

**L-1 is closed.** A leg into an object over Γ is now a term. When its source is a carrier X over that object, the term is p, which is the entry right after X with type X → K, and as PR 3946 showed, that can only be the display. Otherwise the leg is refused. Both of my cases are now in vignette 70, with the right results.

**Cells into a residual: the arrow is right.** I checked the position of I against the sheet's "(S, ⟦D¹⟧, K ▸ X) for a cell after S, (⟦D¹⟧, S, K ▸ X) before S":

| Residual | Cell after S | Cell before S |
|---|---|---|
| A\F, input word (A, S⃗) | (A, S⃗, I) | (A, I, S⃗) |
| F/A, input word (S⃗, A) | (S⃗, I, A) | (I, S⃗, A) |

In each case I stands next to S, on the side of the cell's gap ✓. Nested residuals peel one at a time ✓.

**L-2: the name n gets the wrong type.** n is bound to mv(n_arr[i]; n_0, n_1) : u′ → v′, a cell between the *transposed* multimaps (A, S⃗ ▸ F). But the user declared n : u → v, with u = cutc(l; u′) and v = cutc(l; v′). My test: First{ X; d : X → A\X; n : d → d; m : n ≡ id2(d) } is refused with "id2(cutc(l; d)) has type cutc(l; d) → cutc(l; d), expected d → d". So every later entry that uses n at its declared type fails, or means something else.

There are two ways to fix it:
- Bind n to the transpose back, a cell [u′] → [v′]. For example, take (unit) of the residual at the cell type C(f) := ([u′] → f), or a cutc on cells, if the checker has one.
- Leave n unbound, as in the Δ′ case, and say so in the error message when n is used.

The first is what "notation" means.

**L-3: n is unbound in the Δ′ case.** A cell into a last Δ′ gives cells n_e per leg, but no n. So `First{ X; d, e : X → Δ′(X); n : d → e; m : n ≡ n }` fails with "unknown name 'n'".

The sheet's notation should give n := the cell into the limit made from the n_e. That is "arrows into a limit" (§11), whose cells this checker already has for (arrow). If that is not in this slice, the message should say so. The per-leg cells themselves are right: they are in the cell's gap, and a leg given by p is required to be p on both sides, with no cell.

| Item | Owner |
|---|---|
| L-2: n bound at its declared type u → v (transpose back), or left unbound with a message | "Build a runnable kernel checker and dogfood proofs" |
| L-3: n bound in the Δ′ case, or a message | the same |

## Addendum: commit ca6e677

**L-2 and L-3 are closed** by the "unbound with a message" option. Using n now names the entries it stands for (n_arr, n_0, n_1, or the per-leg n_e) and says that the cell back is not in this slice. All vignettes pass on the head. The missing cell is open in S94.

**L-4: an outer n is captured.** The signature binds nothing at n. So a later entry that uses n resolves to an *outer* name n, if there is one, and the message is never reached. My test:

```
(A B : *) (f : A -> B) (n : f -> f) : * := First{ (X : *) (d : X -> lres(A, X)) (n : d -> d) (m : n == n) }
```

Here m reads Γ's n. It is refused only because m : n ≡ n is not then a first entry. An entry whose type happens to work with the outer n would be accepted with the wrong meaning.

Fix: bind n in the signature's scope to a marker that makes the lookup give the notation message. Alternatively, check `notation` before the outer scopes, for the names bound in the current signature.

| Item | Owner |
|---|---|
| L-4: notation names shadow outer names | "Build a runnable kernel checker and dogfood proofs" |
