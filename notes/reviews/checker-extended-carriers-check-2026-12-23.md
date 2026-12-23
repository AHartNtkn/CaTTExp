# Check of PR 3943: X.N in last entries (S126)

*2026-12-23, by "Review the checker's new features". I read the diff (three-dot against main) and ran every vignette on the PR head (all pass). I also ran 4 tests of my own, listed below.*

## Verdict: pass, with one small tightening (X-1)

### The pattern against §6 "X.N" ✓

- **Structure.** The pattern is a last Δ′ with four entries: W, two legs out of W, and a cell r between maps W → P. Exactly one leg goes to a carrier X, and the other goes to N, which mentions no carrier. P mentions no carrier.
- **The cell r.** r is a → cell in gap 0 or gap 1 ("in either gap, after W or before it"). Its ends are literally comp(a, n) and comp(b, x). This is checked twice: once by matching the composite and once by rebuilding it with `comp`.
- **≡ cells are refused.** A cell r : a ; n ≡ b ; x is refused (my test). The sheet gives only the lax pullback, so this is right.
- **X.N is a source of last entries only.** It counts as the entry's carrier. A first signature with X.N is refused, and so is an entry that has both X.N and X, as the vignette shows.
- **A nested Δ′ without x is not X.N.** If r does not involve x, the Δ′ is only a nested place with X in a fixed place, and it is refused (my test). A nested ∀Δ′ as the *target* of a last entry is accepted by `nested_covariant`, since X stands in an open place there (my test).
- **S(h) at X.N is 1⟨h⟩.** This is the sheet's rule for any covariant expression that is not a carrier, over the shortest initial part, which here includes x.

### Is "x an entry variable X → P" too strict? No.

The sheet says "an earlier entry x : X → P", so requiring an entry is literal. It also loses nothing.

Take a composite such as x ; q, with q : P → P′ over Γ. Add an entry x′ : X → P′ and a cell entry x′ ≡ x ; q. Both are last entries, because the cell counts by its type (X ▸ P′). Then use N ↓ X over x′. So every term X → P over earlier entries reduces to the entry case.

It is not too loose either. Every variable in scope with the type X → P is an earlier entry of Δ:
- Γ cannot mention the carrier X.
- The variables of Δ′ are excluded explicitly.

### X-1: leg order and direction are not paired

The sheet pairs the order of the legs with the direction of r:
- N ↓ X = (a, b, r : a ; n → b ; x);
- X ↓ N = (b, a, r : b ; x → a ; n).

`try_side` accepts either direction with either order. For example, (a : W → N, b : W → X, r : b ; x → a ; n) is accepted (my test).

That Δ′ is isomorphic to X ↓ N, so this is not unsound. But it is a third and fourth form that the sheet does not list, and rule 14 asks for a reason to admit them. I recommend tying the direction to the order: the leg to N comes first exactly when r goes from a ; n. If a use for the other forms turns up, the sheet should say "in either order".

A minor point: N, n and P are checked against the carriers, not against all entries of Δ. The two checks are equivalent here, because a term of type N → P with N and P over Γ cannot use a last entry, which needs an input from X. Using `all` would state the sheet's "over Γ" directly. This is optional.

| Item | Owner |
|---|---|
| X-1: pair the leg order with the direction of r | "Build a runnable kernel checker and dogfood proofs" |
