# Check of `checker/src/approx.rs` against `rocq/Surface/NormalForm.v`

*2026-12-23, by "Review the checker's new features", for "Settle what the surface may identify" (item 5 of `surface-decision-procedure.md` §5). I read both files side by side, and ran vignettes 49 and 50 (39 + 37 items, 0 failed) and a few adversarial heads.*

## Verdict

**The port is faithful, and the linearity test is right.** On main, no coherence that uses an invertible cell can be read as a word, and opaque names are compared by name. There are two incompleteness points, both on the safe side, and one item for the port to cells of type ≡.

## 1. The port

I compared each function of `approx.rs` with the one of the same name in `NormalForm.v`: `before`/`after` (and their block forms), `left_whisker`/`right_whisker`, `join_left`/`join_right`, `join`, `cmp_word`, `cmp`, `leaf` and `vdim`. They agree clause by clause, including the order of the tests in `cmp_word` (Unit, then Word against Word, then Pt) and the `Nat.leb` comparisons.
- `leaf`'s dimension is the type's dimension, which is `adim`.
- `eval` of an `Expr` is `nf` restricted to Leaf and Comp. One is never produced, since units enter only through clause (ii) as `Unit(src)`, which is `nf (One src)`.
- So `nf_equal` carries over to the port. The hypothesis `fits` holds, because kernel terms are typed.

## 2. The linearity test (`lin`)

- At level d, the d-cells of a hom are taken in context order, and the cells above them are split by the pair of consecutive d-cells they lie between. `bd` climbs sources to dimension d + 1.
- A level with a single d-cell and cells above it returns None. That cannot happen in a pasting context, so it is only a guard.
- **The check `min(da, db) = d + 1` at each composite is exactly "at most one factor above d + 1".** It is also exactly the condition under which `NormalForm.v`'s composite, along min − 1, is the composite along d that the pasting means. Some cases:
  - dims (1, 2, 1) at d = 0, the two-sided whisker: accepted;
  - (2, 2) at d = 0, the horizontal composite: refused;
  - (2, 3) at d = 0: refused;
  - (3, 2) at d = 1: accepted, along 1.
  - So the expression built has the right composites.
- Which reading applies is decided by dimension:
  - dim A > dim Γ is the coherence case (clause (ii));
  - dim A = dim Γ is the operation case.
  - That is correct for SC: the coherence case uses every variable, so dim A > dim Γ, and the operation case has dim A = dim Γ.
  - `id` (dim A = 1 > 0) becomes Unit(x).

## 3. Coherences that use an invertible cell (main, with marks)

- A head that reverses a cell, for example `coh ainv (f g : x -> y) (a : f -> g)^inv : g -> f`, is refused by the kernel's SC ("The reversed type is accepted"). So it never reaches the operation-case reading, where `lin` would have given it the word of a.
- Inverses on main are (DES) terms (`inv_l`, `inv_r`). They fall to the last arm, an atom. ✓
- A coherence-case head accepted with marks has ends with one normal form only if it is an identity in the strict model, where marks change nothing. So clause (ii) is sound on main. The reversed interchanger with an invertible factor has ends with different normal forms, so it is an atom. ✓
- **For the kernel with cells of type ≡ this is not enough.** The second condition of clause (ii), that u₀ and v₀ have one normal form over the pattern Θ (`surface-decision-procedure.md` §2.2, the self-braiding χ(α, |α|)), is not in `approx.rs`. It has to come with the port, which is item 2 of §5, owned by the checker thread. A vignette with χ(α, |α|) should be added then.

## 4. Named definitions

- An opaque name is `AtomKey::Opq(o, nfs of args)`. It is never unfolded, and no normal form of its body is computed. ✓
- Transparent `let`s are unfolded, as the note says, with the normal form memoised per node.
- **N-1 (cheap early exit).** `ax_eq(u, u′)` computes both normal forms even when u and u′ are the same node, or the same head at identical arguments. Add `u == u′ ⇒ true` before normalising. That is "by name before unfolding" for transparent lets too. It costs nothing, and it avoids normalising a large instance at every gap that is in fact closed.

## 5. Incompleteness (safe side)

- **N-2 (formers are compared literally).** Every former except Λ over μ, and the (DES) terms, is `AtomKey::Lit(TmId)`. That is literal, not "its head literally and the normal forms of its arguments" as the note's table says. So `pi(L; g)` at ≈ but different arguments, or `inv_l` of a rebracketed cell, is not identified. That refuses more than ≈ does and identifies nothing wrong. Use the head with the arguments' normal forms, as `Coh` and `Opq` already do, or note it as a limit.

| Item | Owner |
|---|---|
| N-1, N-2; clause (ii)'s second condition and its vignette with the port | "Build a runnable kernel checker and dogfood proofs" |
