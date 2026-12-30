# Review of PR 4586: pseudo cells and mix as data, with inverses built from the rules

Reviewed 2026-12-30, after the merge (merge commit edf7a09c6), at the coordinator's request.

**Verdict: holds.** Every new inverse is a term that the kernel checks, and the Rocq table accepts all of them. The change to the planar reader accepts nothing the kernel refuses.

## Inverses are built only from rules

- `(e : Ps(t))` and `(e : Mix(m))` are binders for the two entries of Inv(□_t) and of Inv(□_m). □_m is `mixed` of core.ktt. No rule reads these binders; they are context entries like `Grpd(C, 1)`.
- `ps.rs` builds Inv from:
  - those entries;
  - the arrow names of grpd.rs (no datum);
  - the move h_moved, in which every ≡ entry is a coherence that contracts;
  - (S-conj) along ≡;
  - the rule for coherences.
- The only heads it makes come from `gen_head`, which goes through the coherence check. Everything is re-inferred.
- In the vignette, the negative controls are refused:

| item | what it checks |
|---|---|
| 183:23 | one factor not pseudo |
| 183:40, 86 | a let's datum missing |
| 183:47 | Ps of a cell of another kind |
| 183:60 | no mix |
| 183:87 | three inputs |
| 183:88 | mix says nothing of other cells |
| 183:91 | an earlier composite's mix is not enough |
| 183:93 | no Inv of u |

## The change to the planar reader (`slotcell.rs`)

Before, |c| for a coherence c : x ≡ y was always read as an identity. Now, when the reader's values of x and y are different composites over the chain, it reads |c| as c's own coherence reading from the one to the other.

The sheet (§1 SC, §5) gives ≡-terms and |c| identity values in 𝔉, and SC(t ≡ u) requires ⟦t⟧ = ⟦u⟧. The reader's chain values are not normal forms of 𝔉: `beside`'s ends, vcomp(h(u;u₂, g), h(f₂, v)) and vcomp3(h(u, g), h(u₂, g), h(f₂, v)), are the same cell of the Gray tensor in two spellings. Reading |c| as the coherence between the two spellings is therefore the identity of 𝔉, written in the reader's terms. The change makes the reader more faithful to SC, not more permissive.

Checks:
- **Every vignette, before and after** (the parent commit's checker on its files, and the merge's on its own):
  - the only verdict changes are the 13 `ps` items of 02, 08, 10, 17 and 21, which now pass, and the new vignette 183;
  - no `fail` item became accepted;
  - no other file changed.
- **Rocq cross-check** of 183, 02, 08, 10, 17 and 21 on the merge:
  - 1,177 items accepted by both and 6 refused by both, with 0 other verdicts;
  - 69 of 69 lets exported;
  - every accepted item of 183 is exported and accepted, among them 183:102 ("back"), 183:106 ("back, beside another cell", the case the reader change was for) and 183:92 (Inv of a multimap at an invertible cell). The independent table, which has its own SC, allows these inverses.
  - The items not exported are refused items ("Inv of … is given, not built").

## Other points

- "linv is no gap" is right: the sheet has no linv, and nothing in `src/` reads it.
- S94 lists what is left: Inv(□_t) and Inv(y ⊗ t) above dimension 2.
- Minor: the PR body calls the new vignette 182; the file is 183.
