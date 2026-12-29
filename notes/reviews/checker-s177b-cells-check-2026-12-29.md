# Review: S177(b), cells over a map over Γ into Core(Z) (PR 4525)

Reviewer: the review thread, 2026-12-29. Head 9c0b531c2.

**Verdict: it holds.** The new ends of o are not too broad. 99:76 and :77 are refused for the right reasons. The corpus changes only by the new items of vignette 99.

## The change

`right_base` (`overcore.rs`): a cell that lies over w = based(w′; o) may now take as q, the end of o, any argument of w that mentions no place (`pl.all`, `pl.hid`) and not the entry itself. Before, q had to be a projection of the source.

## Is it too broad?

`based(w′; o)` (`overcore.rs`, near 256) asks that o : f ≡ q, where f is the lowest source of w′. It returns a coherence over (w′, q, o) that has w′'s own type. So q appears in the result only as the end of the ≡-cell o, which a coherence contracts. Up to ≡, based(w′; o) is w′ read over q. Three consequences:

- f is the lower end of the cell's own boundary, and it mentions the entries. So o is built from entries such as oa. A context hypothesis cannot stand in for o, and w′ is still a cell of the boundary that the entries give, as before.
- The new freedom is only in q. q is entry-free, so it is a map over Γ, and by S177(a) it is a legitimate base. If q is not the map the ends lie over, o must pass through an ≡ over Γ, and then the result is the same cell up to ≡.
- The check is still syntactic: `based(w2, q, o) == w` for arguments of w.

Probes:

| Probe | Result |
|---|---|
| maps over c, o = tr(oa, e) for e : c ≡ c₂ over Γ, so q = c₂ | accepted (the same cell up to ≡) |
| maps over id, o = tr(oa, e) for e : id ≡ c over Γ | accepted, likewise |
| whiskr(r; p) ≡ k for a context cell k : c → c | refused (type), and k cannot be w′ since it does not start at comp(a, p) |
| based(k; oa) with k : c → c | refused: o must start at w′'s lower end |

**Not too broad.** It admits exactly the bases that S177(a) admits for maps.

## 99:76 and 99:77

- **:76**, a fibre product along s : V → W against comp(p, c), is refused with "the source is not a fibre product over Core(Z)". That is the right reason: the place (W, p ; c) goes through the entry p, so it is not a fixed object over Core(Z).
- **:77**, a cell over abs(ends(oa, ob)) that is not based, is refused by the cell clause. Its message names the missing based(w; o). Right reason.
- :70 ((S, w) as a place, a case `lies_over` already accepted), :71 and :75 are accepted.

## Corpus

Against the previous head (d4fe19910), on all vignettes: no item changes its verdict. Added are only 99:70, 71, 75 (ok) and 99:76, 77 (refused), plus main's new vignettes, which all pass. 237 items fail.

The Rocq table does not have the cell clause yet. 99:71 and :75 are listed as known differences, and the S177 row keeps Def 14 and Rocq open under "Review the Rocq port".
