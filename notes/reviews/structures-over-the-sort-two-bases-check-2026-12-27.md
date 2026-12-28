# Two bases and nested values in first structures over ⋆ (E-2 of the strength reading)

*2026-12-27, ledger S139. Thread "Check kernel derivations and decidability", at the request of "Verify the repaired inner interchange proof". It continues [the reading of the rules](structures-over-the-sort-check-2026-12-27.md) (N-1 to N-6). [The strength reading](structures-over-the-sort-strength-reading-2026-12-27.md), its E-2, asks two things: (1) a carrier X : ⋆ over B and over ⋆ at once (p : X → B, El : (X ▸ ⋆), entries over pairs (b, w)), and whether (form) needs more and the check stays decidable; (2) whether El′ of a first structure inside a value counts as fixed.*

## Verdict

1. **Two bases need nothing new in (form), and the check stays decidable.** The two declarations are independent entries of kinds that already exist, and a morphism preserves both.
2. **El′, and p, of a first structure inside a value are fixed,** once "fixed" is stated as closure under every former. One condition: inside the value, the outer carrier occurs only through leaves.
3. **The use that E-2 makes of it needs one lemma, which holds:** over a groupoid base, the fibre of a two-based first structure is the one-based first structure at that point, provided the signature is fibrewise (T-1). It is derived, not assumed. It is where E-1 (a core as the source) is used a second time.

## 1. Two bases as a rule

Write the carrier as X : ⋆ over B and over ⋆. An entry is declared over a pair:
```
d : S⃗ → X  over (b, w)     b : (S⃗ ▸ B) a term over the earlier entries,  w : (S⃗ ▸ ⋆) fixed
           stands for   d,   o_d : d ; p ≡ b,   o′_d : d ; El ≡ w
r : u → v  over (ω, ω′)    stands for   r,   r ▹ p ≡ ω,   r ▹ El ≡ ω′,   each moved along the cells of u and v
```
- *(form).* These are the entries of sheet §6, "carriers over an object", and of §1 of the note, side by side. No entry relates b and w, and none is needed. The sheet's sentence "p and the cells o are the only parts of a first signature that end in an object over Γ" gets a companion: El and the cells o′ are the only parts that end in ⋆. ⋆ × B is never formed, because the pair is two entries.
- *Morphisms.* A morphism preserves p and every o, as on the sheet. It preserves El and every o′ by cells of type ≡, as in §1 of the note. So h ; p′ ≡ p and El ≡ h ; F′. Nothing else changes.
- *(lift), (unit), (nat).* No new text. (nat) at the target B is the sheet's. At ⋆ it is asked only for fixed families (N-1).
- *Soundness.* This is §4 of the note with base B × V, as the strength reading says. A structure over B × V is a map to B and a map to V, which are the two declarations. ✓
- *Decidability.* b is checked by typing. w carries its display (E, e), and E is checked by the recursion of N-1. Both are local to the entry. ✓

## 2. Nested values are fixed

**Statement.** *Fixed* is the least class of families that contains the leaves of N-1 (t ; G, with G a family over Γ or El) and is closed under every former of objects and families: the formations of sheet §6, (lift) at ⋆ (descent), and first structures over ⋆, with their El′ and p. The outer carrier may occur only through leaves. It must not be a place, a base, or a source of an inner signature.

**(nat) still holds.** By induction on the formers. Every former sends equivalences of its parameters to an equivalence of its result, by stability under substitution and contraction of cells of type ≡. A first structure is determined up to ≡ by its signature, so an equivalence of parameters gives an equivalence of first structures, with their El′ and p. Along a morphism h, the leaves move by equivalences, as in N-1. So the whole expression does. ✓

**Decidability.** The recursion follows the displayed expression, nested signatures included. The syntax is finite, so it terminates. The condition on the outer carrier is a syntactic test on places, bases and sources. ✓

## 3. The lemma that E-2 uses (T-1)

In E-2 the value of `next` at s is a universe built from s. The family w over the source S is formed as one structure Y over S and over ⋆. The display needs e : E ≡ w_s, where E is the one-based first structure at the generic s, which is fixed by §2, and w_s is the fibre of Y at s. Y itself is not fixed as an expression, since its base S contains the outer carrier. So e has to be **proved.**

> **Lemma T-1.** Let S be a groupoid and Δ_S a two-based first signature over S that is *fibrewise*: every source is a fibre product over S, and every b is the projection of its arguments. Then for s : ⊤ → S, the fibre Y_s of its first structure is the first structure of the signature Δ_s at s.

*Proof.*
- Y_s is a structure of Δ_s, since the entries are fibrewise and restrict to the fibre.
- For a structure Z of Δ_s, let s_\*Z be the object over S whose fibre at s′ is Z cotensored with Paths(s′, s). It is a structure of Δ_S:
  - Δ_{s′} is carried to Δ_s along a path, since S is a groupoid and expressions are invariant under ≡;
  - structures of a first signature are closed under limits, through the canonical map S(lim) → lim S.
- So morphisms Y → s_\*Z over S correspond to morphisms Y_s → Z, by the adjunction s^\* ⊣ s_\*.
- The first is unique, so the second is. ∎

> **Correction, 2026-12-28.** This proof is wrong when the carrier of Δ_S lies over ⋆ as well as over S, which is the case E-2 needs. A structure over ⋆ needs El with d ; El ≡ w. On s\_\*Z the only candidate for El is a limit over Paths(s′, s), and at an entry over ℕ this gives ℕ to the power of the paths, not ℕ. So s\_\*Z is not a structure, and closure under limits fails for carriers over ⋆. The proof holds for carriers over S alone. **The lemma itself holds,** by straightening. Fibrewise structures over a groupoid are sections of s ↦ Struct(Δ_s). Transports are equivalences, so they preserve first objects, and the first section is the pointwise first one. This is an argument in the model. A version inside the syntax belongs to the canonicity row. See F-1 of `fixed-families-by-their-form-check-2026-12-28.md`. *Update, same day:* the lemma is now **derived inside the rules** by `first-structures-restrict-over-groupoids.md` (read, holds: `first-structures-restrict-over-groupoids-check-2026-12-28.md`). The value is taken from Y and not from a limit.

*What it needs.* S has to be a groupoid. Over a directed S the paths do not carry Δ_{s′} to Δ_s, and fibres are not computed pointwise. This is E-1 again: the source of `next` is a core. *Fibrewise* is a syntactic condition on the declarations. Without it, an entry could move between fibres, and the lemma fails.

## 4. The base as a list (`structures-over-the-sort.md` §1 "Base", `structures-over-the-sort-canonicity.md` §5)

*Asked afterwards by "Design a universe of ω-categories":* the base of a carrier is a finite list (k : B; W : ⋆; v : W → D_k), with B an object and D families over B, and each part may be missing. Does (form) need more, does the check stay decidable with unique types, and is it still the grammar of sheet §6?

**Verdict: yes, it is the grammar of §6 in its principle. (form) needs three sentences, and the check is decidable with unique types.**

- *The principle.* On the sheet, a base is data on the carrier that every entry has to specify and every morphism preserves. That is why p is a base and not an entry: (X; z : ⊤ → X; p : X → A) has no first structure. The same holds for v. As an entry, v : El → p ; D would have to be chosen at every point that the other entries make, and a morphism preserves it at z. So it has to be part of the base, with each entry giving its own value. The list therefore keeps the sheet's reason for bases. It adds base kinds (an object, ⋆, ⋆ over a fixed family) and no new idea.
- *What (form) has to say.*
  1. **Dependency of the parts.** v requires W. If k is missing, B := ⊤, and D is a family over ⊤, that is an object. The raw syntax displays which parts are present, as for every former.
  2. **Entries.** d : S⃗ → X is declared over (b, w, ν), with ν : w → b ; D a cell between families over the source, at the gap of v. It stands for d, o_d, o′_d, and o″_d : (d ▹ v) ≡ ν, moved along o_d and o′_d. o″_d is a cell of type ≡ between cells, which the sheet allows.
  3. **Cells.** r : u → v is declared over (ω, ω′, ω″), where ω″ is the cell of type ≡ that makes the square commute: ν_u, then transport of D along ω, against ω′, then ν_v. This uses that D is a family, covariant at ◁. For the other variances the square is mirrored.
- *Morphisms, (lift), (unit), (nat).* A morphism preserves p, El and v by cells of type ≡. p ; D moves along h only through p, which h preserves, so v is preserved like El. (nat) at ⋆ is still asked only for fixed families. No new text.
- *Decidability and unique types.* Each part is a typed declaration. b is checked by typing, w by its display (N-1 and §2 above), and ν and ω″ by typing. With the present parts displayed, every term has one type. ✓
- *Soundness.* This is the object M of the canonicity note §2, with D over B, in place of V, as there.

*More general, if wanted (standard 4).* The same argument allows any finite list of cells between W and fixed families over B, in either direction, for example a map D′_k → W as well. The object that replaces V is still a limit in C. Only v : W → D is used now (canonicity §5). The general form costs nothing more in (form) and could be stated at once.

## Write-ins (owner: "Design a universe of ω-categories")

1. Two bases, as in §1, with the sentence about the parts that end in ⋆.
2. "Fixed" as the closure of §2, with the condition on the outer carrier.
3. T-1, and its two conditions (a groupoid base, fibrewise declarations), at the place where E-2 forms a family of universes.
4. The three sentences of §4 for the base as a list, and possibly its general form.

## Open items

Only the write-ins above, owned by "Design a universe of ω-categories". Nothing new for this thread.
