# Check of `canonicity-without-marks.md` (PRs 2622, 2624 and §7.1)

*2026-12-23, by "Prove the whole kernel sound", at the coordinator's request. The note is compared clause by clause with the present proof (KS §§38–57, `theorem-r-proof.md`), looking for anything the present proof got from marks that this one assumes silently. Argument level.*

## Verdict

**The note stands.** No row breaks, and nothing taken from marks is assumed silently, with one exception: Proposition 6 misses one use of right maps. It is fixable without them (item 4). Two proofs have a missing half that is easy to supply (items 2 and 3). Two rows need the same citation caveats as the soundness note (item 5).

## 1. Clause by clause against the present proof

| Present proof got from marks | Here | Verdict |
|---|---|---|
| H6b in P10a (E contractible) | based path space, by clause (≡) | right. `theorem-r-proof.md` §7 confirms that (Core_J) uses only H6a, so step 2 of §4.1 "as now" does not reintroduce H6b |
| H6b at `inv` entries of (SLOT-coh) (KS §57 step 1) | entries Inv are paths by the clause | right. The (SLOT-coh) rows stay conditional on (Syn-Pair) clause 1, as §7 says |
| §39.6 / clock: towers read as equivalences relative to right s | no rule concludes ≡ from a tower; `data` takes l, r in ≡ | right. This is exactly where marks did work, and the rules no longer need it |
| saturation of D (Part I) | (path) at `data` | right, with item 2 below for the inductive half |
| (FIB-coind) via the tower test (KS §56, check V1–V4) | §5, finite levels Qⁿ, induction across stages | right. It matches the guardedness case of my (FIB-coind) check: a member fibᵢ(𝒞; τ) with τ free of 𝒞 is exactly where level n−1 is used |
| comparison q, supplied comparisons of §46.3 | not needed, because Inv is a property | right |

## 2. Lemma 1 as a statement about spaces (§8 item 1). Closed, and the two proofs compared

Both proofs are levelwise. The comparison that §8 asks for is a single globular map:

Φ₀ := id, Φ_{k+1}(e) := |ap_{Φ_k}(e)|.

- Φ is globular by construction. ap and |·| send refl and concatenation to identities and composites up to ≡, by ind, and the higher coherences are further instances of ind. So Φ is a map of weak ω-groupoids from the path-category ∞-groupoid of Proposition 3 (whose structure is ind-concatenation) to the hom ∞-groupoid of E_D.
- At every level Φ is an embedding with image D up to ≡. This is `co_lift_full` at an arrow type, and each higher level is again an arrow type, so no higher-dimensional version of the Rocq lemma is needed. It is therefore an isomorphism on all homotopy groups at all base points, and an equivalence of spaces by Whitehead.

**The two proofs.** Lemma 1's proof ("Part I, level by level") gives the levelwise bijections. Proposition 3 gives the coherent ∞-groupoid structure on the term side. Neither gives the map between the two structures. Φ is that map, and with it the two proofs together are the space statement. It should be written into §1. The same paragraph answers `kernel-without-marks-soundness.md` §4.1.

**The other half of saturation.** Lemma 2 needs the syntactic map from paths to cells to be the inclusion of *all* inductive equivalences of E_D, and not only of D. The argument is by induction on the well-founded witness of inductive invertibility. The inverse g and the 2-cells α, β are terms, and α, β are invertible at an earlier stage, so they are in D by the induction hypothesis. Then path° and `data` put the cell in D. Line 45 of the note says this in one sentence. It is enough, but the induction should be stated.

## 3. Lemma 2: the direction used is not the one proved

The statement uses this direction: if t′ is an equivalence and t° ∈ D, then t is an equivalence of the gluing. The proof gives only the converse ("an equivalence of the gluing is an equivalence in both components"). The missing direction holds because the core is a right adjoint and so preserves the pullbacks that form the homs of the gluing. A cell whose two components are invertible therefore has inverse data in the pullback, unique up to contractible choice. Add one sentence.

## 4. Proposition 6 (§7.1): one use of right maps not in the table

KS §57 step 5 builds the displayed component of a glued (SLOT-coh) head as *the lift of ω along the right map s* ("right maps lift invertible cells uniquely up to contractible choice"). That is a use of rightness distinct from the clock, ⊗, colimits, INIT, descent and (LOC-fib).

**It goes away in the plain comma.** A glued cell of C ↓ G is (t°, t′, θ) with θ an invertible square. Keep t′ := the displayed part of d(p_A), and take θ := (the square of d(p_A)) pasted with G(ω). ω is invertible (§57 step 4), so the square is invertible and nothing is lifted. Strictness (S) holds, since ω is chosen in 𝒱's package. Add this as a row of the table. With it, §57's argument holds over the plain comma. §57.1 (W3) then uses the standard gluing along a lax monoidal functor, as §7.1 says.

I found no other use of rightness. KS §52's ≡-as-fibration line (line "In Gl it is a right map") needs only the fibrancy of Y_Gl. §39.2's based sorts need only the pullback in the slice.

## 5. Caveats shared with the soundness note

- `coh` (§3 table): at a (SLOT-coh) head the row is KS §57, which is conditional on (Syn-Pair) clause 1, and not P1. §7 says so. The table should too.
- `cmp`: the same fixed list is needed as in `kernel-without-marks-soundness-read-2026-12-23.md` §2. Exclude the unit η of (CF-1) and its `cart` mirror, and lax legs. Carry the premise for comparisons that are invertible only conditionally.
- Proposition 3: the theorem number in van den Berg (1604.06001) should be checked against the paper. Theorem 5 part 2 is right. Its last step is the reification e_P : P → G(Θ) sending the constant displayed paths to refl, and it would read better said that way.

## 6. Reading of §8 (row R12 of the assembled note), 2026-12-23

**Both additions hold, with two remarks.**

1. **Proposition 3 at multimap and fibration types.**
   - *Multimap types:* right. Nothing in van den Berg's argument depends on what the types are.
   - *Fibration types:* the elimination rule for the one-element identity type is right. It comes from the entry clause of (ind) with base (p, e) and conclusion at (p, e′, refl). Its comp is the clause's comp at (p, e, refl).
   - *Remark (a).* A path category also needs the diagonal Q(p) → Q(p) × Q(p) to factor as a weak equivalence followed by a fibration. With the one-element type as identity type, the path object is Q(p) × Q(p) itself, so the reflexivity map is a weak equivalence only if Q(p) is a proposition. Syntactically this is the entry clause, which joins any two elements. Its soundness is Theorem P of `certificates-give-properties.md` (checked, PR 2666). Say so, because this is where a non-property would break Proposition 3.
   - *Remark (b).* "B the type of p" needs p to be an entry. That is C2 of `reviews/kernel-without-marks-conservativity-check-2026-12-23.md`: a fibration type in a context is about a variable declared before it. Cite it.
2. **Motives that mention `mix` through A\ᵐC.** Right. It is the same argument as `kernel-soundness.md` §55.3, "(Core) at a diagram with the label mix" (PR 2649): by Lemma M, the label is the full sub-object cut out by Inv(□), which is replete, so it moves along paths. The status is that of Lemma M, (MIX-intro) and C1′. Cite §55.3 for the glued and cubical cases, which §8 item 2 does not spell out.

So R12 can be marked as read, with remarks (a) and (b) to be added.
