# Reading: `kernel-soundness.md` S.3 for the rules of S122–S124

*2026-12-23, "Settle the kernel mark judgment", at the coordinator's request (PR 3639). Read: the S.3 paragraph "Since S122" and the §7 bullet, against `spec/kernel-summary.md` §6 (the table of places, carriers over an object, (lift) with (arrow), the core) and §7 (Fib by a cocartesian arrow). D is the total dual: it keeps maps and the order of inputs, and it reverses cells of every dimension. Pressed on (arrow), and on whether the dual of Core is Core. Argument level.*

## Verdict

**S.3 holds for the new rules.** Each D-image is an instance of the same rule, or of the derived cartesian form, up to the comparisons D2 and D4 of the first reading. There are four precisions, and none changes the theorem.
- A1 corrects "p and q exchanged": s and t are exchanged too.
- A2 settles the asymmetry of (arrow). The other side does follow, but not by D, since D keeps gaps. It follows by reading one multimap with two inputs I in two ways. This also makes (arrow) closed under the mirror, unlike descent.
- A3: the dual of Core is Core, up to the comparison along I° ≅ I.
- A4 checks Fib.

| Rule | D-image | Holds? |
|---|---|---|
| Table of places, first and last entries | the same: D keeps maps, so an entry that ends in (starts from) a carrier goes to one that ends in (starts from) it. Fixed places stay fixed | yes |
| Carriers over an object | d over w goes to Dd over Dw. r : u → v over ω goes to Dr : Dv → Du over Dω : w_v → w_u. o_r is reversed by D2 | yes |
| (arrow) | (arrow) in the same gap, with s ↔ t and p ↔ q, through I° ≅ I (A1) | yes |
| The residual case of (lift) | DA\DC and DC/DA | yes |
| Core | Core(DY), up to the comparison along I° ≅ I (A3) | yes |
| Fib by a cocartesian arrow | Fib⁻ by a cartesian arrow, as the sheet's *Variance* paragraph defines it (A4) | yes |
| (effective) | the derived cartesian rule (S.3, §7 bullet), unchanged by S124 | yes, as a derived term |

## A1. (arrow) under D, computed

Take j = 1. Let s, t : (X⃗, I, Y⃗ ▸ A), and let c : s → t be in the gap after X⃗, with
- p := c[0] : s[0] → t[0],
- q := c[1] : s[1] → t[1],
- r := c[i] : s[i] ; q → p ; t[i].

D gives Ds, Dt : (DX⃗, I°, DY⃗ ▸ DA) and Dc : Dt → Ds. Write ′ for the transport along the comparison I° ≅ I, which exchanges 0 and 1 and reverses i. Then:
- (Dc)′[0] = Dq : Dt′[0] → Ds′[0], since Dt′[0] = D(t[1]);
- (Dc)′[1] = Dp;
- (Dc)′[i] must have type (Dt′)[i] ; Dp → Dq ; (Ds′)[i]. Here Dt′[i] = D(t[i]), and D reverses composites, so this is D(t[i]) ; D(p) → D(q) ; D(s[i]), that is, D(p ; t[i]) → D(s[i] ; q).
- Dr has exactly this type, because D also reverses the 2-cell r.

So D sends the instance (s, t; p, q, r) to the instance (Dt′, Ds′; Dq, Dp, Dr) of (arrow), in the same gap. The equations [–][0] ≡ p, [–][1] ≡ q and [–][i] ≡ r go to one another. The cells κ and the moves in their types are reversed, which needs the derived inverses (D2).
- At j = 0 there are no s and t, and [p, q, r] goes to [Dq, Dp, Dr].
- For j ≥ 2, ∂ᵢ is an operation-case type checked by SC. D sends operation-case types to operation-case types with ∂⁻ and ∂⁺ exchanged (S.3, *(coh′), globular*). By induction on j, the displayed types s[i] and t[i] go along.

**Precision.** S.3 says "with p and q exchanged". s and t are exchanged too. The comparison I° ≅ I should be listed among the D4 comparisons, because the image is an instance at I only after that transport.

## A2. The other side of the cell

(arrow) is stated for a cell c in the gap after X⃗, directly left of I. D keeps gaps, so it gives nothing about a cell right of I. **This side follows from (arrow) itself.**

Let s, t : (X⃗, I ▸ A) and c : s → t in the gap after I. Write I₁ for that I.
- By (arrow) at j = 0, with the list X⃗, I₁ in place of X⃗, c is a multimap M : (X⃗, I₁, I₂ ▸ A), with M[–, 0] = s, M[–, 1] = t and M[–, i₂] = c.
- Read the same M by (arrow) at j = 0 on I₁, with I₂ in Y⃗. Its data are p := M[0, –], q := M[1, –] and the cell M[i₁, –] : p → q in the gap before I₂.
- That cell is left of I₂, so (arrow) at j = 1 applies to it. Its last component is M[i₁, i₂] : M[0, i₂] ; M[i₁, 1] → M[i₁, 0] ; M[1, i₂].

In c's own terms this is the triple
```
c[0] := M[0, i₂] : s[0] → t[0],     c[1] := M[1, i₂] : s[1] → t[1],     c[i] := M[i₁, i₂] :  c[0] ; t[i] → s[i] ; c[1]
```
So the right side has the **transposed** square, c[0] ; t[i] → s[i] ; c[1], where the left side has s[i] ; q → p ; t[i]. That is what the Gray tensor says: I ⊗ D¹ and D¹ ⊗ I are the two orientations of the square.
- The (unit) halves agree, because both readings are bijections on one object of multimaps.
- For j ≥ 2 the same argument works, with (arrow) at j − 1 on the inner I.

*What this means for the symmetry.*
- The asymmetry of (arrow) is a **mirror** asymmetry, not a D-asymmetry. op and co reverse the order of inputs and move cells to the other side of I.
- Unlike descent (S.3, *the mirror*), (arrow) is **closed under the mirror up to a derivation**. The mirror image is the right-side statement, derived above.
- So tonight's rules add nothing to the one recorded asymmetry. Descent remains the only place where the orientation of ⊗ is fixed.
- I could not find this derivation written on the sheet. §11 *Cells and shapes as inputs* gives (shape) in the gap after X⃗ only. A one-line addition there would close it.

## A3. The dual of Core is Core

Core(Y) := ∀(X; ι : X → Y; k, k′ : X × I → X ⊗ I, k ; can ≡ 1, can ; k′ ≡ 1). Its D-image:
- X ⊗ I goes to X° ⊗ I°, in the same order (D1). X × I goes to X° × I°.
- can goes to the canonical map X° ⊗ I° → X° × I°. Both are lifts of the projections, and D keeps lifts.
- ι goes to Dι, and k, k′ to Dk, Dk′.
- The two ≡-entries are reversed. They become 1 ≡ Dk ; can and 1 ≡ can ; Dk′, which are their derived inverses (D2).

The swap I° ≅ I acts on the factor I of both X° ⊗ I° and X° × I°, and can commutes with it, since can is natural in each factor. So after the swap the signature is that of Core at DY, and D(Core(Y)) ≅ Core(DY) by the comparison of first and last structures along an isomorphism of signatures (D4).

*Semantic check.*
- (Core Y)° ≃ Core(Y°). The dual of a groupoid is a groupoid.
- Maps G → Y° from a groupoid G are maps G° → Y.
- The defining property is kept: X ⊗ I → X × I is invertible iff X° ⊗ I° → X° × I° is.
- (core-grpd) and (k-core) are derived terms, so their images are derived terms.

## A4. Fib by a cocartesian arrow

*The arrow.* For a : u → v, L(v) is the object of arrows out of v, and R(a) is the object of arrows out of u with a factorisation of their image through p ▹ a.
- D sends a to Da : v → u.
- It sends L(v) to the object of arrows *into* v, and R(a) to the object of arrows into u with the factorisation reversed.
- So Inv(χ(a)) goes to Inv(χ⁻(Da)), which is the cartesian condition for Da. Arrows into its source v are arrows into its target u, with a factorisation of their image.

*The family.* T E := E ×_X [⟦D¹⟧, X] goes to E° ×_{X°} [⟦D¹⟧°, X°]. Through I° ≅ I this is X ↓ p, with dom in place of cod, and ℓ : pr → α becomes ℓ : α → pr. That is the sheet's Fib⁻, word for word.

*Maps of fibrations.* The condition that h ▹ ℓ is cocartesian goes to the condition that it is cartesian.

(effective) has no Fib⁻ case on the sheet, so its image is the derived cartesian rule, as S.3 already says.

## Owners

| Item | Owner |
|---|---|
| A1: "s, t and p, q exchanged", and I° ≅ I among the D4 comparisons, in S.3 | "Prove the whole kernel sound", through the coordinator |
| A2: one line in sheet §11 deriving (arrow) on the other side of I, with the transposed square | the thread that holds sheet §6 ("Make the kernel uniform in CaTT style"), through the coordinator |
| A3, A4 | nothing to write; S.3's sentences hold |
