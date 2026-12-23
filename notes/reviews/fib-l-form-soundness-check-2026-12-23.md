# Check of Theorem 2: Fib(X) in the ℓ-form is sound

*2026-12-23, "Check the strict inner interchange proof", at the coordinator's request. Read: `cells-and-fib-soundness.md` §4 in full, `fibrations-by-lifts.md`, `fibrations-from-cells.md` §2, `cocart-as-comma-algebras.md` §3. Gepner–Heine (arXiv:2607.18418) Definitions 3.2.2–3.2.9, Proposition 3.2.12 and Theorem 4.5.6 read in the source. Argument level.*

## 0. Verdict

**The theorem is true. The proof as written is not right in three places.** Each has a short repair, given below. The definition of Fib(X) does not change.

| | Point | Finding |
|---|---|---|
| T-1 | Step 1, uniqueness | **Wrong argument.** (α t, 1) is not initial in the coslice when E has directed 2-cells. It fails already for 1_X. Repair: Yoneda at the parameter T E (§1) |
| T-2 | Step 2, data ⇒ cocartesian | **Gap, and a citation that does not say this.** GH Thm 4.5.6 is not about algebras. Repair: derive Inv(α · ρ), then use `cocart-as-comma-algebras.md` §3 (§2) |
| T-3 | Step 3, the parameter W | **Wrong side.** The cotensor must be W\E and not E/W. The reason "both are limits" is not enough (§3) |
| T-4 | v = − by the total dual | ✓ The total dual keeps the order of ⊗, so W stays on the left |

## 1. T-1, uniqueness

*The failure.* An arrow of the coslice e/E from (e, 1) to (e″, v) is an arrow w : e → e″ with a **2-cell** between w and v. So Hom((e, 1), (e″, v)) is a slice of Hom(e, e″) at v. It has a terminal or initial object, but it is not a point.

*Example.* X has two objects 0, 1 and one 2-cell φ : f ⇒ g : 0 → 1, and p = 1_X. At t = (0, 1₀) the fibre of M is 0/X, with the objects 1₀, f, g. The arrows from 1₀ to g are {f, g} with the arrow φ between them. There are no arrows from f or g to 1₀. So 0/X has no initial object, M^in is empty over t, and M^in → T E is not invertible. But 1_X is a fibration, and its data are contractible.

*Repair.* This is §2 of `fibrations-by-lifts.md`, in the model.
1. Let K be the (∞,1)-category of maps T E → E, with arrows the maps T E ⊗ I → E. Let K′ be the same for maps T E → X.
2. For e in K put Q(e) := K(pr, e) ×_{K′(p pr, p e)} K′(cod, p e). This is a functor from K to spaces. It is the fibre of the target of P at the parameter T E, over t = 1.
3. The data (α, o, ℓ, c) are an object α of K with a point y of Q(α), such that the component k is invertible. By the Yoneda lemma y is a natural map K(α, –) → Q, and it is P at t = 1.
4. If Inv(P) holds then this map is invertible, so (α, y) represents Q. The space of representing pairs is empty or contractible. Inv(k) and Inv(P) are properties. So the space of data is empty or contractible. ∎

Only (∞,1)-categories occur here, so directed 2-cells do no harm: they are arrows between points of K at a larger parameter. The same argument shows that two lifts of one cell g ; p → f are joined, for any source T.

## 2. T-2, data ⇒ cocartesian

*What GH prove.* Theorem 4.5.6 says that Fun^cocart(Env C, B) → Fun(C, B) over D is an equivalence, for B a cocartesian fibration. It says nothing about algebras. That algebras for the lax comma are the cocartesian fibrations is our `cocart-as-comma-algebras.md` §3, which has been checked. It asks for (α, a, Inv(α · ρ)) and no higher coherence. So "the higher coherences follow from the same contractibility" is neither needed nor shown.

*Repair.* Let (α, o, ℓ, c, Inv(P)) be given. Lemma 1 of `fibrations-from-cells.md` says that the interchange cell of ℓ with an arrow w of T E is invertible if the 2-cell of w is. It holds for families.
1. *a.* ℓ_{ηe} lies over an identity and has the property P. So does 1_e. So ℓ_{ηe} is invertible. Let a be its inverse.
2. *ℓ is the canonical lift.* Take Lemma 1 at κ_t : η(pr t) → t, whose 2-cell is a unit. It gives ℓ_{η pr t} ; α(κ_t) ≡ ℓ_t. So ρ : 1 ⇒ η α, which is Tα of the connection square corrected by a, has the components ℓ_t and |o|⁻¹, with a 2-cell from c. This 2-cell is invertible.
3. *Inv(α · ρ).* Take Lemma 1 at ρ_t : t → η(α t). It gives ℓ_t ; α(ρ_t) ≡ ℓ_t ; ℓ_{η α t}. Both α(ρ_t) and ℓ_{ηαt} lie over |o|⁻¹ up to the given cells. By P at the parameter T E they are joined. The second is invertible by 1, so α · ρ is.
4. So (α, a, Inv(α · ρ)) holds, and p is cocartesian in the sense of GH Definition 3.2.9, with cartesian fibrations on homs. ∎

So the ℓ-form and the form now on the sheet (§7) have the same models.

## 3. T-3, the parameter W

P speaks of cells between maps out of W, so of maps **W ⊗ I** → E. Points of T E are of the same kind: a V-point has a map V ⊗ I → X, so [I, X] is X/I.
- *W\E,* whose V-points are maps W ⊗ V → E. Its arrows are maps W ⊗ I → E. ✓ And T(W\E) ≅ W\(T E), since both have the X-part W ⊗ V ⊗ I → X. This is associativity of ⊗, (L\T)/R ≅ L\(T/R).
- *E/W,* whose V-points are maps V ⊗ W → E. Its arrows are maps I ⊗ W → E, the wrong lax squares. And T(E/W) has V ⊗ I ⊗ W → X where (T E)/W has V ⊗ W ⊗ I → X. These differ.

Two lax cotensors on the same side do not commute, although both are limits. So the reason has to be the sides.

*The step, repaired.*
- W\(–) also carries **cells**: from U ⊗ I → V one gets (W\U) ⊗ I → W\V, by evaluating W ⊗ (W\U) → U first. This too needs W on the left.
- So (α, a, Inv(α · ρ)) on p gives the same data on W\p. By `cocart-as-comma-algebras.md` §3, W\p is cocartesian, with the lift W\ℓ.
- Then P at ⊤ for W\p is invertible, by GH Definition 3.2.2 (1) on underlying spaces. It is P for p at the parameter W. ∎

*For the definition:* W on the left is not a convention that could be changed alone. It goes with [I, X] = X/I in T E.

## 4. Tests

| p : E → X | Expected | Found |
|---|---|---|
| 1_X, X with a directed 2-cell φ : f ⇒ g | one structure | α = cod, ℓ = uni. P only forgets a contracted component. Unique by §1. The note's step 1 fails here |
| {0} → I | none | o fails: p α is constant at 0 and cod is not |
| X with the 2-cell φ, and E the two arrows f, g without it | none | **At single points P is invertible** wherever it can be stated. But α does not exist: T E has a 2-cell over φ from (g, f, φ) to (g, g, 1), and its image would lie over φ. The homs are not fibrations. So the form sees the hom clause |
| E over I with E₀ = ⊤, E₁ = BM, M = {1, z}, z z = z, one arrow h : e → ∗, h ; z = h | none | **All data but Inv(P) exist:** α(e, u) = ∗, ℓ = h, and α sends the arrow (e, u) → η(∗) given by h to z. P at (e, u) is M → {h}, not injective. So Inv(P) can't be dropped, and a, o, c do not replace it |
| ΣM → ⊤ with the endo-cell γ | only the trivial structure | ✓ as in the note, by P at W = I |

## 5. Items

| Item | Owner |
|---|---|
| Put the repairs T-1, T-2, T-3 into §4, and correct what is said of GH 4.5.6 there and in the S.2 row | "Prove the whole kernel sound" |
