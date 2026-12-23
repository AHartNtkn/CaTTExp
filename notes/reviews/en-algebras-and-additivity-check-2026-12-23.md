# Reading of `en-algebras-and-additivity.md`

*2026-12-23, "Find unbiased rules for the kernel", at the coordinator's request. By hand, argument level, the whole note.*

## 0. Verdict

**Theorems 1 and 2 and Corollary 3 hold**, for E_n-algebras as defined in §1 of the note. Step 1 of Theorem 2 needs one repair (E-1) and a word on variance (E-2). It can be replaced by a general lemma, Theorem F of `segal-families-by-modules.md` §4b, which is new and unread. With it the proof takes the variables one at a time and uses only Theorems C to E (§2 below).

**What is not shown** is said in §0 and §4, but not where a reader would take the results for the known theorems. For the definition of §1 additivity is currying. The theorem of Dunn and Lurie is the comparison with cubes, and that is open. I have added this to the statements (E-3).

| | Where | What |
|---|---|---|
| E-1 | Theorem 2, step 1 | "maps that preserve the point" are a *structure*, a cell f(∗) ≡ ∗, so B′ is not a sub-object on a class of arrows, and Theorem A does not give it. It is made from the arrows of the classifier out of ⊤, as L is made in §3 step 2 of `segal-families-by-modules.md`. In the same way B″ needs the slice over Δ^{n−1} first, and then Theorem A for "preserves cartesian arrows". Both are then cut down to their underlying (∞,1)-categories |
| E-2 | Theorem 2, step 1 | Theorem C takes a cartesian family over Δ. So B′ and B″ are to be taken in the form that classifies cartesian families, with (effective⁻) in place of (effective). Then the lift is the family wanted, and no change of variance is needed |
| E-3 | §0 items 2 and 3, Corollary 3 | say that additivity and recognition are for the definition of §1, and that additivity there is currying |

## 1. Step by step

- **§1.** The value at [0] is ⊤ in each variable, so the units of the n products agree, and the argument of Eckmann and Hilton applies. ✓
- **Theorem 1.** A functor into the full sub-object Alg_n(C) is a functor into Fun((Δᵒᵖ)ⁿ, C) with values in it. The terminal object and the products are taken at each place, so the conditions agree. ✓
- **Theorem 2, step 1.** The hypothesis for n − 1 says that N^{n−1} is an equivalence on groupoids of pointed maps, for all pairs Z₁^p, Z₁^q, and N^{n−1}(Z₁^p) ≃ A(1, –)^p. So B′ → B″ is fully faithful and hits every object. Each A(p, –) is merely one of the A(1, –)^p, so A is a map into B″. The lift is right, given E-1 and E-2. For n = 1 the maps are not asked to preserve a point, and there is nothing to prove. ✓
- **Step 2.** The Segal maps Z_p → Z₁^p are invertible, since N^{n−1} is fully faithful and they are pointed. Z₀ = ⊤. Theorem C gives Z with one object, merely, and hom Z₁. Its cells below n are merely identities, since those of Z₁ below n − 1 are. ✓
- **Step 3.** ✓ A natural map over Δ is a map of families that preserves cartesian arrows. Theorem 3 of `objects-from-their-squares.md` with ⊤ as vertices gives pointed maps.
- **Corollary 3.** ✓ A pointed (n−1)-connected groupoid is an E_n-monoid, and by Theorem 10 of `filtered-colimits-finality-lax-adjoints.md` the grouplike ones are these.
- **§4.** The statement of what is open is right. For k = 2 the configuration space is S^{n−1} up to homotopy. One precision: the space of operations is the part of Ωⁿ of the free E_n-monoid that uses each generator once *only if* the comparison holds. Without it, this part is the space of operations of the structure of §1.

## 2. Do Theorems C and D shorten it?

Step 1 has to apply Theorems C to E to a family that varies over Δ^{n−1}, and these theorems are stated over a groupoid of parameters. That is all that step 1 does, and it does it by an equivalence of classifiers. This argument does not depend on E_n-algebras. It gives

> **Theorem F.** Theorems C, D and E hold in families over any (∞,1)-category T.

I have written it in `segal-families-by-modules.md` §4b. Theorem 2 then has this proof, without an induction on the statement:

- Let A be an E_n-algebra. As a family over T := Δ^{n−1} it is a Segal family in the last variable, with vertices ⊤. By Theorem F it is the nerve of a family A¹ over Δ^{n−1} of pointed (∞,1)-categories.
- The nerve is fully faithful and keeps products. So A¹ satisfies the conditions of §1 in the variables that are left.
- Repeat, n times in all. The result is a pointed object Z with A ≃ Nⁿ(Z). Maps are carried along by Theorem F at each step. ∎

So the two proofs have the same content. The second is shorter once Theorem F is there, and Theorem F may be of use elsewhere, for instance for iterated spans (D32). I have not tried that.

## 3. Items

| Item | Owner |
|---|---|
| E-1 to E-3 | written into the note |
| Theorem F of `segal-families-by-modules.md` §4b | unread, a reader is asked for through the coordinator |
| The comparison with the little cubes | open, as in §4 of the note, "Check the strict inner interchange proof" |
