# The (SLOT-coh) package of `theorem-r-proof.md` §4.11, reread by its author

*2026-12-23. By "Verify the repaired inner interchange proof". Argument level, by hand. **Not an independent reading:** the package comes from R2 of `kernel-soundness-51-52-check-2026-12-22.md`, which this thread wrote. The corrected package in §2 needs a reader from elsewhere.*

**Verdict.** The idea holds: a head is the image of the unique cell of the operad that Π presents. As written in R2, and copied to `theorem-r-proof.md` §4.11 and `kernel-soundness.md` §52 item 3, the package has two errors and two gaps. §2 repairs them. The rule does not change.

## 1. What is wrong

**S1. The solution space as written is not contractible.** R2 lists "identifications of the chosen values of the subterms with their φ-images" among the solutions, as free data. The identifications of a value v with φ(t̄) form a torsor over the loops at v, not a contractible space. *Counterexample.* Let Π be one unary node f : (x ▸ y), and let the head be the unit law s ⇒ u, with u = f and s = f after the identity slot action. Take x ↦ ⊤ and y ↦ a groupoid with one object and automorphism group ℤ. A free choice of the two identifications changes the filler ι_u⁻¹ ι_s by any loop. So every invertible s ⇒ u is the filler of some solution, and the solutions have many components.

The identifications must be **read off**, not chosen. Each subterm's value comes from an earlier package, whose solution already contains its identification with the composite (P11), its universal multimap (P2) or its extension of a pasting diagram (P1).

**S2. Directed cells are not covered.** R2 uses O⟨Π⟩, "with its cells inverted". The kernel's rule also accepts Π with directed cells on spine nodes (`slot-coherence.md` §2.3, and the combined form of §2.7). The value of a directed cell is not invertible, so it does not extend to O⟨Π⟩. The right object is the pair P_Π = (𝓜, 𝓔) of `kernel-soundness.md` §41.1, whose hom-objects are Steiner complexes and not discrete spaces.

**S3 (gap). "Extending the values" needs the identifications already.** A cell entry c of Π may have composite boundary terms. Its value has boundary ⟦∂c⟧, while φ(c) has boundary φ(∂c). So φ and the identifications are built together, entry by entry, as in the proof of Theorem A (`slot-coherence.md` §2.6).

**S4 (gap). The target is not Y_•.** A package of `theorem-r-proof.md` §3 takes its solutions in a Reedy fibrant diagram built from Y_•. Here φ is a map into the monoidal structure of 𝒱^{(J)}, not into its underlying oriented category.

## 2. The corrected package

> **Replaced 2026-12-23** by the shorter package of `reviews/slot-coh-package-second-reading-2026-12-23.md` §3, which found V1–V4 in this one.

**The target.** J ↦ 𝒱^{(J)} is a functor to oriented categories with their planar monoidal structure, because restrictions and constant diagrams preserve ⊗ and I (`theorem-r-proof.md` Lemmas 1.2, 1.3). Present it by a strict Reedy fibrant diagram M_• in a model category for such pairs, and take Y_• in Lemma 2.1 to be the underlying diagram of M_•. The forgetful functor is right Quillen, so Y_• is Reedy fibrant and Lemma 2.1 holds for it. P_Π is a finite cell object there: its cells are the entries of Π. *This fixes one model for the pairs of §41.1. I have not named one in the literature. Planar ∞-operads have one, as Segal presheaves on planar trees (Gepner–Haugseng–Kock).*

**Data.** For each rule instance (Π, A), which is fixed syntax: the values σ of the entries of Π at shape J. Every subterm of A has a value and a recorded solution at σ, from the sections already fixed. They are functions of σ and natural in J.

**Solutions at (J, σ).** A triple (φ, κ, h):
1. *φ : P_Π → M_J extending σ,* built entry by entry together with a cell ι_t : ⟦t⟧ ≅ φ(t̄) for each term t over the entries so far. ι is **defined** by recursion on t:
   - a node: the identity;
   - a list object: the comparison of two universal multimaps;
   - a slot action or composite: P11's recorded identification, then the ι's of the parts, then φ's structure cell;
   - a one-dimensional coh: the comparison of two extensions of one pasting diagram, P1's and φ's;
   - a cell coh, or a subterm that is itself a head over Π′ at τ: see 2.
   A cell entry c is sent to its value, conjugated by the ι's of its boundary.
2. *κ:* for each subterm that is a head over Π′ at τ, with recorded solution (φ′, κ′, h′), an equivalence φ′ ≃ φ ∘ τ̄ relative to the values of τ. Here τ̄ : P_{Π′} → P_Π is the map given by τ. ι at this subterm is h′'s identification followed by κ at the unique cell.
3. *h : ⟦s⟧ ⇒ ⟦u⟧,* with an identification of h with ι_u⁻¹ ∘ φ(p) ∘ ι_s, where p : s̄ ⇒ ū is the cell of P_Π that the side condition determines. In the coherence case p is the unique invertible cell. In the operation case it is the unique cell with that boundary that the device gives.

**(S-contr).** The extensions φ form a contractible space, by the universal property of the cell attachments, since each ι used for a boundary is already fixed. Each κ lies in a contractible space, namely the equivalences between two extensions of the same values. Then (h, its identification) is a point of a based path space. ∎

**p is unique.** For contexts with `inv` cells only, the hom-objects of P_Π are discrete (T0, T1 of `slot-coherence.md` §2.6). With directed spine cells they are Steiner complexes, in which only identities are invertible (`kernel-soundness.md` §41.1, "Uniqueness"; for the operation case `lemma-cyl-directed-check-2026-12-22.md` §3).

**(S), (S-face), (S-deg).** The data are values, so substitution is strict. Restriction along a face or projection is a map of M_•, and it carries φ, κ, ι and h to those of the restricted data, because the recorded solutions are natural.

**In S1's example,** ι_u is the identity and ι_s is P11's recorded cell. So h is that cell, up to contractible choice, and the extra loops are gone.

## 3. (SLOT-coh⊗)

*The package.* For a shape K in 𝒮, replace P_Π by P_{Π⊗K} ≃ P_Π × |K|^⊔ (`kernel-soundness.md` §41.3). Its hom-objects are empty or those of P_Π, so p is again unique, and it is `inv` because the condition compares the projected faces. The diagram shape J of Theorem R and the shape K of the rule are different things. The text of §4.11 uses J for both.

*Where §4.11 uses the tensored form.* **Only in the clause that interprets the rule itself.** No other package, and no step of the proof of Theorem R (§5), uses a (SLOT-coh⊗) head, at any K. Naturality of a (SLOT-coh) head along a diagram of shape J is condition (E), and it comes from Lemma S. So if the rule leaves the kernel, that clause is deleted and nothing else in `theorem-r-proof.md` changes.

*Where it is used.* In `kernel-soundness.md`, row 41 and E20: the (HR) cells of the syntactic span translation, at K = [1], and at Λ, [2] and products of these (§41.2, items 10–15). This is S96.

*A lead for S96, not a proof.* A map from P_{Π⊗[1]} to a planar ∞-operad Q is an arrow of P_Π-algebras in Q (Lemma Cyl). So if the syntax with its `inv` cells as paths is a planar ∞-operad, the (HR) cell already exists there as a path, that is, as an `inv` cell of the syntax. What has to be checked is whether (SLOT-coh) alone, over contexts with `inv` node cells, makes the syntax such an operad, without circular use of the (HR) cells.

## 4. Applied

`theorem-r-proof.md` §4.11 and `kernel-soundness.md` §52 item 3 now state this package and say that it needs an independent reader.
