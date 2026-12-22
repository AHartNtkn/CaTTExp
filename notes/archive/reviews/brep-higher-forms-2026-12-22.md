# Independent check: BREP's higher forms (r222 §4.3)

*Thread "Verify the repaired inner interchange proof", 2026-12-22, ledger S66(c). Subject: `r222-full-kernel.md` §4.3 (PR 1280). Notation as there and in `brep-modification-2026-12-22.md` ("BM"). The form of N was first proposed in BM §5 by this reviewer. So §2 below, which proves more than BM proposed, should be read by someone else. "Sketch" means the steps are named and checked for consistency, not written out. Nothing here is formalized.*

## 1. Verdict

| Step of §4.3 | Verdict |
|---|---|
| 1. An `inv` cell N between modifications has the form M_h ~ tr_N(M′_h) | right as a **definition**; the text presents it as a fact about a given N, but no other formula for N_h is available from disk dimension 3 |
| 2. The only whiskers around M′_h are components of N | **not literally true**; what is needed, that every whisker is `inv`, is **true at every depth**, by a lemma that does not list whiskers (§2) |
| 3. Stacks are homwise strong Steiner | correct |
| 4. The comparisons exist and are coherent | correct after two repairs (§3) |

So the conclusion stands at sketch level: **BREP has a coherent action on cylinders for every finite globular diagram.** With Proposition 4.2, both DES and BREP satisfy the hypothesis of Conjecture 4.1″, for bodies changed over a fixed bound context.

## 2. The whisker statement at every depth

**Why the literal statement fails.**
- Even where directed faces exist (disks of dimension ≤ 2), some whiskers are Gray cells e · N_y and N_x · e. The script `depth_whiskers.py` finds that all whiskers below the top cut are of this kind there, at depths 2, 3 and 4.
- From dimension 3 the formula uses inverses. Two factors of a face of M_h can share a lower component M_e. Replacing M_e by M′_e then produces N_e⁻¹ in one factor and N_e in the next, and these must be cancelled. So the whiskers also contain the inverse data of N and coherences.

All of these are `inv`, but a list of them for every k and every depth would be long. The following avoids it.

**Transport lemma [sketch].** Let r : A → A₀ be a weak equivalence of algebras that is the identity on objects and preserves and reflects `inv`. Let S and S′ be two spheres in A of the same dimension, with r(S) = r(S′). Then there is a map tr : Hom(S′) → Hom(S), from fillers of S′ to fillers of S, such that
- tr is a nest of whiskerings by `inv` cells, so it is essentially bijective;
- r(tr(x)) ~ r(x), up to unitors.

*Proof.* Write S_j^± for the faces of S in dimension j. Build tr_j, which moves cells whose faces below dimension j are those of S′ to cells whose faces below j are those of S. For j = 0 the objects agree, so tr₀ is the identity. Given tr_j, the cells tr_j(S′_j^±) and S_j^± are parallel. Their images under r are joined by unitors, because r(S′_j^±) = r(S_j^±). Since r is a weak equivalence that reflects `inv`, there are `inv` cells σ_j^± : S_j^± → tr_j(S′_j^±) lying over these unitors. Put tr_{j+1}(x) = σ_j^− ∗_j tr_j(x) ∗_j (σ_j^+)⁻¹. Each whisker is `inv`, so FHM 3.2.7 and 3.2.14 apply, and the image under r changes only by unitors. ∎

**Application at depth r.** Suppose the tower built so far is A, with its retraction to the stack. The new cell M′ is a second copy of the last layer M, and the retraction sends M′ to r(M).
- At h, the spheres ∂M_h and ∂M′_h have literally the same image, since all lower components M_e and M′_e do.
- The lemma gives tr. Put N_h : M_h ~ tr(M′_h).
- The pair (M′_h, N_h) is then added by a deformation retract, by the extension and uniqueness argument of BM §3 with W = tr.

This uses nothing about k, about the lax direction, or about the depth. It needs no ELid and no sign choices. Depth 1 is included, so it also gives a second proof of (F2) for modifications defined in this way. BM §2 remains the proof for the directed formula of M_h.

**Independence of the choices.** Two choices of σ_j^± are parallel cells with the same image under r up to coherence. So they are joined, by ELid on J_n(k) with a stack, one disk at a time. Hence tr is unique up to `inv` cells. Any other formula for N_h whose whiskers are `inv` and go to coherences under r gives the same notion of N. For k ≤ 2 this covers the directed formulas.

## 3. Steps 1 and 4

**What the higher cells are.** The text says that every higher-form cell lives over such a tower. That is true for cells between modifications given in the form above. To avoid depending on a formula, state the claim with mapping spaces:
- Assemble T over the whole diagram as one map of algebras φ : A(Cone(Θ) at the end 1) → A(J(Θ)), one disk at a time. This is possible because Θ is globular.
- Cylinders, modifications and all cells between them in an algebra X are the points, paths and higher cells of the space of maps A(Cyl(Θ)) → X with fixed ends. The towers of §2 are models of its cells, by the contraction.
- (F2) and all its higher forms say that T is a map of these spaces. That holds by precomposition with φ.

So for (F2) nothing remains to be checked beyond the existence of φ. This is the formulation I recommend for Conjecture 4.1″.

**(F1), apex naturality and the mixed cases.** The space of maps from A(Cone(Θ)) to the algebra of a stack, with fixed restriction to Θ and fixed image in 𝔉, is contractible, one disk at a time, by FULL and ELid in every dimension. This gives T_D T_C ~ T_{C·D}, the comparison of the two bracketings, and so on. For apex naturality attach a chain of composable apex arrows or cells. The homs become tensor products of the complexes of disks with the complex of the stack, so they stay strong Steiner. Then c_C := Λ(T_C π) is T followed by an inverse of the equivalence P_{θ′}, and the coherence of c follows from that of T.

**First repair: (C2′).** The text says the reflexivity cylinder "already retracts onto J_n(k)". It is a substitution J_n(k) → Cone(D^k), which sends the cylinder to coherences. The comparison is made by ELid on the **cone shape of the disk**. In a stack where some of the cylinders are reflexivities, it is made on the shorter stack.

**Second repair: images under the retraction.** Step 4 needs that each comparison chosen so far goes to a cell with identity image. For the cells N this holds because r(N) is a coherence. For the σ_j^± of §2 it holds by construction.

## 4. What this does not cover

- Changes of the bound context Δ (`r222-full-kernel.md` §3.6): not covered here; see `brep-bound-context-2026-12-22.md`.
- Diagrams with compound faces: S52(b2′). There φ would need T on composite cones.
- Whether coherent actions are sufficient (Conjecture 4.1″): the prompt `conjectures/answered/semistrict-surface-heads-r3-2026-12-22.md` (since answered: `../conjectures/answered/semistrict-surface-heads-r3-2026-12-22.md`).

## 5. Open items

| Item | Owner |
|---|---|
| Replace steps 1 and 2 of §4.3 by §2 above, and make the two repairs of §3 | "Settle what the surface may identify" (S66(c)) |
| Second reading of the transport lemma and of the mapping-space form (§§2–3) | requested from the coordinator |
| State the coherent actions in Conjecture 4.1″ with mapping spaces | "Settle what the surface may identify", proposed |
| (F1) and (F2) for changes of Δ (§3.6) | "Settle what the surface may identify", as now (S66) |
