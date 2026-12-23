# Check of `uniform-kernel-from-literature.md` §§2.1–2.2

*2026-12-23, thread "Check kernel derivations and research answers". This is an independent reading by hand, at argument level, for "Make the kernel uniform in CaTT style". It covers §2.1, signatures and cones as contexts, and §2.2, FULL as an instance of BREP. §2.3 is skipped, because certificates are leaving the kernel. For each proposal it asks whether the proposal is correct, whether it keeps the strength, and whether it really simplifies the kernel or only moves the complexity elsewhere.*

## Verdict

- **§2.1, cones as contexts: correct, the same strength, and a real simplification**, but with S3 (descent keeps its tables). The diagram, its labels and the filler table with most of (FIL) are replaced by ordinary typed entries. Every such cone is a finite limit, and every labelled limit is such a cone. The filler table's choice goes to whoever writes the boundary, but that is the surface's job, and the kernel only type-checks.
- **§2.1, signatures as contexts: correct at the strength claimed only with two precisions.** S1: "sources need only be `lim`" is not yet fully derived. S2: relative signatures, with sorts over a base, must be said to become entries.
- **§2.2, FULL as BREP: correct as packaging, but it moves the complexity rather than removing it.** The new entry π is of a different kind from the others: it is a judgment at a generic point, not a map out of W. That breaks two claims of §2.1, "every such Φ is a limit" and "(higher) is Φ at W ⊗ Dᵏ". It needs its own rule for cells (F1), and its own restriction where it enters `lim` (F2). Recommendation: adopt §2.1, and keep FULL as its own former unless F1 and F2 can be stated more simply than FULL is now.

## §2.1 Cones

**Every such Φ is a finite limit.** This is correct.

- An entry e : W → T is a product factor.
- An entry r : u → v is a pullback of [⟦Dᵏ⟧, T] → [∂Dᵏ, T] along the boundary that u and v give. The marked cotensor is used for ≡.
- The boundaries are maps out of the limit so far, built from its projections, from terms T → T′ over Γ, Δ, and from composition on cotensors. Those are coherences, and they are terms by BREP.

**Every labelled limit is such a Φ.** This is correct. A diagram (Θ, θ) with a table Ξ gives a cone context directly. Read the legs over variables as entries, and the cells over cells of Θ as entries whose boundary is written with Ξ's cells. Conversely, a cone context is the cone of the diagram read off from its entries. So the strength is the same, at Δ empty and at Δ non-empty.

**What goes away.** The diagram, the labels on its entries, and those parts of (FIL) that police limit cones. The rows of (FIL) that remain are about descent data.

**S3. Descent keeps a filler table.** §2.1 says this ("What is left of labels"), but proposal 1 of §0 reads as if tables go away altogether. They go away for limits only. The (FIL) clauses "a composite face of descent data is read through the entries for its heads" and "a descent entry is built only from …" stay, until the Kaposi–Kovács-style computation for fibrations is worked out. That should be in §0.

*Does the choice of fillers move to the user?* In the surface, yes: the elaborator must write the boundary p_{g∘f} as a term. In the kernel this is a simplification, not a move. The kernel checks that an entry is well typed, which it does anyway, instead of checking (FIL) against a table. The ambiguity that the table resolved, which filler for a composite, is resolved by the term that is written. Two choices give different cone contexts, related by an ordinary map, exactly as two tables do now.

## §2.1 Signatures

The entries X : ⋆, d : (S₁, …, Sₙ ▸ T), r : u → v and r : u ≡ v, with the labels as abbreviations (`signatures-reduced.md` §2), are correct. `inv` on a unary operation becomes an inverse e : T → S with two ≡ entries, and the present side condition "S `lim`" then follows from the general condition on targets. This is a good sign that the form is right.

**S1. "Sources need only be `lim`" is not yet fully derived.** `why-primitive.md` §2 records:

- × in `acc` is derivable except for P × (U ⊗ V);
- (PAR), nested signatures, is derivable only for boundaries that use the nested object through its recursor, with the other boundaries an open attempt.

So restricting sources to `lim` is, at present, a weakening at those two places. Either keep `acc` until they are settled, or list them as what is lost.

**S2. Relative signatures.** The sheet's sorts are over a base B, with a base model t_Δ and base parts d♭, d°, β♭, r°. This is what gives initial models over a given object. The proposal's X : ⋆ drops this without comment. It can be recovered as entries:

- p : X → B;
- for each operation, a cell d ; T(p) ≡ S(p) ; d♭, with d♭ a term over Γ;
- the same one level up for cells.

The models of the extended signature are the models with a model morphism to t, so the initial one is the relative initial model. This needs T(p), the action of a `lim` expression on the structure map. That action exists for every former in `lim`, but it should be stated. With it, the six base-part clauses of the sheet go away too, so this is a further simplification, not a loss.

## §2.2 FULL as BREP

The table of correspondences is right at k = 0:

- (FULL-form) and ι are (BREP-form) and the leg at h;
- (FULL-pr) is the leg at π, substituted at a point;
- (FULL-uni) and ε_h are (BREP-intro) and (BREP-β).

**F1. The cells.** The note says that a cell of cones has no component at π. But §2.1 defines (higher) as "the same Φ with W ⊗ Dᵏ in place of W". At W ⊗ Dᵏ the cone context contains π : Π(w ; h) for a generic point w of W ⊗ Dᵏ. To make that entry free, one needs that every point of W ⊗ Dᵏ comes from a point of W and a vertex of Dᵏ, and so lies in the prescribed boundary. No rule gives this. A generic point of a tensor cannot be decomposed in the kernel. So either:

- (a) BREP needs a separate definition of the cells of a cone, which skip π entries. That is (FULL-lift) under another name, so (higher) is no longer uniform; or
- (b) the decomposition of points of W ⊗ Dᵏ must be derived first, and it is not obviously derivable without FULL.

**F2. `lim` and V_d(F).** With Full an instance of ∀().Φ, "`lim` need not mention V_d(F)" makes ∀().Φ with π-entries a `lim` object.

- With Inv-entries only, these are limits: Inv at every point is the marked cotensor, given the detection of invertibility at points that (INV-pt) and (EQ-pt) derive. So they are safe targets of operations.
- With fibration-type entries they are not limits. Cocart at each point is not a limit condition. Allowing them as targets of operations in a signature changes what (INIT) must provide.

So `lim` must admit π-entries of Inv type only. That is again a special case, in place of V_d(F).

**Does it simplify?** It removes one former name and one row of (LIFT). In exchange, BREP's cones get a second kind of entry with its own cell rule (F1), and `lim` gets a restriction on that entry (F2). §2.1's claim that every Φ is a finite limit then holds only for the cones without π. The strength is unchanged, as the note says. The rule count is not really lower, and the uniform reading of (higher) is lost. Unless F1 can be stated as simply as (FULL-lift) is now, keep FULL as a former and adopt §2.1 alone.

## Open items

| Item | Owner |
|---|---|
| S1–S3 in §§0, 2.1 | "Rewrite the kernel summary sheet" |
| F1: the cell rule for π entries, or a derivation of points of W ⊗ Dᵏ | the same |
| F2: `lim` with π-entries of Inv type only | the same |
