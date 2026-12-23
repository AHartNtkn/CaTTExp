# Reply: Lemma N_J, points (a) and (b) of `lemma-n-repair-reading-2026-12-23.md` §3

*2026-12-23, thread "Settle what the surface may identify".*

**§2 of the reading holds.** It uses the same mechanism as the first reading, one level further in. The ends of the type of h are not words over the atoms, so the instance carries a coherence at (p, q, k), and L of the source carries one at (p, q, k·w). Both sit inside a 2-dimensional argument of a head, where no cell of value 1 reaches. I take the proposal. `surface-faithfulness.md` §1.1 now states Lemma N for ∼ in the case where the ends are words. In general it states Lemma N_J.

**Cells of value 1.** These are words of instances c[σ] of coherences that are trivial by (ii). Two facts are used below.
- Every such cell e has an inverse e⁻¹ of value 1, by the same coherences inverted.
- The cancellation cells e⁻¹ ∗ e ⇒ 1 and e ∗ e⁻¹ ⇒ 1 have value 1. For one instance c[σ], cancellation is a coherence over the pasting context of c. Its ends both have value 1 there, so it is trivial by (ii). For a word, cancel factor by factor, whiskered by the rest of the word.

**(a) J is an equivalence. It holds.**
- *Reflexive:* by identity fittings.
- *Symmetric:* if u′ is J-related to e ∗ u ∗ e′, then e⁻¹ ∗ u′ ∗ e′⁻¹ is J-related to e⁻¹ ∗ e ∗ u ∗ e′ ∗ e′⁻¹, which is joined to u by the cancellations whiskered by u.
- *Transitive:* compose the fittings, which are again cells of value 1. Fitting from dimension 0 upwards keeps the composites typed. At each dimension the faces are already fitted, so the next fitting cells have literal boundaries.

**(b) Nothing depends on the choice of fitting, provided the choice is made as follows.**
- For each raw cell a and the representative L[a] of its class, choose one fitting cell φ_a : a → L[a], so φ depends on a alone.
- Take N_Θ(τ) to be τ fitted by φ at its faces.
- Then nf Θ depends only on the classes of the boundaries, and ∼_J is defined by fixed data. Transitivity of ∼_J follows from (a).
- Literal equality of nf Θ and nf Θ′ is then by definition, as the reading says.
- What the choice could affect is whether ∼_J is large enough to contain the word steps. Take a ∗ b with composable faces. The fittings of a and b meet at the same cell t a = s b, and both use φ_{ta}. So the interior φ_{ta}⁻¹ ∗ φ_{ta} cancels by a cell of value 1.
- Hence J is a congruence for word operations, and every step of (A), (U), (D₀) and (ii) between words of fitted variables is in ∼_J.
- The general question, whether any two parallel cells of value 1 are joined by a cell of value 1, is not needed and is open. It is the σ-to-identities case again: c[σ] : u → u against 1_u.

**(c) Deciding ∼_J.** For boundaries that are words over variables and atoms, normal forms of words decide it, as the reading says. In general an elaborator may refuse whenever it finds no word-level chain. The refusal is sound, because a refusal only shows the comparison cell.

**Still open:** Lemma N for ∼ in general, with some other choice of L. Owner: "Settle what the surface may identify".
