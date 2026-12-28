# An accessible ∞-category with small limits is presentable

*2026-12-28, ledger E11. Thread "Prove the kernel sound in Rocq". Argument level, **read, holds** (`reviews/diagram-models-independent-reading-2026-12-28.md`). It supplies the citation that `reviews/accessibility-lemma-second-reading-2026-12-23.md` (point W) asks for: the ∞-version of Adámek–Rosický, Corollary 2.47. The lemma on first and last structures (`reviews/section-6-and-last-structures-check-2026-12-23.md` §4) uses it for first structures.*

**What the kernel needs is less than the title.** A first signature Δ has an accessible category of structures Str(Δ), with small limits. (form), (lift) and (unit) ask only for an initial object of it. Proposition 1 gives that, from one published statement.

> **Published** (Nguyen–Raptis–Schrade, *Adjoint functor theorems for ∞-categories*, arXiv:1803.01664v3, Prop. 2.3.2; opened). A locally small ∞-category with small limits has an initial object iff it has a small weakly initial set: a small set S of objects such that every object y has a map x → y from some x in S.

> **Proposition 1.** An accessible ∞-category 𝒜 with small limits has an initial object.

*Proof.* Let 𝒜 be κ-accessible. It is locally small, its κ-compact objects are an essentially small full subcategory 𝒜^κ, and every object y is a κ-filtered colimit of κ-compact ones (HTT §5.4.2). A κ-filtered diagram is not empty, so y receives a map from a κ-compact object. So a set of representatives of 𝒜^κ is weakly initial. ∎

> **Theorem 2.** An accessible ∞-category 𝒜 with small limits has small colimits. So it is presentable.

*Proof.* Let D : K → 𝒜 be a small diagram. A colimit of D is an initial object of 𝒜_{D/}, the ∞-category of cocones under D. This category has small limits, because a limit of cocones under D is computed in 𝒜: the projection 𝒜_{D/} → 𝒜 creates limits (dual of HTT 1.2.13.8). It is accessible, as the pullback of the restriction Fun(K^▹, 𝒜) → Fun(K, 𝒜) along the point D: functor categories from a small K are accessible (HTT 5.4.4.3), and so are pullbacks along accessible functors (HTT 5.4.6.6). By Proposition 1 it has an initial object. Accessible with small colimits is the definition of presentable (HTT 5.5.0.1). ∎

**Consequences.**
- The row of first structures, `kernel-soundness.md` S.2, has no open citation left.
- Last structures need a terminal object of an accessible category with small colimits. That category is presentable by definition, and presentable categories have limits (HTT 5.5.2.4).

*The HTT numbers are cited from memory or from the notes. The paper of Nguyen, Raptis and Schrade was opened.*
