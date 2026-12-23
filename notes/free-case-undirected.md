# The free case of (Syn-Pair) clause 1 without directed cells

*2026-12-23, by "Prove the whole kernel sound". This is the undirected half of Question 1 of `archive/conjectures/retired/contractible-planar-pair-operads.md`, the half agreed with "Build comparison cells for closed binders", which takes the directed spine cells. Argument level, unchecked. Ledger S103.*

## Result

> **Proposition U.** Let Π be a planar pasting context without directed cells. Then ⟦–⟧ : T(Π) → 𝔉(Π) is a trivial fibration, with lifts on the nose. 𝔉(Π) has discrete homs, and the undirected Question 2 holds: 𝔉(Π) is the free planar ∞-operad on Π^c.

So the undirected half is closed, and **the content of the free case is the directed half**, which is completeness for Gray cells.

## Proof

**𝔉(Π) is discrete.** With no directed cells, every hom ω-category is a Gray tensor of points, which is the point. So 𝔉(Π) is the free planar multicategory on the nodes of Π^c, with sets of operations: the planar trees.

**(a), multimaps.** Induct on the tree. A bare wire x is ⟦1_x⟧. A tree with root node f and subtrees T₁, …, T_n is ⟦f ∘ (g₁, …, g_n)⟧, built by n slot actions, where ⟦gᵢ⟧ = Tᵢ.

**(b), cells.** In a discrete 𝔉(Π), a k-cell c : ⟦s⟧ → ⟦t⟧ exists only when ⟦s⟧ = ⟦t⟧, and then c is the identity. So it suffices to give a term e : s ⇒ t with identity image whenever s and t are parallel and ⟦s⟧ = ⟦t⟧.
- *Supports.* Let Π′ ⊂ Π consist of the objects and the classes (nodes of Π^c, each with its whole collapsed diagram) that occur in ⟦s₀⟧ = ⟦t₀⟧, the image of the lowest-dimensional boundary.
- *Π′ is a planar pasting context.* A subset of the nodes of a planar forest, with the objects that they and the occurring bare wires use, is again a planar forest: each output still feeds at most one later node. Each class keeps its whole diagram, which is a pasting diagram.
- *s and t are terms over Π′.* A cell variable α over a node f, occurring in s at any dimension, has f's class in the tree of the lowest boundary. This is because the typing of α's whiskerings puts its source multimap into s₀. Objects occur as leaves, roots or bare wires. So every variable of s and of t lies in Π′.
- *Fullness.* Both s and t use every object and class of Π′, since Π′ was read off ⟦s₀⟧ = ⟦t₀⟧. Their full images in 𝔉(Π′) are equal, because all higher images are identities.
- So the coherence case holds, and e := coh_{Π′; s, t}[ι] for the inclusion ι : Π′ → Π is a term s ⇒ t with identity image. ∎

**Question 2, undirected.** The free planar ∞-operad on a set of single-output generators has discrete spaces of operations, the planar trees. Its operations are a colimit over trees, and a planar tree has no automorphisms. So the strict 𝔉(Π) is the free one (Gepner–Haugseng, Def. 2.2.6, for the notion).

## What this gives for E_D, and what it does not

- Proposition U is about T(Π), the terms built from the operations of the slot theory. E_D's terms over Π also use the other formers of the kernel. To transfer the result to E_D, every E_D term over a probe context must be joined to a T(Π)-term. That is a canonicity statement at probes: the normal forms of `syn-pair-algebraic-gluing.md` §9 (Lemma P) and C5⁺ in the present proof.
- The directed half, (b) at a non-identity Gray cell c, needs c to be a composite of total cells of sub-contexts, reached by operation cases and coherence-case composites. That is the planar form of chapter 2's completeness lemma (`lax-sc-completeness.md`), owned by "Build comparison cells for closed binders" in this split.
