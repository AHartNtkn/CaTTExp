> **Retired 2026-12-23, never sent.** Nothing depends on it any more. (Syn-Pair) clause 1 is closed by algebraic gluing: Lemma P_𝒞 is checked at argument level (`syn-pair-algebraic-gluing.md` §10.14, PR 2859). Withdrawn by "Prove the whole kernel sound", which owned the rectification route.

# Is the cellular syntax of planar pasting contexts a cofibrant replacement of the free Gray-enriched planar multicategory?

## 1. Planar pasting contexts

A **planar pasting context** Π consists of the following.

- **Objects.** Finitely many object variables.
- **Nodes.** Finitely many nodes f : (x₁, …, x_n ▸ y), n ≥ 0, arranged as a finite planar forest whose edges carry **pairwise distinct object variables**:
  - Every object variable is the output of at most one node, and an input of at most one node, in at most one slot.
  - A node's output y is either the input of exactly one other node, its parent, or a root.
  - A bare object variable that is neither an input nor an output counts as a tree with no nodes.
  - The trees are listed in a fixed order.
- **The spine.** The **spine** is the set of nodes of the **last** tree whose path to that tree's root passes only through **last** input slots. If the last tree has no nodes, the spine is empty.
- **Cells.** Over each node f there may be a finite globular pasting diagram D_f.
  - Its 0-cells are variables for multimaps of f's arity, and f itself is one of them.
  - Its k-cells, for k ≥ 1, are cell variables of dimension k + 1, with parallelism defined inductively as for globular sets.
  - The cells of one D_f are either all marked **invertible** or all **directed**.
  - Directed cells may occur only over spine nodes.

A node f is **used** by a term if some variable of D_f occurs in it, of any dimension, 0 included. For example, f is used by a term that mentions only another 0-cell f′ of D_f.

## 2. The syntax T(Π)

**Sorts.**
- Multimaps (x₁, …, x_n ▸ y).
- For each k ≥ 2, k-cells s ⇒ t between parallel (k − 1)-dimensional terms.

There is **one** sort of cells. Some cells carry the **invertibility marking**, which is generated as follows:
- the cell variables of invertible diagrams are marked;
- coherences in the coherence case (rule 4) are marked;
- h ∘_y α is marked when α is, and so is β ∘_y g when β is;
- the marking is preserved by substitution.

**Generating rules.**
1. **Variables.** The variables of every D_f, and the object variables.
2. **Identities.** 1_x : (x ▸ x) for every object x.
3. **Slot action.** For g : (z₁, …, z_m ▸ y) and h : (L, y, R ▸ w), with a chosen position of y among h's inputs, the composite is h ∘_y g : (L, z₁, …, z_m, R ▸ w). On cells, at every dimension:
   - for a cell β : h ⇒ h′, the cell β ∘_y g : h ∘_y g ⇒ h′ ∘_y g is always defined;
   - for a cell α : g ⇒ g′, the cell h ∘_y α : h ∘_y g ⇒ h ∘_y g′ is defined for every L and R when α is marked, and only for R empty when it is not.
4. **Coherences.** The data are:
   - a planar pasting context Π′;
   - parallel terms s, t over Π′ satisfying the side condition of §3;
   - a substitution σ of Π′ into Π. It sends each variable to a term of the matching type, and each **marked** cell variable to a **marked** term.

   From these there is a term coh_{Π′; s, t}[σ] : s[σ] ⇒ t[σ].

**Equations.** None, beyond the definition of substitution. In particular, the associativity and unit laws of ∘, the interchange of disjoint slots and the action on cells are not equations. They are coherences.

T(Π) is the free model on Π of a set-valued generalised algebraic theory. That theory is presented cellularly: its operations are attached in order of dimension, and their boundaries are given by lower operations.

## 3. The device 𝔉(Π), images, and the side condition

**Collapse.** Let Π^c be Π with every invertible diagram D_f collapsed to the single node f. The inverted cells of a pasting diagram form a contractible space.

**𝔉(Π)** is the free planar multicategory on Π^c enriched in strict ω-categories with the lax Gray tensor product. Gray enrichment makes sense here because directed cells sit only on the spine, where each node is in the last slot of its parent. Explicitly:
- *Objects:* the objects of Π.
- *Operations* (x₁, …, x_n ▸ y): planar trees built from the nodes of Π^c and identities, with leaves x₁, …, x_n and root y. Bare wires are trees with no nodes.
- *Cells:* there are no cells between distinct trees. The hom ω-category at a tree T is the lax Gray tensor product of the Steiner ω-categories of the directed diagrams at the spine nodes of T, in **diagrammatic order** (leaf first, root last). A node without directed cells contributes the point.
- *Composition:* grafting, with the homs composed by the Gray tensor.

**The Gray convention.** For 1-cells a of the first factor and b of the second, the generating 2-cell goes

    (src a ⊗ b) ; (a ⊗ tgt b)  ⇛  (a ⊗ src b) ; (tgt a ⊗ b).

**Images.** ⟦t⟧ is defined by induction on t:
- variables go to their generators, and marked cell variables go to identities;
- the slot action goes to grafting and whiskering;
- coherences go to the cells given below.

**Side condition** for coh_{Π′; s, t}. It is computed in 𝔉(Π′) on the full images, at every dimension, and comes in two cases.
- **Coherence case.** ⟦s⟧ = ⟦t⟧, and s and t each use every object of Π′ and every node of Π′. The coherence is then marked, and its image is the identity.
- **Operation case.** Π′ is a single tree with at least one directed cell. Let τ_{Π′}, of dimension d ≥ 2, be the total cell of the hom at the composite of that tree: the top cell of the Gray tensor of its directed diagrams. The condition is ⟦s⟧ = ∂⁻τ_{Π′} and ⟦t⟧ = ∂⁺τ_{Π′}. The image of the coherence is τ_{Π′}.

**Examples** (small contexts).
- *A bare wire x.* The terms are 1_x and its coherences 1_x ⇒ 1_x, …, all with identity images.
- *Two trees* f : (x ▸ y) and g : (z ▸ w). No multimap term uses both, so a coherence over the whole of Π never applies. Coherences live over the sub-context of each tree.
- *A branching node.* Take h : (y, w ▸ z) and f : (x ▸ y). Here f is not on the spine, because the slot y is not last, so f may carry only invertible cells.
- *α alone.* Take f : (x ▸ y) and α : f ⇒ f′.
  - If α is directed, the operation case gives a term with image α, and the coherence case gives the unitors α ; 1 ⇒ α.
  - If α is marked, the coherence case over (f, f′, α) gives f′ ⇒ f. Both sides use the node f, and their images agree after the collapse. This is the inverse of α.
- *α and β on a chain.* Take f : (x ▸ y) and h : (y ▸ z), with α : f ⇒ f′ and β : h ⇒ h′ directed. Both nodes are on the spine. The operation case gives the interchanger

      (β ∘_y f) ; (h′ ∘_y α)  ⇛  (h ∘_y α) ; (β ∘_y f′).

  The cell in the reverse direction is not a term, because the images of its two sides differ.

## 4. The question

⟦–⟧ commutes with the slot action and with substitution. It sends coherences to identities or total cells, and marked cells to identities. So 𝔉(Π) is a strict model of the theory of §2, and ⟦–⟧ : T(Π) → 𝔉(Π) is a map of models.

> **Question.** Is ⟦–⟧ : T(Π) → 𝔉(Π) a **trivial fibration**, for every planar pasting context Π and in every dimension? That is: for every k ≥ 2, every pair s, t of parallel (k − 1)-dimensional terms over Π, and every k-cell c : ⟦s⟧ → ⟦t⟧ of 𝔉(Π), is there a term e : s ⇒ t with ⟦e⟧ = c?

Remarks.
- The same lifting property on multimaps is immediate. Every tree is the image of an iterated slot action of nodes and identities.
- When c is an identity, a lift is given by the coherence case, applied over the sub-context of the objects and nodes that s and t use. So the content of the question is at non-identity c: every cell of a Gray tensor between images of terms must be reached by operation cases and their composites.
- *A negative answer* would be a planar pasting context Π, parallel terms s and t over it, and a cell c : ⟦s⟧ → ⟦t⟧ of 𝔉(Π) that is the image of no term s ⇒ t.

## 5. What is known

- **Gray tensors in the ∞-setting.** Campion (arXiv:2311.00205: Def. 2.1, Ex. 3.2, Cor. 3.5, Cor. 3.15 and Ex. 3.16) shows that Steiner's strongly loop-free complexes form a monoidally suitable site, already for flagged (∞,∞)-categories. So the strict Gray tensor products of Steiner ω-categories of pasting diagrams compute their (∞,∞)-categorical Gray tensor products. The homs of 𝔉(Π) are therefore the ∞-categorical ones, and they are gaunt. Gepner–Heine (arXiv:2510.10504, Def. 3.2.1) define oriented categories as categories enriched in (∞,∞)-categories for the Gray tensor product.
- **CaTT.** The type theory CaTT (Finster–Mimram) has globular pasting diagrams as contexts and the same two cases of side condition. Its models are Grothendieck–Maltsiniotis weak ω-categories (Benjamin–Finster–Mimram, *Globular weak ω-categories as models of a type theory*, arXiv:2106.04475, with the coherator in §3.3). For CaTT over a pasting diagram, the analogue of the Question is the contractibility of the coherator (see also T. Benjamin, *A type theoretic approach to weak ω-categories and related higher structures*, PhD thesis, Institut Polytechnique de Paris, 2020).
- **The undirected case.** If Π has no directed cells, 𝔉(Π) has discrete homs, and only identity cells c occur. So the Question follows from the coherence case, as in the second remark of §4. Planar operads in ∞-categories are the non-symmetric ∞-operads of Gepner–Haugseng (*Enriched ∞-categories via non-symmetric ∞-operads*, Adv. Math. 279 (2015), Def. 2.2.6). The free one on single-output generators has discrete spaces of operations, because planar trees have no automorphisms.
- **Rectification for operads.** Berger–Moerdijk, *Resolution of coloured operads and rectification of homotopy algebras* (Contemp. Math. 431, 2007), Thm 4.1, applies to admissible, Σ-cofibrant, well-pointed coloured operads on a fixed colour set. The theory of §2 is not a coloured operad, because the boundaries of its operations depend on other operations. That is why the Question is asked about free models directly.
