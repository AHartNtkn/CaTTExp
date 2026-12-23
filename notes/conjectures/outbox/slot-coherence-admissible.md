# Coherence over aspherical planar computads from coherence over pasting contexts

## 1. Planar ∞-operads

A planar (non-symmetric) ∞-operad O has a set of colours. For each list of input colours x₁, …, xₙ (n ≥ 0) and each output colour y it has a space of operations O(x₁, …, xₙ; y). Composition is associative and unital up to coherent homotopy. Any standard model will do, for example the planar analogue of Segal presheaves on trees, using the category of planar trees. No completeness condition is imposed on the colours. O is **discrete** when every space of operations is homotopy equivalent to a set.

## 2. Computads and terms

Computads and their terms are defined together, by induction on the length of the computad.

**Computads.** A finite planar computad Γ is a list of entries. Each entry is one of:
- an *object* x;
- a *node* f : (x₁, …, xₙ ▸ y), with n ≥ 0 and the xᵢ and y earlier objects;
- a *cell* c : a ⇒ b of dimension k ≥ 2, where a and b are parallel (k−1)-dimensional terms over the earlier entries (see below).

**Terms over Γ.** Terms have a dimension and a type, given as follows.
- *Dimension 1 (maps).* A map of type (x₁, …, xₙ ▸ y) is one of:
  - a node of that type;
  - the identity 1_x : (x ▸ x);
  - a composite m ∘ᵢ m′, plugging the output of m′ : (z⃗ ▸ xᵢ) into the i-th input of m : (x⃗ ▸ y). Its type is (x₁, …, x_{i−1}, z⃗, x_{i+1}, …, xₙ ▸ y).
- *Dimension k ≥ 2 (cells).* A cell of type a ⇒ b, for parallel (k−1)-dimensional terms a and b, is one of:
  - a cell entry of Γ of that type;
  - an *operation of a weak ω-groupoid* inside one space of operations: identities, composites, inverses and the coherences of Finster–Mimram's type theory CaTT (*A type-theoretical definition of weak ω-categories*, LICS 2017), applied to cells with the same input and output colours;
  - a *whiskering* on either side of a composite. If c : a ⇒ b is a k-cell between maps of type (z⃗ ▸ xᵢ), then m ∘ᵢ c : m ∘ᵢ a ⇒ m ∘ᵢ b. If c : a ⇒ b is a k-cell between maps of type (x⃗ ▸ y), then c ∘ᵢ m′ : a ∘ᵢ m′ ⇒ b ∘ᵢ m′. Both are defined on cells of every dimension, by the same formula on boundaries;
  - a *base coherence* coh_{Π,A}[σ] (§3).

Parallel means: same type, and, for k − 1 ≥ 2, the same source and target.

**The presented operad.** Γ presents a planar ∞-operad O⟨Γ⟩. It is free on the nodes, and each cell c : a ⇒ b of dimension k is attached as an invertible cell. That is, the attachment is a pushout along the free map on S^{k−2} → D^{k−1} at c's arity, where the sphere is the boundary given by the interpretations of a and b. Γ is **aspherical** when O⟨Γ⟩ is discrete.

## 3. Base coherences

A **base context** is a planar computad Π with the following property. Every cell of Π lies between nodes, or between cells whose boundaries eventually lie between nodes, and never between composites. In each space of operations Π(x⃗; y), the nodes of that type and the cells above them form a globular pasting context in Batanin's sense, with nodes as its 0-cells. This allows any number of nodes of one type, so two unrelated nodes f, g : (x ▸ x) are allowed: each is its own one-point pasting context. A **class** of Π is a connected component of the nodes under its cells.

The **collapse** of a map term over Π sends each node to its class, and then reads the term in the free strict planar operad on the classes, where identities and composites are strict. Its value is a planar forest of classes.

A **base coherence** is coh_{Π,A}[σ] where:
- Π is a base context;
- A is a cell type a ⇒ b over Π, of dimension k ≥ 2, built from the term formers of §2;
- the *lowest maps* of A agree under collapse. These are the two maps reached by repeatedly taking sources and targets of a and b, down to dimension 1. They are parallel maps of one type (x⃗ ▸ y), and the condition asks that they have the same collapsed forest;
- σ is a substitution from Π into the ambient computad. It sends objects to objects, nodes to maps of the corresponding type, and cells to cells of the corresponding type, compatibly with boundaries.

Base coherences include associativity, units and interchange of disjoint inputs, at every level, and their naturality in invertible cells in any input. They are sound: in any planar ∞-operad Q, an interpretation of Π extends to O⟨Π⟩ → Q, which is unique up to contractible choice because O⟨Π⟩ is discrete. The coherence is then the image of the essentially unique path between the two lowest maps, and of its higher analogues.

## 4. What is known

- **Squier's theorem for planar operads.** Suppose the 2-cells of Γ, read as rules between planar trees, are terminating and confluent, and that their critical branchings at every level are filled by cells of Γ. Then O⟨Γ⟩ is discrete, and its components are the normal forms. In the orthogonal case (no critical pairs) the proof collapses a cube complex of sets of independent redexes, along the innermost-leftmost redex. For the strict and polygraphic background see Guiraud–Malbos, *Higher-dimensional normalisation strategies for acyclicity* (Adv. Math. 2012, arXiv:1011.0558).
- **A comparison.** For every Γ, O⟨Γ⟩ is discrete iff the strict free (ω,1)-planar operad on Γ is acyclic in dimensions ≥ 2. Here acyclic means that any two parallel cells of dimension k ≥ 2 are joined by a (k+1)-cell. The entries of Γ are read through their strict images.
- **Naturality in CaTT.** For CaTT without operadic structure, naturality of coherences along cells is a meta-operation that produces CaTT terms, for variable sets of a restricted form (Benjamin–Markakis–Offord–Sarti–Vicary, *Naturality for higher-dimensional path types*, arXiv:2501.11620).
- **An example.** Let Γ = (x₀, x₁, y₀, y₁, e_x : (x₀ ▸ x₁), e_y : (y₀ ▸ y₁), f₀ : (x₀ ▸ y₀), f₁ : (x₁ ▸ y₁), s : f₁ ∘₁ e_x ⇒ e_y ∘₁ f₀). The cell s lies between composites, so Γ is not a base context. It is aspherical. Write ρ_m : m ∘₁ 1_x ⇒ m for the right unit coherence, which is a base coherence over (x, y, m : (x ▸ y)). Let
  - P := (ρ_{f₁} ∘₁ e_x) ; s, a 2-cell (f₁ ∘₁ 1_{x₁}) ∘₁ e_x ⇒ e_y ∘₁ f₀;
  - Q := ν ; (s ∘₁ 1_{x₀}) ; ν′ ; (e_y ∘₁ ρ_{f₀}), with the same ends. Here ν : (f₁ ∘₁ 1_{x₁}) ∘₁ e_x ⇒ (f₁ ∘₁ e_x) ∘₁ 1_{x₀} and ν′ : (e_y ∘₁ f₀) ∘₁ 1_{x₀} ⇒ e_y ∘₁ (f₀ ∘₁ 1_{x₀}) are base coherences over the evident base contexts.

  The 3-cell type P ⇛ Q has a term built from three base coherences:
  - the naturality of ρ in an invertible cell p : a ⇒ b between two nodes, substituted at p := s;
  - one coherence over (x₀, x₁, y₁, e_x, f₁);
  - one coherence over (x₀, y₀, y₁, f₀, e_y).

## 5. Questions

1. **(Main.)** Let Γ be a finite aspherical planar computad, and let A = (a ⇒ b) be a cell type over Γ, in the sense of §2, whose two lowest maps lie in one component of O⟨Γ⟩. Does A have a term, that is, a term built from Γ's entries with the term formers of §2, whose only coherences are base coherences substituted into Γ? Prove this, or give a counterexample (Γ, A).
2. **(A special case.)** Answer 1 for the iterated cylinders C(Π), C(C(Π)), …, of a base context Π. Here C(Π) has:
   - two copies x₀, x₁ of each object, and a node e_x : (x₀ ▸ x₁);
   - two copies f₀, f₁ of each node f : (x₁, …, xₙ ▸ y), and an invertible 2-cell s_f : f₁ ∘ (e_{x₁}, …, e_{xₙ}) ⇒ e_y ∘₁ f₀. Here f₁ ∘ (e_{x₁}, …, e_{xₙ}) means the composites ∘ₙ, …, ∘₁ in that order. For n = 0 it is s_f : f₁ ⇒ e_y ∘₁ f₀;
   - two copies c₀, c₁ of each cell c : a ⇒ b of Π, and an invertible cell σ_c of one dimension higher, from (c₁ whiskered by the e's) followed by S_b to S_a followed by (e_y whiskered by c₀). Here S_t is the composite of the s_f along a map term t, built by recursion on t.

   C(C(Π)) is C applied to C(Π), with its cells now lying between composites, by the same formulas.
