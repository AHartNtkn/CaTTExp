# Coherence of planar substitution: the former (SLOT-coh)

*2026-12-22, thread "Settle chapter 8's multimap judgment" (ledger S40(e1)). Asked by the C5⁺ gluing check (`archive/reviews/c5plus-gluing-check-2026-12-22.md` §1.2): can the coherence of `nest`, `unit`, `swap` and ⟪L, α, R⟫ be derived from the current rules? If not, give the most general rule that supplies it in CaTT's style, and say which clauses it makes redundant. Agda: `Binder/BrepMMSlot` (module `SlotCoh`), `Binder/BrepMMSlotCohExamples`.*

## 0. Result

1. **Derivable now: almost nothing beyond the reviewer's partial reductions.** No current rule relates composites of slot laws that differ as composites, such as `nest ; nest⁻¹ ⇒ 1`, at a generic target (§1). CaTT's `coh` only reassociates and whiskers such composites. No derivation is known, and non-derivability is not proved. I have not proved that the coherence is underivable, and the proposal makes that question moot, because it retires the formers whose coherence was in doubt.
2. **The rule: (SLOT-coh), a `coh` former for planar substitution.** Its contexts are planar pasting contexts. Its side condition is chapter 2's coherence clause, decided in the free planar multicategory on the context instead of 𝔉(Γ) (§2). It is the analogue of CaTT's `coh` for the multimap judgment: the slot action stays a primitive term former, as composition of 1-cells is in a computad, and all its laws, at every level, are instances of one rule.
3. **Redundant clauses** (§3):
   - `nest`, `unit` and `swap`, in both directions, are instances, with the same telescope and the same type. This is checked in Agda at every parameter in {0, 1, 2}⁵.
   - Their inverse laws, the pentagon, the agreement of `nest` with `swap`, and every higher coherence between composites of them are also instances.
   - ⟪L, α, R⟫ with R empty is an instance of the cell form (§2.3), which is stated here but not yet in Agda.
   - ⟪L, α, R⟫ with R nonempty and its `inv` tower stays a clause.
4. **What C5⁺ gets, and what it still needs.** (SLOT-coh)'s heads are interpreted like `coh` heads, as fillers in one package (§4). This gives the coherence of the slot laws *on maps*: inverse laws, pentagon, `nest` against `swap`. That the syntax then presents a coherent planar ∞-multicategory is the analogue of "CaTT's syntax is a weak ω-category" (argument level, conjectural in full). **Still open for C5⁺:** naturality of the slot laws in invertible cells in *every* slot, which a monoidal structure on 𝓕₀ needs. The bare form has no cell entries, and §2.3 allows cells only on the right spine (§4).

## 1. What the current rules give

**The cell-producing rules.** A cell whose type mentions the slot action can come from:
- `coh`. Its own context and type are head-free (spec §1.4; `Binder/Typing.cattSide` rejects every binder occurrence), so a `coh` type never mentions ⟪L, –, R⟫. A substituted `coh` can only whisker or compose cells that already exist.
- The universal packages: BREP's β, η and Λ on cells, INIT's and lim's `uni`, and the residual rows. Each gives cells between maps *into or out of a universal object*, relative to its legs.
- (DES), for marked cells.
- The slot formers themselves.

**What follows.**
- *Inverse laws.* If `nest` were marked `inv` (sound, since its interpretation in 𝒱 is an invertible cell), (DES) would give an inverse with its inverse laws. But that inverse is (DES)'s `linv`, not the reverse former `nest⁻¹`, and nothing relates the two. The loop `nest ; nest⁻¹` stays a free 2-cell.
- *Reduction to generic data* (the gluing check §1.2). By β on cells, the loop λ(f, g) at given f and g is the image of the loop at the generic g, and then at the generic f. So λ is determined by automorphisms a_A of identities, natural in A and trivial at A = ⊤. This gives λ ≃ 1 at every point ⊤ → A. For a general object A there is no filler, because the kernel has no density rule. The same holds for the pentagon and for `nest` against `swap`: each reduces to a loop at identities, and none closes.
- *Why it cannot close by packages.* The target Z of a slot-law cell is a generic object with no universal property. The only universal objects involved are the inputs' residuals, and currying a slot law into a residual (Λ on cells) gives a cell that still contains the slot law (`nest` is used to state β itself: β is ⟪A, Λt⟫ ; e^ℓ ⇒ t). So no package removes the slot former.

**Non-derivability itself** would need a model of the kernel in which `nest ; nest⁻¹` is interpreted by a non-trivial loop. It cannot be 𝒱, where every such loop is trivial. I have not built one, and it is not needed: under (SLOT-coh) the old formers are instances, so no kernel is left in which their coherence is in question (§3).

## 2. The rule

### 2.1 Planar pasting contexts

A **bare planar pasting context** Π is a closed context whose entries are
- **objects** x : ⋆, and
- **nodes** f : (x₁, …, xₙ ▸ y), n ≥ 0, where the xᵢ and y are earlier object entries.

There is no shape condition: any multigraph of single-output nodes. Chains of unary nodes are L's one-dimensional pasting contexts, and planar trees are the composable configurations. Contexts that are not trees are harmless, because only full terms are compared (§2.2), and the device stays discrete (§4).

### 2.2 The rule and its side condition

*2026-12-23: superseded as a rule by `one-pasting-rule.md` and spec §8.1, where a planar tree is a pasting context of the one coherence rule and composition is a coherence. The device below is restated **hom by hom** there: for a tree T whose shapes stand together in its input word, the hom from the word to the root is the Gray tensor Θ₁ ⊗ … ⊗ Θ_m of the vertices' cell diagrams, in the order of the word, grafted along T. On a tree without cells it is the free strict monoidal category below. On a chain it is 𝔉(ΣΘ₁ ∨ … ∨ ΣΘₙ) of chapter 2, so the two devices are one definition (`reviews/one-pasting-context-check-2026-12-23.md` §2).*

```
(SLOT-coh)    Π ⊢ A    SC_mm(Π, A)    Γ ⊢ σ : Π
             ──────────────────────────────────
                  Γ ⊢ coh^mm_{Π, A}[σ] : A[σ]
```

A = (s →_B u) is a cell type of dimension ≥ 2 over Π. Its terms are built from:
- Π's variables;
- list objects ⟪X₁ … X_k⟫;
- slot actions ⟪L, t, R⟫;
- `coh` (L's coherences);
- (SLOT-coh) itself.

No other head is allowed. That is what keeps the rule clear of the head-free repair of spec §1.4: every head in A is interpreted by the device, and none is opaque.

**The device.** Let F_mm(Π) be the free strict monoidal category on Π's nodes. Each node is a generator x₁ ⊗ … ⊗ xₙ → y. Because every generator has one output, every map of F_mm(Π) is uniquely a tensor of planar trees. So images are planar forests, and equality of images is structural.

Every map term t over Π has an image ⟦t⟧. The cases are:
- A node goes to its generator.
- A list object goes to the concatenation of its flattened entries.
- ⟪L, t, R⟫ goes to 1_L ⊗ ⟦t⟧ ⊗ 1_R.
- A one-dimensional `coh` (necessarily over a chain) goes to the composite of the images of its arguments.

**The side condition.** Let s₀, u₀ : X → Y be the two maps at the lowest level of A. Then

  SC_mm(Π, A) :⟺ ⟦s₀⟧ = ⟦u₀⟧, and s₀ and u₀ each use every variable of Π.

This is chapter 2's coherence clause (§2.2), with 𝔉(Γ) replaced by F_mm(Π). Over a bare Π every cell term is built from invertible coherences, so its image is an identity, and the condition at higher levels reduces to the lowest level. A bare Π has no cells, so there is no operation case.

### 2.3 Cells on the spine (the general form)

To cover ⟪L, α⟫ for a lax α, let a node carry a pasting context of L-cells in its hom, as an L pasting context does. Call a node a **spine node** if it lies in the **last tree of the forest** and every slot on its path to that tree's root is the last slot, so no input stands to its right. Π must also be **linear**: each node and each wire is used once, that is, the object variables on the forest's edges are distinct, each the output of at most one node and an input of at most one. The trees, their order and the spine are read off this multigraph, not off the order of the context: with h : (y, w ▸ z) and f : (x ▸ y), f is in the slot of h with w on its right, so it is not a spine node, wherever it is listed. *(Read on the graph whose vertices are the homs' pasting contexts of cells, directed and `inv` together. A node with its cells is one vertex, as ⟪L, α⟫ requires. `hr-without-a-rule.md` §2.8.)* Only spine nodes may carry directed cells. (Corrected after `archive/reviews/slot-coherence-check-2026-12-22.md` §2: with "the root of any tree" in place of "the last tree", ⟪f, z⟫ ⇒ ⟪f′, z⟫ for a lax α : f ⇒ f′ would be admitted, and it does not exist. Both clauses are needed, `reviews/slot-coherence-cells-check-2026-12-22.md` §2.)

The device is then the free Gray-enriched planar multicategory 𝔉_mm(Π). The hom at the total composite is the Gray tensor of the spine nodes' Steiner complexes, in execution order (leaf first), as L's 𝔉(Γ) is for a chain. Both clauses of spec §2.2 apply, coherence and operation. The operation clause needs a forest with a single tree: with several trees there is no total composite.

The restriction to the spine is necessary. A node in a slot with R nonempty would need – ⊗ R on lax cells, which does not exist (spec §8.4; `BrepMMSlot` header). It is the planar form of L's directed interchange across objects. Its instances include:
- ⟪L, α⟫ (operation case);
- ⟪L, α ; β⟫ ≅ ⟪L, α⟫ ; ⟪L, β⟫ (coherence case);
- the naturality of `nest` and `swap` in spine cells.

Invertible cells in any slot are §2.4's. The two forms combine: collapse the `inv` nodes wherever they are, and let the spine nodes keep directed cells. In the combined form a head is `inv` in the coherence case only.

**Status of §2.3.** It is stated here, with the corrected condition, and checked at argument level (`reviews/slot-coherence-cells-check-2026-12-22.md` §2). It is not in Agda (§5).

### 2.4 Invertible cells in every slot

Let Π also have **cell entries**, each marked `inv` (exactly), with objects and nodes unmarked. The cells above the nodes of one hom must form, desuspended once, a **pasting context** in that hom: its vertices are nodes, and its cells are the cell entries in Π's order. **Collapse** each such pasting context to one node, its class. The condition is then:

  SC_mm(Π, A) :⟺ the two lowest maps of A have equal forests after collapsing, and every class and every object of Π occurs in both.

Cells need not occur. On a bare Π this is §2.2's condition. The cell terms of A may also use (DES)'s destructors.

- *Sound* in ∞Cat with the lax Gray tensor, in every dimension (`reviews/slot-coherence-cells-check-2026-12-22.md` §1.1). Invertible cells are paths in mapping spaces. A globular pasting context with all its cells inverted is contractible, so the device stays F_mm of the collapsed context, which is discrete. L ⊗ – and – ⊗ R are functors of underlying ∞-categories, so no time slot is moved.
- *The pasting condition is essential.* Two parallel cells, or a loop, would make the inverted context a space with a loop, and the rule would identify them.
- *Instances.*
  - ⟪L, α, R⟫ for every L and R, and its reverse;
  - its functoriality, ⟪L, α ; β, R⟫ ≅ ⟪L, α, R⟫ ; ⟪L, β, R⟫;
  - the naturality of `nest`, `unit` and `swap` in α;
  - ⟪L, α, R⟫ ; ⟪L, α⁻ˡ, R⟫ ≅ 1.

  Every head is invertible, so the clause "every head is `inv`" is sound for this form.
- *What it does not reach.* A cell that is invertible only by an infinite tower carries no derivable mark, so it cannot instantiate a cell entry.

Checked at argument level with the condition above (`reviews/slot-coherence-cells-check-2026-12-22.md` §1.3; the first draft, `archive/reviews/slot-coherence-check-2026-12-22.md` §3, asked for every variable to occur, which refuses ⟪L, α, R⟫ itself). **Agda:** the side condition is encoded (§5). Of the instances above, Agda checks ⟪L, α, R⟫ with R nonempty, its reverse, ⟪L, α ; β, R⟫ and its functoriality. The naturality of the laws in α and the cancellation with α⁻ˡ are not checked.

### 2.5 Cells between composites: the rewriting form, and the cylinder

This is the form that the span translation's clause (HR) for the heads needs (§4).

**The contexts.** Π has objects, unmarked nodes, and cell entries γ : s ⇒ t marked `inv`. Here s and t are arbitrary maps ⟪X⃗⟫ → y into one object, so they may be composites. Read each γ as a rule between the planar trees ⟦s⟧ and ⟦t⟧. Leaves are matched by position, since both sides have the domain X⃗. The side condition asks three things of the cells:

- **(R1) Trees.** Both images are single trees, and one of them is headed by a node.
- **(R2) Orientation.** Order nodes by their position in Π. One of ⟦s⟧ > ⟦t⟧ or ⟦t⟧ > ⟦s⟧ must hold in the lexicographic path order for that precedence, and the rule is oriented that way. This makes the system terminating. Since the cells are invertible, the direction of an entry carries no information.
- **(R3) No critical pairs.** No left side unifies with a node-headed proper subtree of a left side. No two different left sides unify at the root. The system is left-linear, because leaves are positional. So it is orthogonal, and hence confluent.

Then:

  SC_rw(Π, A) :⟺ (R1)–(R3) hold, the two lowest maps of A have equal normal forms, and every object and every class occurs in A.

A *class* is a set of nodes joined by the rules. Occurring in A means occurring as a variable of A, or as an object of a node that A mentions.

Fullness is read on the whole type, not on each lowest map. The comparisons below use the copy-1 objects on one side and the copy-0 objects on the other. Their inverse laws have the same map on both sides, and they are full through the arguments of the heads they mention.

In a discrete device fullness plays no part in soundness, in this form as in §2.2 and §2.4. It only keeps a head from being vacuous in a variable.

When every cell is between two nodes, §2.4 applies unchanged. The rewriting form is used as soon as some inv 2-cell has a composite face (a *square*). Then:
- Cells between nodes, and their higher cells, are first **collapsed** exactly as in §2.4. Each node class must be a pasting context.
- Squares are read as rules on the collapsed trees. Squares with the same rule form a **group**.
- A **filler** is an inv 3-cell whose two faces each mention exactly one square of one group. Apart from that square, its faces use only allowed heads, objects, nodes and classed (collapsed) node cells.
- The squares and fillers of each group must form a **tree**: the fillers, read as undirected edges, connect the squares, and there is one fewer filler than squares. The group is then one rule. Neither the order of the entries nor the direction of the fillers matters.
- A cell is classed (§2.4) only if its lowest maps are two nodes.
- Cells of dimension ≥ 4 over squares are refused for now.

This is §2.4's collapse, one dimension up, with a tree of invertible cells in place of a pasting context. Inverted, a tree is contractible, and a directed pasting context of dimension 1 is a special case. Two parallel squares with no filler leave the tree disconnected. Two parallel fillers make a cycle.

**The instance (HR) needs: the cylinder.** For a bare Π, let Cyl(Π) be:
- two copies x₀, x₁ of each object and f₀, f₁ of each node;
- a node e_x : x₀ → x₁ for each object, unmarked and arbitrary;
- for each node f : (x₁ … xₙ ▸ y), an inv square s_f : f₁ ∘ ⟪e_{x₁}, …, e_{xₙ}⟫ ⇒ e_y ∘ f₀;
- in the order objects, e's, copy 0, copy 1, squares.

Cyl(Π) satisfies (R1)–(R3):
- Each rule rewrites f₁ with e's at all its inputs to e above f₀, and f₁ is the largest node in the rule.
- A left side's only proper node subtrees are e's, and no left side is headed by an e.

**(HR) for a head.** A head c : s ⇒ t over a bare Π is a cell of dimension ≥ 2. Write c₀ and c₁ for it with copy-0 and copy-1 arguments, and S_m : m₁ ⇒ e ∘ m₀ for the square of a map m.
- S_m is itself an instance over Cyl(Π), since m₁ and e ∘ m₀ have equal normal forms.
- (HR) for c is the cell c₁ ; S_t ⇛ S_s ; (c₀ ▹ e) one dimension up. Its lowest maps are s₁ and e ∘ t₀, which have equal normal forms because ⟦s⟧ = ⟦t⟧. So it is an instance whenever its terms are allowed heads, which they are: squares, the whiskering `coh`, composites, and c₀ and c₁ themselves.
- The same holds one level up for (HR) at the next dimension, and for reverses and inverse laws.

This is (HR) for every bare head, by this argument. Agda checks it at one head, `nest`-type associativity across a list object (`BrepMMSlotCohExamples` §6b, `hr-head`), both in the telescope and at a context. The lowest case, the squares of maps such as f ∘ (c, c), is checked in §6 and in the kernel. It is what the marked-gluing translation uses (`conjectures/answered/homotopy-canonicity-marked-gluing-analysis-2026-12-22.md` §5.3, second bullet): "The changing object legs themselves are arbitrary maps. The transformations to which slot functoriality is applied are the invertible squares."

**Soundness. Argument level, for review.**
- *The cylinder.* Let P be the discrete planar operad with colours (x, i), i ∈ {0, 1}, and with operations (x⃗, i⃗) → (y, j) equal to O_Π(x⃗; y) × ∏ₖ Δ¹(iₖ, j). Here O_Π is the free planar operad on Π's nodes, whose operations are planar trees.
  - The claim to prove is Alg_P(Q) ≃ Fun(Δ¹, Alg_{O_Π}(Q)) for every planar ∞-operad Q.
    - A morphism in Alg_{O_Π}(Q) has invertible structure squares by definition. Since O_Π is free, such a morphism is determined by its components e_x and one invertible square per node.
    - P is presented by the nodes f₀, f₁, e_x and the relations f₁ ∘ ⟪e⟫ = e ∘ f₀.
    - Maps out of Cyl(Π) with its squares inverted are the same data. By Yoneda, Cyl(Π)[s⁻¹] presents P.
  - This is the statement for planar operads. Higher Algebra's Boardman–Vogt tensor (§2.2.5) is for symmetric ∞-operads, so it is cited only as the analogue. The planar case is proved in `reviews/kernel-soundness-40-check-2026-12-22.md` §4, by contractible cube complexes of cuts.
  - P is discrete, and its operations are the normal forms that the side condition compares. Each rule pushes e's toward the root, and a tree is normal exactly when no f₁ has e's at all its inputs. That gives one normal form per tree of O_Π and level pattern with every iₖ ≤ j, which is P's set of operations.
- *The general rewriting form.* The presented operad is F_mm(Π) with the oriented cells adjoined as invertible 2-cells. The system is convergent with no critical branchings. Squier's theorem gives a homotopy basis by critical branchings (Malbos–Mimram, *Homological computations for term rewriting systems*, FSCD 2016, for cartesian term rewriting). The higher resolution (Guiraud–Malbos, *Higher-dimensional normalisation strategies for acyclicity*, Adv. Math. 2012, for polygraphs) is generated by critical n-branchings, and there are none for any n.
  - Our setting is linear, non-symmetric term rewriting, that is, planar operads. Using these results there is an adaptation, not a citation.
  - With that adaptation, the (ω,1)-presentation is acyclic, and each hom is a disjoint union of contractible components indexed by normal forms.
  - The step from polygraphic acyclicity to discreteness of the ∞-operad's operation spaces is the same step §2.4 takes for inverted pasting contexts. It is the part to check.
- *The orthogonality condition is essential.* Two squares with one source (ΠC-2 in Agda) give a critical pair with no filler. The two squares are then two parallel invertible 2-cells, which make a loop in the hom-space, and the rule would identify them.

**Cylinders of Π with cells.** For α : g ⇒ h inv in Π, Cyl(Π) has:
- α₀ and α₁;
- the squares s_g and s_h;
- a filler σ_α : s_g ; (α₀ ▹ e) ⇛ (e ◃ α₁) ; s_h, the cylinder's component on α.

The α's collapse g with h in each copy. Then s_g and s_h have one rule and form one group, with σ_α as its edge. Without σ_α, the inverted device would have the loop s_g, e α₀, s_h⁻¹, α₁⁻¹ e. In the collapsed reading, that loop is the two parallel vertices, and σ_α fills it.

*Soundness:* see §2.6 (T2). The node collapse (T1) and the compatibility of the group collapse with it are proved there. What remains is Claim D, for rule systems beyond the bare cylinder.

(HR) for a head over a Π with inv 2-cells between nodes is then an instance, by the same argument as for bare heads. Agda checks it at H : g ⇒ h over Πα (`BrepMMSlotCohExamples` §6c, `cyl-cells`), both in the telescope and at a context. It also checks that the filler written the other way is accepted, and that the context without σ_α and the one with two parallel fillers are refused.

**Not reached yet.**
- Π with cells of dimension ≥ 3 between nodes. Their cylinder needs fillers of dimension ≥ 4 over squares, which are refused for now. The general form is a group's cells forming a pasting context desuspended twice, at every dimension. Open, owner this thread (S40(e1)).
- *Lax squares* (directed cylinders) belong to §2.3's form. §5.3 does not ask for them.

### 2.6 One formulation for every invertible context

§§2.2, 2.4 and 2.5 are three decidable tests for a single condition. This section states that condition, proves soundness once for it, and says how each test implies it. The directed form §2.3 is lax and is not covered here (see the end of this section).

**Contexts.** A *planar inv-computad* Π consists of:
- objects;
- unmarked nodes (x₁ … xₙ ▸ y);
- cell entries of any dimension k ≥ 2, each marked `inv`, between parallel (k−1)-dimensional terms over the earlier entries.

Those boundary terms are built from bare heads only: Π's variables, lists, slot actions and `coh`. These can be interpreted in any planar ∞-operad, so O⟨Π⟩ is defined stage by stage, even when an earlier stage is not aspherical.

Let O⟨Π⟩ be the planar ∞-operad that Π presents. It is generated freely by the nodes, and each cell entry is attached as an invertible cell.

**Lemma I (identification).** Attaching an invertible k-cell at arity (x⃗; y) along a parallel pair (a, b) of (k−1)-cells is the pushout along F(S^{k−1}) → F(D^k) at that arity. Here F is the free planar ∞-operad on a signature of spaces. This is right for cells between composites too, since the free–forgetful adjunction uses the underlying signature of all operations.

In 𝒱, the inv cells are exactly the cells of the cores of the multimap objects (marks soundness, Lemma T). So a k-cell with a given boundary is a map D^k rel S^{k−1} into a core, that is, a path.

So O⟨Π⟩ is the free planar ∞-operad on the nodes, with one path adjoined for each cell entry, in order.

**Definition.** Π is **aspherical** when every space of operations of O⟨Π⟩ is discrete, that is, homotopy equivalent to a set.

**The rule.** For A over Π with allowed heads and lowest maps s₀, u₀ : X → Y:

  SC_gen(Π, A) :⟺ Π is aspherical, ⟦s₀⟧ and ⟦u₀⟧ lie in one component of O⟨Π⟩(X; Y), and every object and every class occurs in A.

Here X and Y may be list objects, read in the monoidal envelope. A class is a component of the generating nodes under the cells. As in §2.5, fullness only keeps a head from being vacuous.

**Theorem A (soundness, once).** With the interpretation package of §4, (SLOT-coh) under SC_gen is sound in 𝒱, and parallel heads are joined at every level.

*Proof.*
- Let 𝒱^≃ be the planar ∞-operad of the cores of 𝒱's multimap objects. It is a planar ∞-operad because composition is functorial on cores.
- An argument σ : Π in 𝒱 determines a map of planar ∞-operads φ : O⟨Π⟩ → 𝒱^≃, unique up to contractible choice. This goes by induction on the entries, using the universal property of each pushout (Lemma I) and t ≃ φ⟦t⟧ for the boundary terms (§4).
- Since O⟨Π⟩(X; Y) is discrete, the space of paths from ⟦s₀⟧ to ⟦u₀⟧ is contractible when they share a component. φ maps this contractible space into 𝒱's path space, and the head is interpreted by the image of the essentially unique path. 𝒱's own path spaces are not contractible; only the image is determined.
- At higher levels the head is interpreted by fillers in those contractible spaces, as in §4. ∎

*Why asphericity, and not only one component.* Without it, two paths in one component may differ, and the rule would identify them. Examples are two parallel squares (§2.5) and two parallel cells between nodes (§2.4).

**The decidable tests.**
- **(T0) Bare (§2.2): aspherical. Proved.** O⟨Π⟩ is the free planar ∞-operad on a set of operations. Planar trees have trivial automorphism groups, so the free formula has no homotopy quotients, and its operations are the discrete set of planar trees.
- **(T1) Cells between nodes (§2.4): aspherical, and O⟨Π⟩ ≃ O⟨Π/∼⟩, the free operad on the classes. Proved.**
  - Cells between generating nodes, and cells between those cells, lie in the *generating signature*. For each arity, the generating space is the realization of the inverted cells over the nodes of that arity.
  - The reason: the corolla summand G(x⃗; y) is a union of components of F(G)(x⃗; y). So every sphere through it factors through the unit G → UF(G), and F preserves pushouts.
  - The free planar ∞-operad on a signature of spaces is again given by the tree formula: ∐ over planar trees of products of generating spaces. There are no quotients because the trees are planar, and nullary vertices are included (Gepner–Haugseng–Kock, analytic monads).
  - A globular pasting context, with all its cells inverted, has contractible realization. So each class contributes a contractible generating space, which is equivalent to a point. Hence O⟨Π⟩ ≃ O⟨Π/∼⟩, which is discrete by (T0).
  - The pasting condition is what makes each class contractible. Parallel cells or a loop give a circle.
  - This replaces the earlier "the §2.4 step" by a proof.
- **(T2) Squares as rules (§2.5): reduced to one statement, Claim D.**
  - (T1) applies first, to the cells between nodes.
  - A filler must sit at its squares' own arity, unwhiskered. Its lowest maps, read as a rule, must be the squares' rule. A filler on f ∘ (s_a s_b⁻¹) would not kill the loop s_a s_b⁻¹. Agda enforces this (`atArity` in `faces`; refused case `whσ`).
  - Attach all groups at once over the discrete O₀ = O⟨nodes and node cells⟩, relative to K₀, the source and target components of O₀(x⃗; y) for each group. These components are contractible, and each filler's boundary lies in O₀ together with its own group's squares.
  - A group is then a tree of paths whose edge loops form a basis of π₁. So (K, K₀) ≃ (K₀ ∪ D¹) rel K₀: the group is equivalent to adjoining one path.
  - The fillers' faces carry whiskered node cells, and these are equivalent through (T1) to faces between the squares themselves. Since homotopy pushouts are invariant under equivalence of diagrams, the attachment is unaffected. This is the "fibred compatibility" that the review of PR 1719 asked for.
  - What remains is the free planar ∞-operad on the classes, with one path adjoined per rule l ~ r between trees, for an orthogonal LPO-terminating system.
  - **Claim D:** that ∞-operad is discrete, with components the normal forms. *Proved at argument level, 2026-12-22; see below.*
  - Claim D is a homotopical Squier theorem for planar operads, in the case with no critical branchings. For the cylinder of a bare Π, Claim D holds by §2.5's argument (the operad P), which itself depends on the planar Boardman–Vogt step still to be checked. In general it is open, and it is posed in its general form, any presentation with fillers, in `conjectures/answered/planar-operad-squier-prompt-2026-12-22.md`.
  - **Claim D is proved at argument level (2026-12-22)** by the researchers' answer, and both halves are checked with no gap. Q1 is checked in `reviews/planar-operad-squier-comparison-check-2026-12-22.md`. Q2 and Q3, which include computer tests and show that any choice of move works in the orthogonal case, are checked in `reviews/planar-operad-squier-branchings-check-2026-12-22.md`. Both files claim full positive answers.
    - `conjectures/answered/planar-operad-squier-comparison-2026-12-22.md` answers Q1: O⟨Π⟩ is discrete with the same π₀ iff F_str⟨Π⟩ is acyclic.
    - `conjectures/answered/planar-operad-squier-branchings-2026-12-22.md` answers Q2 and Q3. The critical-branching resolution presents the discrete operad of normal forms. In the orthogonal case paths suffice, at all profiles, nullary operations and identity right sides included (§5 there: the cubes are node-disjoint redex sets, collapsed along the innermost-leftmost redex).
    - The checks are assigned by the coordinator. **Q1, the comparison, is checked: correct in both directions, for every presentation, by hand** (`reviews/planar-operad-squier-comparison-check-2026-12-22.md`, "Verify the repaired inner interchange proof"). So Claim D for a given Π is equivalent to strict acyclicity of F_str⟨Π⟩. The branchings file (Q2 and Q3), which gives that acyclicity for our systems, is being checked by "Check the strict inner interchange proof".
    - **Do the hypotheses cover the slot rule?** After the node collapse (T1) and the group collapse, the rewriting form's Π is a linear planar system with these properties:
      - it is LPO-oriented, so it terminates;
      - it has no critical pairs, so it is orthogonal and confluent by §5 there;
      - its leaves match by position;
      - it has no generators of dimension ≥ 3.
      That is exactly Q3's case, the "most important special case" of Q2. The LPO also excludes rules with an empty left side, which the answer excludes too ("no empty supports"). The lowest-map test compares normal forms, which are the components the answer gives. **So the hypotheses cover the systems the rule uses**, provided the group collapse is the one of §2.5. Contexts whose 3-cell fillers do not form a tree are refused before Claim D is reached.
    - **Comparison with the in-house transfer below:** the answer does not use dendroidal sets. It proves Q3 directly by a cubical collapse along the innermost-leftmost redex. That is the route the prompt suggested, and it plays the role of step (b) below. Its supports, the sets of vertices a left side occupies, answer step (c) for left sides with several nodes. The in-house transfer is paused and superseded if the checks pass.
    - Both checks passed, and the hypotheses are confirmed above. **The rewriting form's soundness is unconditional at argument level.** It also no longer needs the planar Boardman–Vogt step of §2.5 for the bare cylinder, which is a special case of Q3. It stays an optional extension (§2.8), because nothing in the kernel needs it.
  - **Does the argument of arXiv:2608.02529 carry over? (sketch, 2026-12-22, unchecked; paused after the researchers' answer above).** That paper reads K. Brown's collapsing-scheme proof of Anick–Groves–Squier in the Joyal model structure: a matching on the nerve of the presented category whose collapses are inner horns, so they are inner anodyne. The planar-operad version would run in planar dendroidal sets with the operadic model structure, where inner anodyne maps are equivalences. The outline:
    1. Dendrices of the nerve of the normal-form operad O_nf are planar trees with vertices decorated by normal forms.
    2. Match a dendrex with the face that contracts its *first reducible inner edge* in the planar (depth-first) order of vertices. That face is inner, so each collapse is an inner horn filling.
    3. The unmatched dendrices are the generators, the rules, and the critical branchings. With no critical branchings and fillers for none, only generators and rules remain, which is the presentation. That gives Claim D.
  - Three points are unchecked, and each is a place where the operad case differs from the category case:
    - (a) the planar dendroidal model structure, and its comparison with the planar ∞-operads of §2.6, needs a citation check. *Search, 2026-12-22:* the candidates are Gepner–Haugseng–Kock, where planar ∞-operads are Segal presheaves on planar trees; the restriction of the Cisinski–Moerdijk structure to planar dendroidal sets, which Moerdijk's lecture notes treat as folklore; and Ho Thanh–Leclerc, arXiv:2001.07924, who give presheaf models of planar operads via opetopes. No single source states "planar inner anodyne maps are equivalences of planar ∞-operads" in the form step 2 needs. The fallback is to run steps 1–3 in GHK's Segal presheaves, where an inner horn filling of a tree is a Segal equivalence by definition;
    - (b) a tree has several inner edges, so the matching must be shown acyclic in Brown's sense, with weight given by the number of vertices and then the planar order;
    - (c) a rule whose left side has three or more nodes becomes reducible only after several contractions, so "first reducible edge" must be replaced by "first vertex whose subtree is reducible". This is the main step.
  - If (a)–(c) hold, Claim D for presentations without critical branchings is a theorem and the prompt can be withdrawn. Owner: this thread.
  - **Attempted directly here:** for an orthogonal system, each component's cubical complex has words as vertices and sets of independent redexes as cubes. It looks contractible by collapsing along the innermost-leftmost normalization strategy. That is Guiraud–Malbos's argument in the strict (ω,1) setting. Comparing it with the homotopy pushout is the open step.

**Not covered.** The directed form §2.3 is lax: its cells are not inverted, so O⟨Π⟩ is a planar (∞,2)-operad and asphericity is the wrong notion. Its condition is L's (contractibility in 𝔉 in the directed sense). A single formulation that also covers §2.3 would replace "discrete" by "the hom (∞,1)-categories are posets with contractible intervals". Not attempted. **Owner: this thread (S40(e1)).**

### 2.8 Is the rewriting form needed? (2026-12-22, decision: optional extension)

C5⁺ is proved at argument level for the kernel without the rewriting form (`reviews/c5plus-consolidated-reading-2026-12-22.md`). With the form, C5⁺ is conditional on Claim D. So the question is what the form gives that nothing else does.

**What it was for.** It was added for (HR), the comparison of a coherence across a transition cylinder. Since §2.7 every (HR) cell, every span (Λ), the composition law over [2] and every iterate [1]ⁿ are instances of the tensored form over Π ⊗ J, which tests Π with the bare, spine, `inv`-cell or combined tests only. A search of the spec, the notes and the Agda finds no other use. The only Agda instances are the cylinder (`BrepMMSlotCohExamples` §6) and its whiskered variants, and the tensored form covers all of them.

**What it gives beyond the other forms.** Coherences over a context with `inv` 2-cells between composites that are not the squares of a cylinder.

*Worked example: an invertible distributive law.*
- Π has objects x, y, z, nodes m : (x, x ▸ x) and n : (y ▸ x), and one `inv` cell d : m ∘ (n, n) ⇒ n ∘ m′, with m′ : (y, y ▸ y). The rule l → r is oriented by LPO. Alone it has no critical pair.
- The rewriting form gives every comparison between pastings of d with associators and units, for example the two ways of moving n ∘ n ∘ … through a bracketed product. These are the coherences of a strict-looking "invertible distributive law" between two binary operations.
- Someone would want them when working with an invertible interchange or distributive cell they have chosen themselves, as in a lax or pseudo bialgebra presented by generators.

**Derivable another way?**
- *Rules whose right side is a single node, like a chosen composite α : g ∘ f ≅ h, are not a loss.* Take the `inv`-cell form over Π₁ = (…, n, h, β : n ≅ h), between nodes, and substitute n := g ∘ f, β := α. Any comparison over Π is a paste of that instance with bare coherences over (f, g, …), and parallel pastes are joined by the same two forms.
- *Rules with composites on both sides that are not cylinder squares, like d above, are a loss.* No other rule makes a cell that joins two pastes using d at different places in the tree. They can be written by hand as composites of d with base coherences, but the 3-cells comparing two such composites have no derivation. This is not proved impossible. It is the expected situation, since no other rule reads a cell between composites as a rule.

**Decision.** No kernel derivation, no chapter 9 construction and no step of C5⁺ needs the rewriting form. The only loss is coherence for user-chosen `inv` cells between composites of non-cylinder shape, which is a convenience for such users and not a kernel need.
- The rewriting form moves out of the kernel to a **listed optional extension**, conditional on Claim D (spec §8.1, kernel summary).
- Condition 1 of SC⊗ (§2.7) drops the rewriting test, so the tensored form does not depend on Claim D.
- With the extension, C5⁺ holds for the kernel plus the extension, given Claim D.
- The Squier prompt drops to lowest priority: it decides only the optional extension.

### 2.7 The tensored form: one rule for every context and every cylinder (E20)

§§2.2–2.6 test a context Π directly. The span translation also needs heads over the cylinders of Π: over Λ-spans, over iterated cylinders, and over the cylinder over [2] (`kernel-soundness.md` §41.2). Testing those cylinders directly fails in three ways:
- they are not linear (item 6 there);
- they mix `inv` fillers with directed spine cells (item 9);
- they raise the dimension by one at each step (item 8).

So the rule does not test them. It tests Π, and builds the J-direction structurally.

**Shapes.** A *shape* J is a finite unary computad:
- objects;
- arrows, which are not `inv`;
- `inv` cells of dimension ≥ 2 between composites of arrows.

**Repair, 2026-12-22, after `reviews/slot-tensor-closed-formula-check-2026-12-22.md` (G1, G2).** The first version, merged in PR 1842, had two defects.
- *G1.* It built products with only an `inv` square for each pair of arrows. That is too few cells beyond [1]×[1]:
  - [1]³ lacks the cube's 3-cell, so |J|(000, 111) is a hexagon ≃ S¹;
  - [2]×[1] lacks the cell j × a.
  - SC⊗ then accepted an unsound head: over Π = (x) and J = [1]³, the 3-cell filling the hexagon of the six cells (x, sq).
- *G2.* It did not restrict J, so the parallel pair 0 ⇉ 1 was accepted.

The rule below replaces it.

**The class 𝒮 of allowed shapes.** A shape is given *with a derivation* in the following grammar, and the rule checks the derivation structurally:
- (S-pt) pt, one object.
- (S-arr) [1] = (0 → 1).
- (S-glue) J ∨_{v,w} J′, for shapes J, J′ in 𝒮 and objects v of J and w of J′: the union identifying v with w. The gluing is along **one object only**.
  - Example: Λ = (0 ← r → 1) is [1] ∨ [1], glued at the sources.
  - Example: the spine 0 → 1 → 2 is [1] ∨ [1], glued target to source.
- (S-fill) J + (a → b, ι). This needs J in 𝒮, objects a, b of J, and a path p from a to b in J's arrows. It adds a new arrow d : a → b and an `inv` 2-cell ι : p ⇒ d.
  - Example: [2] is the spine with (S-fill) at (0, 2).
- (S-⊗) J ⊗ J′, the **Leibniz (Gray) product** of shapes in 𝒮.
  - It has one generator (a, b) for every pair of generators, of any dimensions, of dimension dim a + dim b.
  - Its boundary is ∂(a ⊗ b) = ∂a ⊗ b ∪ a ⊗ ∂b.
  - (a, b) is `inv` iff a or b is `inv`, or dim a ≥ 1 and dim b ≥ 1.
  - So [1] ⊗ [1] ⊗ [1] has the cube's 3-cell, and [2] ⊗ [1] has (ι, a) and (d, a).

**Lemma S.** For J in 𝒮, invert J's `inv` cells and write |J| for the result. Then |J| is a poset: every hom-space is empty or contractible, and its arrows have no cycles.

*Proof* (argument level), by induction on the derivation.
- (S-pt) and (S-arr) are clear.
- (S-glue): a pushout along one object. A hom from J to J′ is hom_J(a, v) × hom_{J′}(w, b), so it is empty or contractible. No cycle passes through a single point twice in a union of two acyclic graphs.
- (S-fill): hom(a, b) was contractible and nonempty, because it contained p. The new d is joined to p by the invertible ι, so it stays contractible. Composites through d are joined to composites through p by whiskerings of ι. No cycle is added, since a already reached b.
- (S-⊗): a Leibniz product of computads with the mixed cells inverted realizes to the product. This is the closed formula of `kernel-soundness.md` §41.3, applied with a shape for P. So |J ⊗ J′| ≃ |J| × |J′|, and a product of posets is a poset. ∎

**Agreement with `kernel-soundness.md` §41.3.** That section now takes shapes to be the closure of [1], Λ and [2] under the Leibniz tensor ⊠ and gluing along an object. 𝒮 contains that closure, and adds (S-fill) in general. Lemma S covers (S-fill) directly. Also (Π ⊗ J) ⊗ J′ = Π ⊗ (J ⊠ J′), so iterated cylinders are the same thing as cylinders over products.

**What 𝒮 excludes.**
- The parallel pair 0 ⇉ 1 is not derivable. (S-glue) identifies only one object, and (S-fill) adds a second arrow only together with an `inv` 2-cell to an existing path.
- An arrow back from b to a is not derivable either.

**The tensor Π ⊗ J.** It has one generator (c, j) for each entry c of Π (an object, a node or a cell) and each generator j of J, of dimension dim c + dim j. Its boundary is the Gray (Leibniz) formula ∂(c ⊗ j) = ∂c ⊗ j ∪ c ⊗ ∂j, computed by recursion on the boundary terms as in `reviews/lemma-cyl-check-2026-12-22.md` §3. Marks:
- (c, j) is `inv` iff c is `inv`, or j is `inv`, or dim c ≥ 1 and dim j ≥ 1;
- it is directed iff c is directed and j is an object;
- it is unmarked otherwise. These are the copies of objects and nodes, and the legs e_{x,a} = (x, a).

At J = [1] this is §41's Cyl(Π): copies (c, 0) and (c, 1), legs (x, a), squares (f, a), and fillers (c, a). The fillers are `inv` even for directed c (items 1–5).

**The projection.** π_J : Π ⊗ J → Π sends:
- (c, j) to c when j is an object;
- (c, j) to the identity on the projection of its boundary otherwise.

It extends to terms, and it sends allowed heads to allowed heads. A (SLOT-coh) head over Π ⊗ J goes to a (SLOT-coh) head over Π.

**The rule.**

```
(SLOT-coh⊗)    Π ⊗ J ⊢ A    SC⊗(Π, J, A)    Γ ⊢ σ : Π ⊗ J
              ─────────────────────────────────────────────
                    Γ ⊢ coh^mm_{Π,J,A}[σ] : A[σ]
```

  SC⊗(Π, J, A) :⟺
  0′. **Cell type:** A is a cell type of dimension ≥ 2, A = (s ⇒ t) with s, t parallel terms of a multimap type over Π ⊗ J. *Added 2026-12-22, after `reviews/semistrict-surface-heads-r7-prompt-attack-test-2026-12-22.md` §5:* without it, Π = (X) and J = [1] would accept X₁ → X₀ and reverse every map. Theorem B's proof already assumes parallel faces, as does §2.1 for the base rule.
  0. **Shape:** J is given with a derivation in 𝒮, which is checked structurally.
  1. **Base:** Π passes one of the tests of §§2.2–2.4 and §2.6: bare, directed spine, `inv` cells, or the combined form (`inv` node cells together with directed spine cells, collapsed as in §2.4 with §2.3 on the spine). The test is applied to Π alone, never to Π ⊗ J. The rewriting test of §2.5 is not a base test of the kernel form (§2.8). With the optional extension it is, and then the tensored form inherits the dependence on Claim D. Theorem B's directed step uses the combined form's collapse.
  2. **Heads:** A's heads are allowed (§2.2), including (SLOT-coh⊗) heads over sub-tensors Π′ ⊗ J′.
  3. **Coherence:** the two top faces of π_J(A) have equal images in Π's strict device. That device is F_mm(Π/∼) for the `inv` forms, where it is enough that the lowest maps agree, and the strict Gray device 𝔉_mm of §2.3 for directed cells.
  4. **Variables:** Π is the least subcontext of itself that contains the variables of π_J(A), so the telescope is the tensor of the head's own context (item 12). Fullness is read on Π ⊗ J.

Points (a)–(c) of `reviews/slot-tensor-check-2026-12-22.md`:
- (a) Condition 1 names the combined form (`inv` nodes with directed spine cells) as a base test. Theorem B's directed step uses its collapse.
- (b) Over a Π with `inv` cells of dimension ≥ 3, the base test does not apply yet (§2.5), so heads over such Π are refused. That is sound. It is a completeness gap and not an input of C5⁺, because the gluing needs (HR) cells only for accepted heads. It stays S40's open item.
- (c) See the next paragraph but one: base-rule heads over Π still occur inside A, along the inclusions at the objects of J.

At J = pt this is the base rule, so the base rule is the special case. For J ≠ pt, every head is coherence case and `inv`.

Base-rule heads still occur *inside* A, of either case. For example, h₀ and h₁ in HR_h are base-rule heads over Π, substituted along the inclusions Π → Π ⊗ J at the objects of J. What is coherence case is the new head, not its subterms.

**The (HR) cells are instances.**
- For a head h : s ⇒ t over Π of either case, HR_h : h₁ ; S_t ⇛ S_s ; (h₀ ▹ e) lives over Π ⊗ [1].
- π sends the squares and σ's to identities, and both h₀ and h₁ to h. So π(HR_h) has the two faces h ; 1 and 1 ; h, which have one image. Condition 3 holds, and HR_h is accepted as an `inv` coherence-case head (items 10 and 11).
- The Gray tiles σ_β ⊗ α₁ and β₀ ⊗ σ_α project to 1 ⊗ α and β ⊗ 1. Their faces have equal images, so they are accepted (item 9).
- The composition law over [2] (item 15): π sends both faces, the HR cell along the composite leg and the paste of the two HR cells, to h. So it is accepted.
- So are Λ (item 13) and iterates [1]ⁿ (item 14), where [1]ⁿ is the Leibniz product (S-⊗), with all its cells.

**Theorem B (soundness).** Assume the closed formula for J:
- P ⊗ J ≃ P × |J|^⊔;
- the hom-object of Π ⊗ J at (x⃗ at levels j⃗; y at level j) is 𝓔_Π(x⃗; y) when every jₖ ≤ j in |J|, and is empty otherwise;
- under this equivalence the (c, j) with j not an object become identities.

Then (SLOT-coh⊗) is sound, its heads are `inv`, and parallel heads are joined.

*Proof.*
- A's faces lie in one hom-object of Π ⊗ J. That hom-object is equivalent to 𝓔_Π(x⃗; y), and the equivalence sends A's faces to π_J(A)'s faces.
- By condition 3 and the soundness of the base test, the space of fillers between those faces is contractible:
  - for the `inv` forms by Theorem A, since the device is discrete;
  - for the directed form by L's argument on 𝔉_mm. Its hom ω-categories are Steiner complexes, whose only invertible cells are identities, as in `kernel-soundness.md` §41.1, "Uniqueness".
- So the head is interpreted by a point of a contractible space, and it is `inv`. ∎

**The closed formula** P_{Π⊗J} ≃ P_Π × |J|^⊔ holds for every shape J (`kernel-soundness.md` §41.3, at argument level and checked in `reviews/slot-tensor-check-2026-12-22.md`).
- The proof uses Higher Algebra 2.4.3.18 over BM, so it works for any target.
- It goes by induction on J's cells. Arrows are handled by Lemma Cyl and Cyl′ (§§41–41.1), and `inv` cells by the same extension argument.
- So Theorem B holds unconditionally, at argument level.

**What this replaces.** Linearity, spine position and dimension are never tested on a cylinder. So items 6–9 of §41.2 are not conditions any more. Cylinders get their higher cells by construction.

**Completeness gap (not soundness, and not an input to C5⁺).** For a Π with `inv` cells of dimension ≥ 3 between composites, the base test (§2.5) still refuses, so heads over such Π, and their tensors, are refused. The gluing needs no more than this. **Open, owner this thread.**

**Status.**
- The rule and Theorem B are at argument level. They were checked against all 15 items of §41.2, including Theorem B's use of §41.1's uniqueness (`reviews/slot-tensor-check-2026-12-22.md`, PR 1851).
- There is no Agda: the formalization is moving to Rocq, and no new large Agda work goes into chapter 8. The smallest checks of §41.2 are argued here, and they are the first tests for the Rocq port:
  - items 10 and 11 at Π = (x, y, f, g, α : f ⇒ g directed);
  - Π with one `inv` 3-cell.

## 3. What becomes redundant

| Clause | Under (SLOT-coh) | Check |
|---|---|---|
| `nest`, both directions (`sn`) | an instance: the same telescope (`Nest.arity`) and type (`Nest.resTy`) | Agda, every length of L₁, L₂, Φ, R₂, R₁ in {0,1,2} with L₁ or R₁ nonempty |
| `swap`, both directions (`si`) | an instance | Agda, {0,1,2}⁵ |
| `unit`, both directions (`su`) | an instance (also at L = R = [], where it is the identity coherence) | Agda, {0,1,2}² |
| inverse laws, pentagon, `nest` against `swap`, all higher coherences of bare slot laws | instances | Agda: both inverse laws for `nest`, and a filler `nest ⇛ nest ; nest⁻¹ ; nest` |
| ⟪L, α, []⟫ (`sc`, R empty) and its laws with cell composition | instances of §2.3 | not in Agda |
| ⟪L, α, R⟫ with R nonempty and an `inv` tower (`sc`) | an instance of §2.4 | Agda, at level 1 against `sc`'s type (`sc-redundant`) |
| the "(and back)" pairing of each law | replaced: the reverse of a coherence-case instance is an instance (spec §2.4's argument) | Agda for `nest`, `unit` and `swap` |

So spec §8.1 lists one former in place of the four laws and their reverses. The slot action ⟪L, –, R⟫ stays primitive.

## 4. Soundness and what C5⁺ gets

**Strict models.** In a strict Gray-monoidal model the planar substitution is strictly associative, unital and interchanging. Two terms with equal images in F_mm(Π) are then equal, and a coherence-case head is an identity.

**The reference model 𝒱** (∞Cat with the Gray tensor, the setting of spec §8.1).
- *The device is discrete.* A node assignment Π → 𝒱 extends, uniquely up to contractible choice, to a strong monoidal functor (a map of ∞-operads) φ : F_mm(Π) → 𝒱, because F_mm(Π) is the monoidal envelope of the free planar operad on Π's nodes. The spaces of operations of a free planar ∞-operad on a set of operations are the discrete sets of planar trees, so the envelope is a 1-category with discrete homs.
- *Interpreting terms,* by induction on terms. Each map term t comes with a specified equivalence t ≃ φ(⟦t⟧): for the slot action it is the monoidal structure's own cell, and for a one-dimensional `coh` it is L's interpretation. Each cell term (every one is a CaTT `coh` or a (SLOT-coh) head, both invertible) comes with a homotopy to the canonical composite of those equivalences. This needs CaTT's `coh` and (SLOT-coh) to be interpreted by one coherent choice, which is the open end (S2′) named below.
- *Interpreting the heads.* A (SLOT-coh) head is interpreted by the composite path s₀ ≃ φ(⟦s₀⟧) = φ(⟦u₀⟧) ≃ u₀, and at higher levels by the unique-up-to-contractible-choice filler in that space. So parallel heads agree up to invertible cells at every level.
- *Status.* This is L's argument (spec §2.2, oriented (∞,ω)-categories) with F_mm in place of 𝔉. It shares L's open end, the coherent choice needed for strict substitution ((S2′), `semantics-gaps.md` §2). It is consistent with review A5 (`kernel-soundness.md` §19): the heads are not stand-alone contractible fillers, and they are interpreted by the monoidal structure's coherence as one package. **Argument level.** The cell form §2.3 adds L's directed Gray tensor on the spine, as in L's own soundness proof.

**For C5⁺** (`archive/reviews/c5plus-gluing-check-2026-12-22.md` §1.2, §3):
- In M, a (SLOT-coh) head is interpreted as a `coh` head is: the syntactic head together with the 𝒱-filler over it. The solution space is contractible because the 𝒱 side is. So "the syntactic output is a point of the contractible package" holds for the slot laws.
- With the representing objects ⟪L⟫ and the rows at every slot (spec §8.0, Lemma R), the syntax's underlying ∞-category 𝓕₀ is a representable planar ∞-multicategory, i.e. monoidal. The tensor is ⟪–⟫, and the associator ⟪L, ⟪M⟫, R⟫ ≃ ⟪L, M, R⟫ is the invertible row comparison. Biclosure comes from \ and /.
- **Naturality in invertible cells.** A monoidal structure on 𝓕₀ needs the structure cells to be natural in the paths of its mapping spaces, i.e. in invertible cells in every slot. §2.4 gives this, coherently, for the class D of *derivably* `inv` cells. It does not give it for cells invertible only by a tower, which carry no mark. So "𝓕₀ is monoidal" along arbitrary paths does not follow from any rule that reads marks. This is `kernel-soundness.md` §35.1's obstruction at a new place: the tensor joins the rows that need gluing along marked paths (consumer's item, §35.3 there).
- **(HR) for the heads, for route (B)** (`kernel-soundness.md` §§30–36): the span translation needs, for each (SLOT-coh) head, one marked cell relating the head at the two ends of an `inv` transition cylinder. §2.5 gives this for every head over a bare Π: it is an instance over Cyl(Π), with arbitrary object legs e_x and invertible squares. This matches the use in the marked-gluing translation (§5.3 there). For a Π with inv cells between nodes, it holds too: the cylinder adds fillers σ_α, and squares and fillers are grouped and collapsed (§2.5). **Still open (owner this thread):** a Π with cells of dimension ≥ 3, whose cylinder needs fillers of dimension ≥ 4.
- **What stays with the consumer:** the gluing argument itself (`kernel-soundness.md` §§24–27, "Prove the whole kernel sound").

## 5. Agda

The side condition is `Binder/SlotCohSide`, generic in the former set. `CaTTExp.KernelSlotCohExamples` checks, in the integrated kernel, that a `nest` instance type-checks, that (DES) inverts its head while refusing a 2-cell variable in the same place, and that the planar reordering is refused. It is used by `Binder/BrepMMSlot` (former `pc`, module `SlotCoh`) and by `CaTTExp.Kernel` (former `kh`, whose heads are `inv` by a `baseMarks` clause).
- The telescope is Π ▸ A. The side condition checks:
  - Π ▸ A is closed, and objects, nodes and the last entry are unmarked;
  - cell entries are marked `inv`; each hom's cells form a pasting context (by `CaTTExp.PastingCheck`, desuspended once), and are collapsed (§2.4);
  - every head in A is allowed;
  - the lowest maps have equal planar-forest images and are full.
- The arguments are Π, and the type is A.

`Binder/BrepMMSlotCohExamples` (all `refl`):
1. `nest`, `swap` and `unit` are accepted by the side condition on the grids of §3. Their telescopes and types are those of the old formers by definition (`Nest.arity`, `Nest.resTy`, and so on).
2. At a context, the instance and the old former have the same type: at two `nest` points, one `unit` point and one `swap` point. The grids check only the side condition.
3. Both inverse laws and a filler between distinct parallel composites are accepted, and they type-check at a context.
4. Associativity across list objects, b ; (⟪a, x⟫ ; f) ≅ (b ; ⟪a, x⟫) ; f, is accepted. So are the two ways of filling both slots.
5. The planar reordering f ∘ (a, b) ⇒ f ∘ (b, a) is refused. It is well typed, so the refusal comes from the side condition. Also refused:
   - a coherence that leaves a node unused;
   - a telescope with a free variable;
   - a marked entry;
   - a head the former does not know. The old `nest` former above the lowest level and a marked last entry are refused by the allowed-heads check and by the marks check alone.

6. **The form with cells (§2.4).** These are accepted:
   - ⟪A, α, D⟫ with R nonempty, and its reverse;
   - ⟪A, α ; β, D⟫;
   - its functoriality, as a 3-cell between instances.

   These are refused:
   - an unmarked cell;
   - a cell marked `mps`;
   - parallel cells (not a pasting context);
   - an `inv` loop on a composite (a cell with no class).

   At a context, the instance has the type of the old `sc` clause. An argument for α without the mark is refused.

7. **The rewriting form (§2.5).** At the cylinder of (x y : ⋆, f : ⟪x, x⟫ → y, c : ⟪⟫ → x), these are accepted:
   - the square;
   - the (HR) comparison f₁ ∘ (c₁, c₁) ⇒ e_y ∘ f₀ ∘ (c₀, c₀), and its reverse;
   - its inverse law one level up, which also type-checks at a context and is refused over the context without s_c (`law-at`);
   - s_c written the other way round;
   - (§6c) the cylinder of Πα = (x, y, g, h, α inv): the square of g through α, and (HR) for H : g ⇒ h, in the telescope and at a context. The filler reversed is accepted. The cylinder is refused without σ_α and with two parallel fillers (`cyl-cells`).
   - (§6b) (HR) for a head: the 3-cell H₁ ; S_{m2} ⇛ S_{m1} ; (H₀ ▹ e_y) for associativity across a list object. It is accepted in the telescope and type-checks at a context, and it is refused at the context without s_c (`hr-head`).

   These are refused:
   - the context without s_c (different normal forms);
   - an unmarked square;
   - a lax (`mps`) square;
   - two squares with one source (overlap);
   - a loop (no orientation);
   - a cell into a list object;
   - an unused object (not full).

   `KernelSlotCohExamples.cyl-kernel` and `cyl-type` check the (HR) comparison g₁ ∘ c₁ ⇒ e_y ∘ g₀ ∘ c₀ in the integrated kernel (former `kh`), with its type read at a context.

**Not in Agda (open, owner this thread, ledger S40(e1)):**
- (HR) at heads over a Π with cells of dimension ≥ 3 (fillers of dimension ≥ 4, §2.5);
- the cell form §2.3 and its device 𝔉_mm;
- the stability laws (`BinderLaws`) for `pc`. They are immediate in substance, since the side condition sees only a closed telescope, but they are not proved;
- removing `sn`, `su` and `si` from the kernel's list. They are kept in `BrepMMSlot` only for the comparison in item 1.
