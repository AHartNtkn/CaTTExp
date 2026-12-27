# Rigidity of the ordered tensor

S139, second check of [the oriented construction, §4](directed-universe-oriented.md#4-how-much-of-the-coefficient-object-has-to-be-given). Paper argument for review, in the same hierarchy as [the tower of cores](directed-universe-density.md). Use the inductive theory with (fill). In particular the tower calculation uses Whitehead. We use no monoidal diagram on Δ and no external presentation of the cubes by generators.

> **Claim.** For every finite r the space of natural transformations T_r → T_r on Vʳ is contractible. In particular the natural self-equivalences form a contractible space.

Two different facts are needed. On a tuple of cubes the faces force the component. To recover the transformation with all its naturality data, we use the tower and show that its string shapes are retracts of cubes.

## 1. A boundary test

Write Map for the space of maps in V. Take Σ = Σ_R, the collapse of the two ends of X ⊗ I separately, and Hom its corresponding hom. Put

    D₀ = 1,        ∂D₀ = ∅,       D_{j+1} = ΣD_j,     ∂D_{j+1} = Σ∂D_j,
    Q₀ = 1,        ∂Q₀ = ∅,       Q_{j+1} = Q_j ⊗ I.

Write b for ∂I → I, and u □ b for the map

    (C ⊗ I) ⊔_{C ⊗ ∂I} (D ⊗ ∂I) → D ⊗ I,        u : C → D.

Define the cube boundary at j+1 by applying this operation to the preceding boundary inclusion. Thus it includes both ends and the cylinders on all earlier faces. These are recursions on objects and arrows in V over the discrete natural numbers.

Call A **gaunt** if Map(Z,A) is a set for every Z. This is equivalent to asking it on the D_j. Indeed being a set means that the diagonal of the diagonal is invertible. Apply the limit-preserving Map(D_j,−) to that map for A and use (cells). Call A **d-thin** here if

    Map(D_j,A) → Map(∂D_j,A)

is monic for every j ≥ d. Both conditions are closed under limits and retracts. The point and the empty category satisfy both for every d.

**Relative cylinder.** For u the j-disk boundary inclusion, u □ b is a pushout of the (j+1)-disk boundary inclusion. At zero it is b. For the induction use [Proposition 3 on the cylinder of a suspension](../../cubes-in-place-of-disks.md#3-cubes-gives-cells). In the decomposition of ΣD ⊗ I there are two paths I ∨ ΣD and ΣD ∨ I with common outside endpoints. To them attach Σ(D ⊗ I) along Σ(D ⊗ ∂I), by the two composites. In the relative domain for Σu the two paths are already present in full. Their two horizontal edges come from the ends and their two vertical edges from the poles of ΣC. The remaining piece is

    Σ((C ⊗ I) ⊔_{C ⊗ ∂I} (D ⊗ ∂I)).

Indeed apply the same decomposition to C and glue on the two ends ΣD in place of ΣC. The seams for the composites change by Σ(C ⊗ ∂I) → Σ(D ⊗ ∂I). This gives the displayed piece by pushout pasting, also for C empty. Thus (Σu) □ b is a pushout of Σ(u □ b). Suspension preserves pushouts by the fixed-poles mapping property. This proves the assertion.

Consequently ∂Q_j → Q_j is a pushout of ∂D_j → D_j. For the induction use that taking □ b carries a cobase change to a cobase change. Expand the two pushouts and use preservation of pushouts by tensoring with I and ∂I. The induction can be made on mere existence of an attaching map and pushout comparison, a property over ℕ. Every use of this assertion below has propositional target.

In particular two maps Q_j → A to a gaunt j-thin object agree if they agree on every face. They agree on the boundary by its pushout description, since the mapping spaces of every piece and overlap into A are sets. To spell out the iteration, do the boundary comparison also after tensoring on the right by an arbitrary W. At the successor use the preceding comparison with I ⊗ W on the old boundary and the two end comparisons with W. The zero boundary contributes no data. Now take W = 1 and apply the single disk attachment.

## 2. A cube passes its own test

If A is gaunt and d-thin, so is A/I, where maps Z → A/I are maps Z ⊗ I → A. Gauntness follows by this adjunction. For j ≥ d, two maps D_j ⊗ I → A agreeing on ∂D_j ⊗ I agree on both ends by d-thinness. They therefore agree on the relative domain since all comparison spaces are sets. The relative cylinder calculation and thinness in dimension j+1 give equality. Only the residual with I on the **right** is used here.

**Step.** A ⊗ I is gaunt and (d+1)-thin. Its core is two copies of Core(A), a set, by the projection to I and the [ends calculation](../../descent-comparison-form.md#2-preliminaries). Its homs are gaunt and d-thin, as follows.

* Within one end the hom is the hom in A, a fibre of A/I at the two endpoints. In the reverse direction between the ends it is empty.
* From (x,0) to (y,1) it is a retract of the fibre at y of the free fibration T_A(x ↓ A). Indeed [Lemma 5 on crossing arrows](../../descent-comparison-form.md#32-the-crossing-arrows) gives a map from the object of crossings to this free fibration over the target. The return map sends (a,b) to a in the first layer, the generating crossing, then b in the second. Their composite on crossings is equivalent to the identity **naturally in the crossing**, by the lift comparison of that lemma. Pull back at y. A factorization for each point alone would be insufficient.
* The free fibration on E → A is E ×_A (A/I) at the source, projected by the target, by [the comma description](../../fibrations-by-lifts.md). Here E itself is the pullback at x of that source. Hence the indicated fibre uses just limits of A, A/I and points. This proves the assertion for the retract as well.

The space of maps D_{j+1} → A ⊗ I is a sum over the set of endpoint pairs of the spaces of maps from D_j to these homs. It is a set. The same formula for the boundary uses ∂D_j, so restriction is monic when j ≥ d. This proves the step by the disk test. Starting at 1 gives **Q_j gaunt and j-thin** for every j.

## 3. Fixing cube tuples

Use the fold from [the block comparison](directed-universe-blocks.md). At a tuple of cubes of dimensions k₁,…,k_r it gives Q_N up to equivalence, where N is their sum. Under this identification every face is obtained by inserting an endpoint in one input. Here are details about the comparisons required at variable lengths.

For two words of lengths a,b the equivalence Q_a ⊗ Q_b → Q_{a+b} starts at the right unitor for b = 0. For b+1 reassociate the last I to the outside and tensor the preceding equivalence with its identity. Earlier faces in either word commute with this comparison by naturality of reassociation and induction. For the last face substitute 1 → I in the last slot. Naturality leaves the comparison between the two ways of deleting that unit, which agree by representation of the fixed three-input multimap with a unit inserted. The case b = 0 for faces of the first word is naturality of the unitor. This proves compatibility by induction. Fold over the tuple, including empty words. These are separate squares of maps of shapes, so no coherence among the squares is required. The [transport formula of Theorem T](../../fibrewise-tensor.md#2-proof-of-theorem-t) identifies maps on the input faces with just these tensor maps.

Let α be a natural endomorphism on **all** of Vʳ. By induction on N its component on every such tuple is the identity. At zero the value is terminal. At the successor take a face. Naturality and the lower-dimensional tuple give agreement with the identity there. Apply §§1–2 to the output cube. This includes r = 0.

## 4. Retracts for strings of suspensions

Keep a bottom and top vertex on a cube, the constant zero and constant one vertices. On a string take the outside vertices, on a suspension its poles. A pointed comparison below keeps both vertices. We show that the shapes of [the iterated nerve](directed-universe-density.md#4-bounded-stages-have-dense-string-shapes) are pointed retracts of cubes. The assertions are mere existence, used only to prove properties. In particular the retractions need not be natural for maps of shapes.

**Contractions.** For a cube B there are cells from the constant bottom to the identity and from the identity to the constant top, in either gap, fixing the corresponding vertex. For the gap on the right write B = C ⊗ I. First contract from bottom to the copy of C at 0 by the preceding cell on C, ignoring the last input coordinate. Then change the last coordinate x by min(x,t), with t the cell coordinate. This is a map since I ⊗ I → I × I followed by min is one. For the other cell first use max(x,t) and then the preceding cell at 1. Compose in the residual. For the gap on the left write B ≃ I ⊗ C by the word comparison of §3 and use the first coordinate with min(t,x) and max(t,x). At the point all cells are identities. The formulas restrict to identities at the marked vertex by induction. These contractions pass to pointed retracts by precomposition with the section and postcomposition with the retraction. All vertex identifications here can be made relative to the specified vertices since the retracts are gaunt.

**Suspending.** Suppose P is such a retract, with vertices l,h. The collapse q : P ⊗ I → ΣP has a pointed section. In the category of maps out of P with cells in the right gap, compose

    const_(l,0) → (id,0) → (id,1) → const_(h,1).

The first and last cells are the two contractions placed in their layers. The middle cell is the identity of the cylinder, read as a cell. Its composite with the other two transposes to the section because the outside ends are constant. After q the outside cells are identities and the middle one is the defining cell of ΣP. The collapse universal property with poles fixed proves the section equation. Thus ΣP is a pointed retract of Q_{k+1} if P was one of Q_k.

**Appending.** Let A be a nonempty string ending in ΣR, from a to v on that last piece. Let B be another pointed retract, with bottom identified with v in C = A ∨ B. There is a map C → A ⊗ B by taking A at the bottom of B and B at the top of A. We give its retraction explicitly, since interchanging the two variables here would change the required cell.

Transpose the desired map to A → C/B. On the earlier string take the inclusion followed by the constant-diagram map C → C/B. On the last piece we need a map

    R → Hom_{C/B}(const_a, inclusion_B).

Take the map from R classifying the last piece in C, apply the constant-diagram map on homs and postcompose with the arrow const_v → inclusion_B in C/B. This arrow is the contraction I ⊗ B → B from bottom to identity followed by inclusion. It uses the **left** gap. The suspension property gives the last piece and its start agrees with the earlier string. At the top of A this gives the inclusion of B. Evaluation at the bottom of B gives the inclusion of A, since the contraction there is the identity. The two comparisons agree at v by the fixed-bottom equation, or by uniqueness of paths at v in Core(C). For the latter, the vertices in this application are those of a string of suspensions with only identities at each vertex, by [the string hom calculation](../../descent-and-what-it-gives.md). This proves the retraction by the wedge pushout. Both maps keep the outside vertices.

Tensoring two pointed retracts gives a pointed retract of the concatenated cube by §3. Start the string with the point for length zero and a single suspension for length one. Apply the appending construction for each further piece. This proves the assertion by induction on the nerve depth and the string length. No identification of the two suspension conventions was used.

## 5. Recovering the space of transformations

First T_r preserves small colimits in each input. For a fixed target Y and fixed other slots we need representability of the presheaf

    X ↦ Map(T_r(…,X,…),Y).

Reduce to a single binary slot by the block comparisons, or compose the binary adjunctions along the fold. For the slot X ⊗ B the evaluation at Y/B induces a map of presheaves from Map(−,Y/B) by Yoneda. At X it takes f to evaluation after f ⊗ id_B by Theorem T, also for a groupoid of f's. This is precisely the residual equivalence on mapping spaces. For B ⊗ X use the other residual. The residuals are small by the closure assumptions. This proves the needed naturality without first assembling a monoidal closed structure.

By [§5 of the tower calculation](directed-universe-density.md#5-consequence-for-transformations), the transformation space on simultaneous bounded inputs V_nʳ is equivalent to the transformation space on the corresponding tuple diagram of string shapes. On these shapes T_r takes gaunt values, by §4, functoriality on retracts and §2. Consequently this last space is a set, and equality there is tested on components. Indeed the full subcategory of V on gaunt values has set-valued mapping spaces. In the nerve description, once the two diagrams and the component arrows are fixed, each naturality square asks for equality of two arrows in a set. All higher comparisons are unique when present by the spine equivalences and the same set condition. Equivalently restrict diagrams on the product of the index with [1] to vertices and edges, using that mixed edges are forced by composition. This also handles the empty tuple.

The global transformation space is a limit of these sets by the tower calculation, hence a set. For a global transformation α, §3 gives identity on every tuple of cubes. Naturality for the sections and retractions of §4 then gives identity on every tuple of shapes. Therefore every bounded restriction is the identity, and the limit of sets detects equality componentwise. **The cubes witnessing a retract may lie above the bounded stage being tested.** This is why we applied §3 to α before restricting. We have proved equality with the identity for every α in a set containing the identity, as required. All predicates and inductions above allow a discrete arity parameter, so the identity section is an equivalence over ℕ. ∎
