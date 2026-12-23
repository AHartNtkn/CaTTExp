# Removing (G-abs) from the higher cores without user-declared marks

*Status in this repository, 2026-12-23: checked and correct. §§2–5: `../../reviews/g-abs-fixed-marks-s2-5-check-2026-12-23.md`. §§6–7: `../../reviews/g-abs-fixed-marks-s6-s7-check-2026-12-23.md`, with F1 (§6: the end of a generic arrow uses the cylinder at (y′, γ)), F2, F3 (§7: the converse is used at the kernel pair) and F4 (G = ℕ needs ℕ² ≃ ℕ ⊔ N, see `../../g-abs-uses.md` §3.1). §8: `../../reviews/g-abs-fixed-marks-s8-check-2026-12-23.md`. The text below is the researchers' and is unchanged.*

Argument on paper for E28 and S90, relative to the results listed below. Unreviewed. The argument uses no user-declared marks. In the presentation without marks at <https://github.com/AHartNtkn/CaTTExp/blob/2ef4a76d2e1fa8ac9808da269c6434049894610f/spec/kernel-summary.md>, read every test “c inv” as the telescope Inv(c), read FULL at a qualifying point by (FULL-pr), and read each distinguished-family certificate as yielding Dist. The inverse evidence in the argument uses the derived closure rules and the data witness. No certificate concludes an identification.

**Result.** The construction and universal property of every finite k-core can dispense with (G-abs), including the two places where mere detection of invertible cells seems insufficient. The key is to compute one hom object with both endpoints still varying over the generating groupoid. The calculation supplies its own uniform inverse. There is no appeal to a theorem detecting equivalences of arbitrary maps on fibres.

**Scope.** This removes applications of the rule. It does not prove admissibility for every section term. Section 6 gives a separate result about the actual section rule, with arbitrary Y and a condition on the lax arrow comparison of the section map. Section 7 proves map detection with a complemented diagonal. Section 8 describes the remaining problem.

## 1. Conventions and inputs

Write 1 for the terminal object, I for the walking arrow, [I,X] for the **lax** arrow object and C_j X for the lax j-globe cotensor. All pullbacks and coequalisers below are pseudo. An equivalence or an equality up to equivalence includes evidence. A monic map has invertible diagonal. Fully faithful means the comparison on [I,–] with both endpoints prescribed is invertible. A groupoid U has U ≃ [I,U] by constant arrows. Put C(X) = Core(X).

For h : X → Z write H_j(h) if the universal j-cell of X goes to an invertible cell of Z, as a family over C_j X. Equivalently the projection

    C_j X ×_{C_j Z} C_{j−1} Z → C_j X

is invertible, using degeneracy on the right. This is a **cell** test. The degeneracy is monic and the test asks for a factorisation through it. Write T_j(X) → X for the j-core. The induction statement is that this map is monic, lifts points and lifts every h passing H_j, and that T_j(X) has all cells of level ≥ j invertible, with arbitrary parameters. The base T₁ = C is the limit construction of the ordinary core.

Here are the inputs used to change the proof.

* A monic map into a groupoid that lifts a generic point is invertible (GM). A fully faithful map lifting a generic point is invertible (EQ-pt). Keep the connection witnesses (CONN). Use the proof of (EQ-pt) with GM at its two groupoid parameters.
* Over a groupoid U, an existing cell between maps out of V → U is invertible if it is invertible on V_u for a generic point u. Use the finite distinguished-family certificate with the hypothesis recorded by a section of Full(U; u. θ|_{V_u} inv). Its naturality member uses the section for the next family obtained by FULL-uni from the previous section and INV-fac. No recursive member supplies evidence inside FULL-uni. The groupoid datum identifies the arrows above a fixed source in U with vertical arrows. This is the cell form only.
* D⁺ and D⁻ say that a preserving map of cocartesian, respectively cartesian, fibrations on S is invertible if its restriction to **the object** C(S) is invertible. These lemmas use the product cylinder on S collapsed over C(S), invertibility of the cylinder at points and descent. They do not assume detection of maps at points.
* We use the comma and graph-colimit lemmas. In particular finite graph colimits in fibrations of preserving maps commute with base change. Over a groupoid U they are ordinary pseudo colimits of totals over U. Indeed every map to U is a fibration and all maps over U preserve distinguished cells, so the colimit universal property applies to every target over U. The ordinary pseudo colimit with its induced map to U has that same property, by taking the fibre of its mapping property at the specified cone to U. This argument only concerns groupoid bases.

The proof below is a modification of the k-core theorem, §§1–5. The cited arguments for the inputs and the unchanged parts, pinned for comparison, are

* GM and the replacement in (EQ-pt), §§1–2.1, <https://github.com/AHartNtkn/CaTTExp/blob/8a5754ab0c8bea0332cb8fbb26ffb9c322e51772/notes/reviews/g-abs-section-7-check-2026-12-23.md>
* Cell detection, §5, <https://github.com/AHartNtkn/CaTTExp/blob/8a5754ab0c8bea0332cb8fbb26ffb9c322e51772/notes/g-abs-uses.md>
* D⁺ and D⁻, Part B.2, <https://github.com/AHartNtkn/CaTTExp/blob/8a5754ab0c8bea0332cb8fbb26ffb9c322e51772/notes/rule-replacements.md>
* Fibration inputs, especially Theorem 7 and Lemma 8, <https://github.com/AHartNtkn/CaTTExp/blob/8a5754ab0c8bea0332cb8fbb26ffb9c322e51772/notes/k-core-inputs.md>
* The k-core theorem, <https://github.com/AHartNtkn/CaTTExp/blob/8a5754ab0c8bea0332cb8fbb26ffb9c322e51772/notes/k-core-theorem.md>

## 2. The tests and change of groupoid base

Fix k ≥ 2 and m = k−1. Assume the induction statement at m.

**T2.** For S → U with U a groupoid, H_j(h) can be tested on S_u. Indeed C_j U ≃ U, so the universal cell restricts to the universal cell on S_u. Apply cell detection to its image. This holds for every j ≥ 1.

There is a separate, direct reason why the m-core commutes with change of groupoid base. For any a : V → U between groupoids and L → U put

    L' = V ×_U L,       R = V ×_U T_m(L).

Then R → L' is monic. R has the tail property by the limit rule, since V and U are groupoids. If W → L' passes H_m, its composite to L passes H_m, hence lifts to T_m(L) by the induction hypothesis. Pair this lift with W → V and the given triangle over U. This lifts W → L' to R. In particular R and T_m(L') lift each other over L', and both cancellations follow by monicity. This works even for directed W. There is no step asserting invertibility of a map over U from its values at points.

**T1.** For k ≥ 2 the hom test for H_k(h) follows from the cell version of T2 and D⁺, D⁻. Restrict the displayed comparison of §1 to C(X)² at its two 0-ends. It is still the degeneracy test on the image of the universal cell with those ends. On the fibre over a pair of points this is H_m on the hom map, by the suspension description of a globe. Thus cell detection on C(X)² makes the restricted comparison invertible. Now extend in the source by D⁻ with target restricted to C(X), then in the target by D⁺. The comma description of the two sides gives the preserving maps. In the first step the varying target parameter is a groupoid. One can take the cartesian fibration over X × C(X), whose core is C(X)². The reverse implication is restriction.

We will use the same two extensions for lax arrow comparisons already known to be invertible over the two cores. No assertion that full faithfulness can in general be tested at pairs of points is needed.

## 3. Compatibility of the fibrations in the colimit argument

The colimit argument for H_k uses a family Λ over a colimit S, with Λ_x = Hom_Z(hs,hx) for fixed s. On each piece A it constructs K_A → Λ_A. It needs K_D → K_A|_D invertible for every edge D → A of the presenting graph. The marked comma at k = 2 already commutes with this restriction. For m ≥ 2 strengthen the calculation of Lemma 2, items 1–8 of the k-core theorem, to

    K_A|_U ≃ T_m(Λ_A|_U) over Λ_A|_U,       for every U → A with U a groupoid.      (1)

Here is the calculation. Write L = Λ_A|_U and M = T_m(L). The starting object K° = T_m(Λ_A|_{C(A)}) pulls back to M by §2. The free comma F = (K° → A) ↓ A has a composition map to Λ_A. On restriction to U it passes H_m. Indeed one may test on u by T2, then on the source in C(A) by T2 again. The two factors are the arrow from the m-core and the image of an arrow of A, which pass by the tail property and T1 for h_A. Composition preserves the test. Hence F|_U → L factors through M. It has a section over M given by the identity arrow at the varying endpoint, using K°|_U ≃ M. Its composite back to M is the identity by monicity over L.

Recall the partial tuples used to take the image. They have a bound N, a common value λ in Λ_A and entries in the cylinder of F → Λ_A over λ. A nonempty set of places below N is occupied by entries at the lower end. The other entries are at the upper end. Forgettings keep at least one occupied place. Localise at these forgettings to get L₀, increase the bound by one without changing the tuple to get τ, and put K_A = coeq(1,τ) in fibrations over A.

Restrict this construction to U. Limits and the two FULL predicates on indices restrict by their defining properties. The cylinder, localisation and graph colimit restrict by the fibration inputs. The tuple map to L passes H_m by T2 over U and the original coordinate argument at u. For clarity, on the cores of the two tuple endpoints take the least occupied index of the target. If the source is occupied there, the hom map factors through the corresponding hom of F_u, where T1 applies. Otherwise the hom is empty since there is no arrow 1 → 0 in I. The split is decidable on the cores and the hom test is a FULL predicate, so this proves the test at a generic pair. Apply T1. The lift of the tuple map to M sends forgettings to equivalences, since the two values agree over L and M → L is monic and reflects invertible comparisons between existing lifts. Explicitly, pair the lifted forgetting with an identity arrow using its base comparison. The first projection from M ×_L M is an equivalence and takes the pair to the identity. Thus the pair is invertible and so is its second projection.

Thus we have maps over L

    p : L₀|_U → ℕ × M,       j : ℕ × M → L₀|_U.

The first remembers the bound and the lifted value. The second uses the section M → F|_U to put one entry at N with new bound N+1. Then p j ≃ succ × 1. Adding that entry to the original tuple gives forgettings to τ and to j p. They are natural in the tuple and invertible after localisation, so j p ≃ τ. Sliding the two maps around the coequaliser gives

    coeq(1,τ) ≃ coeq(1,succ × 1) ≃ M.

The last equality uses recursion on ℕ. All comparisons here are over L. This proves (1). Apply (1) twice with U = C(D), once through D and once through A. The comparison there is a map between two copies of the same monic object over Λ_D|_U, hence invertible. Apply D⁺ over D. This replaces the use of pointwise detection in item 8.

The remainder of the closure proof is unchanged. The compatible fibrations glue, their fibre description at points extends by FULL from the pieces, and transport of the identity gives the required factorisation on homs. T1 gives H_k. In particular the stage construction below passes H_k over Y by the original suspension, closure, and ℕ-recursion argument, using §2 for T2.

## 4. Compute the homs on the generating groupoid

Fix Y and put

    C = C(Y),     B = C × C,     H = B ×_{Y²} [I,Y],     K = T_m(H).

Recall the initial model X over ℕ × Y. At grade zero it has j : C → X and the universal arrow on K between the two j endpoints. It has a shift i increasing grade and an invertible comparison κ : iπ₁ ≅ iπ₂ on X ×_{ℕ × Y} X over Y. Put T = coeq(1,i), with q : X → T, t : T → Y and b = qj. All shifts have comparisons q iⁿ ≅ q, with the iteration laws over T by recursion in the object of endomorphisms over q. In particular the variable exponent n is legitimate. The aim here is one equivalence over H

    R = B ×_{(b,b),T²} [I,T]  ≃  K.                                           (2)

Only the grade-zero endpoints are needed. Define D over B × ℕ by taking the lax arrows in X from iⁿ j c to iⁿ j c′. Here c,c′ are projections from B, and n is the projection to ℕ. Write σ for the shift on arrows and Q = coeq(1,σ) over B. The endpoint comparisons give maps D → H and Q → H.

### 4.1 The map Q → R has a section

Keep the first endpoint c variable over C. Over C × X form the family with entries

    (c,y,n,φ),     φ : i^{n+|y|} j c → iⁿ y.

This is a cocartesian fibration. More explicitly start with the comma from C × ℕ → C × ℕ × X, (c,l) ↦ (c,l,iˡ j c), to the identity. Pull it back along (c,y,n) ↦ (c,n+|y|,iⁿ y), then project away n. The first two coordinates of the comma are equivalences in groupoids, so they identify the source parameters with the prescribed c and n+|y|. The projection is a product fibration. The shift on φ is preserving by the comma formula and the iteration comparisons. Form its coequaliser in fibrations over C × X.

Pulling back in y along i replaces the tower by its tail, since |iy| = |y|+1 and iⁿ i ≃ i^{n+1}. Removing the first stage induces an equivalence on coequalisers. One inverse includes the tail and the other applies the shift into the tail, with both cancellations supplied by the coequaliser cells. Descent thus gives a fibration E over C × T, since C × – preserves this coequaliser.

Applying q to φ and using q iˡ ≅ q gives a preserving map to the family of arrows b c → z over (c,z) in C × T. Over C × X it commutes with shift and deletion of the first stage by the iteration laws over q. It descends by DESC₁. The map on the diagonal (c,b c) takes the class of the grade-zero identity to the identity. The restriction of E along (c,c′) ↦ (c,b c′) is Q by base change of the fibration colimit and |j c′| = 0. The resulting map d : Q → R is over H, since the comparisons in the definition of t q are those of the cocone over Y.

For the section use the universal arrow on **R itself**. With its projection to the first C it is a lax cell into C × T from (c,b c) to (c,b c′). Transport the grade-zero identity class along this cell. The result is a map e : R → Q over B. The transport comparison for the preserving map just constructed gives d e ≃ 1_R. Indeed in the arrow family the distinguished lift at the identity is composition with the given universal arrow, with the unitor as filler. This calculation takes place with parameter R, including both endpoints. It uses no substitution of a map for a point variable. Give e its triangle over H using d e ≃ 1_R and the triangle of d.

### 4.2 Identify Q over H

The map D → H passes H_m. To see this, use T2 over B × ℕ. At a point the assertion is T1 for X → Y with the two shifted endpoints, since X → Y passes H_k. In the target H the B-coordinate is constant there. Thus we have a lift r : D → ℕ × K, retaining n.

Construct s : ℕ × K → D over successor. At (n,u) shift the grade-zero arrow of u by n+1 and correct both ends by

    a_n(c) = κ(iⁿ j c, iⁿ j c, identity over ℕ × Y).

Use a_n(c) first and the inverse of a_n(c′) last, with κ oriented from the first entry to the second. These are automorphisms of the shifted endpoints over Y. In general κ on the diagonal has no given identification with the identity.

* r s ≃ succ × 1 over H by monicity of K → H.
* s r ≃ σ over H. On D the universal arrow φ and the n-fold shift of the grade-zero arrow of rφ have the same endpoints and identified images over ℕ × Y. The comparison in the lift r includes the endpoint triangles in B. Thus they give an arrow of X ×_{ℕ × Y} X. Naturality of κ at this arrow compares iφ to the corrected shift in the definition of s. The comparison is invertible by INV-fac and lies over the identity in H. If the endpoints are displayed with unitors, conjugate by those triangles first.

Sliding gives Q ≃ coeq(1,succ × 1) ≃ K over H. The retract of §4.1 is therefore an equivalence. Indeed the other composite is an endomorphism of K over H, so monicity makes it the identity. This proves (2).

## 5. From generators to the full lifting property

**The core of T.** First b : C → T is monic. In C ×_T C the universal comparison between b c and b c′ is invertible. Its image under t lifts to a comparison in C since C → Y is the core. More explicitly the kernel pair is a groupoid, being the pullback of C → C(T) along itself, since the inclusion of the core is monic. The image of the lifted comparison under b and the original comparison give two maps into R over the same map to H. By (2) and monicity of K → H they agree over H. This contracts the kernel pair onto the diagonal, with the required triangle in T.

To see that C → C(T) is onto, form the full subobject J of T on z for which the fibre of b at z is equivalent to 1. All b c qualify by monicity. The map q : X → T lifts to J. Here is the induction argument to justify that assertion about all stages. Give X ×_T J the structure of an X-model over ℕ × Y. The j entries lift as just shown. The generating arrow lifts by fullness, with its two prescribed ends. For the shift keep the J-coordinate, using q i ≃ q. For κ lift its image by fullness between the shifted endpoints. The pullback comparisons at the arrows are exactly the comparisons of FULL-lift, and the lift of κ is invertible. Projection to X preserves the structure. Initiality gives a section up to equivalence. Finally the comparison q i ≃ q lifts between the two lifts into J by fullness, so the coequaliser gives a section of J → T. Hence every generic point of T lifts through b. Apply GM to C → C(T). In particular (2) is now the calculation on the entire pair of cores.

**Tail.** By (2), restriction to any pair of points gives the m-core of the corresponding hom of Y, using §2 for change of base. Thus T1 applied to the identity of T gives H_k, hence the tail by the globe collapse from the k-core theorem. Points of Y lift by b.

**Monicity of t.** Apply (EQ-pt) to δ : T → T ×_Y T. Its lax arrow comparison over the two copies of C(T) is, by (2),

    R → R ×_H R.

This is invertible. Extend by D⁻ and D⁺ as in §2, since the arrow comparison is a preserving map of commas in each variance. A point of the kernel pair is two points of T and an invertible comparison in Y. Lift the two points to C, and the comparison to C by the core property. Applying b gives the required lift through δ. Thus δ is invertible.

**Lifting.** Suppose h : W → Y passes H_k. Put M = T ×_Y W and v : M → W. Points lift. Over U = C(M)² the two maps to T factor through b. Let L = U ×_{W²} [I,W]. The arrow comparison for v here is

    L ×_H K → L.

The map L → H uses h on the universal arrow, with the displayed identifications of the endpoints. It passes H_m by T2 on U and T1 for h at the pair of points. It therefore lifts to K. The displayed projection is monic with a section, hence invertible. Extend by D⁻ and D⁺ and use (EQ-pt). This gives the lift of h. Monicity gives uniqueness and the usual lifts on globes with prescribed boundaries. This finishes the induction.

The distinction in this proof is between proving a comparison over C(M)² and proving it for a generic pair of points. Only a test on an existing cell passed from a point to the whole groupoid. The map comparisons came from (1), (2), monicity and the preceding induction step.

## 6. A section theorem for an arbitrary directed Y

Let G be a groupoid, q : Y → G, r : P → Y. No groupoid assumption on P or Y. Suppose the following map is fully faithful in the lax sense

    a = r¹ : [I,P] → P² ×_{Y²} [I,Y].

Then **the entire (G-abs) row holds for r**, with β, prescribed boundaries and preservation of invertibility. For example this includes a product projection with discrete set as second factor. More generally for groupoids P and Y it includes all maps with set fibres. In that case the arrow objects identify with their bases, a identifies with the diagonal of r, and a monomorphism of groupoids is fully faithful.

First a is monic. Thus δr : P → P ×_Y P is fully faithful. Its arrow comparison is the diagonal of a, by commuting the pullbacks defining the two comparisons. In particular δr is monic. These assertions persist after base change.

**Object lift.** In the context with g : 1 → G suppose t_g is a section over Y_g. For a point y of Y put u_y = t_{q y}(y,1), read in P with its triangle over y. For any point (y,γ) of Y_g the value of t_g there is equivalent over y to u_y. Apply cylinder induction to γ : q y ≅ g, starting with the identity case and using the section triangle. This statement concerns points only.

For a point p of P, take E_p to be the pullback of δr at the pair (p,u_{r p}) with the indicated base comparison. It is monic over 1, so E_p → 1 is invertible precisely when it has a point. Form

    J = Full(P; p. (E_p → 1) inv),       v : J → P → Y.

Every y lifts via u_y. By fullness the arrow comparison of v is the pullback of a along the endpoint restriction to J². It is fully faithful. A generic point in its target is a pair of qualifying endpoints and an arrow α between their images in Y. Take g at the source of qα. Since G is a groupoid, qα is identified with the constant arrow there, so α lifts to Y_g with the appropriate target comparison. Apply t_g. At the two ends the preceding cylinder calculation and the two FULL tests identify its endpoints with the prescribed points over Y. Conjugate by these identifications and use fullness. This lifts the generic point with its whole triangle. By (EQ-pt) the arrow comparison is invertible. Now v is fully faithful and lifts points, so a second (EQ-pt) makes v invertible.

Let s be its inverse followed by J → P. To obtain β **as a family over Y_g**, pull back δr along (s|_{Y_g}, t_g), with the two section triangles. This map to Y_g is fully faithful and lifts a generic point by the FULL test and cylinder calculation. Hence it is invertible by (EQ-pt). Its section supplies the invertible comparison, including the comparison of the triangles.

**Positive levels.** Fix the boundary first. The object of possible 1-cell lifts over Y is the pullback of a along Y → P² ×_{Y²} [I,Y] given by the two sections and the required base cell, conjugated by their triangles. It is fully faithful over Y. A given fibre cell supplies a lift at a generic y by g = q y and (y,1). Thus (EQ-pt) makes the pullback an equivalence. Its inverse gives the lift and its contractible space of sections after restriction gives the comparison with the given cell. Invertibility of the lift when required follows by cell detection on Y → G, including the invertible triangle component.

For higher cells use I ⊗ D^{j−1} with the two outer ends collapsed to present Dʲ, with the usual face relabelling. With outer ends fixed, a j-cell over the base is a (j−1)-cell lift through a with prescribed boundary, by currying the I factor into [I,–]. For j ≥ 2 this is supplied by full faithfulness of a, using the lax arrow comparison successively on the faces. Equivalently the comparison with prescribed boundary at level j is a pullback of the level-(j−1) comparison of a, an equivalence. This gives both the comparison after restriction and the boundary triangles. Invertibility follows as at level one. No object of all sections along Y → G was formed.

## 7. A map test over any groupoid with complemented diagonal

There is one case where arbitrary maps can be tested without any height bound on their source or target. Suppose G comes with a decomposition G² ≃ G ⊔ N, the first inclusion being the diagonal. Let p : A → B be over G and suppose p_g is invertible at a generic point. Then p is invertible. The decomposition is extra data. A set alone does not give decidable equality.

Write 2 = 1 ⊔ 1. For D → G let χ_D : G × D → D ⊔ 1 keep d on the diagonal and take the extra point otherwise. This is defined by pulling back the decomposition, using descent for coproducts. Its tag ε_D is the composite to 2. Use ordinary residuals with **fixed** domain B to build the following finite limit R over G. Its maps from a groupoid u : U → G give two independently chosen maps

    l, r : U × B → A ⊔ 1

of tag ε_B(u,–), together with invertible comparisons over the tag

    l (1 × p) ≃ χ_A(u,–),       (p ⊔ 1) r ≃ χ_B(u,–).

Explicitly start with the pullback of [B,A ⊔ 1] → [B,2] at the transpose of ε_B, twice over G. Take the two indicated path conditions by pseudo equalisers in the corresponding tagged objects with domains A and B. Use the orientation of the residual representing U ⊗ B → A ⊔ 1. Since U is groupoidal, that tensor is the required product. Taking the core of the resulting limit keeps precisely this description on groupoid parameters.

For such U, split U × B into U ×_G B and its complement, and likewise for A. On the complementary parts the maps and comparisons are uniquely specified up to contractible choice. On the equal parts we get inverse data for

    p_U : U ×_G A → U ×_G B

over U, with independent cancellations. The diagonal of G is a coproduct injection, hence monic. In particular the projections from the two pullbacks into U × A and U × B are monic. To see the base triangles, the right cancellation gives the map r its triangle over G by projection. For the left inverse one initially obtains a map l into A with l p_U the projection to A. Pair r with U to get a section of p_U. Whiskering the left cancellation with this section identifies l with the A-component of the section. The composite of p_U followed by the section is therefore the identity on U ×_G A after projection to U × A, hence also in U ×_G A by monicity. Thus p_U is invertible. Conversely once p_U is invertible the left datum is contractible by precomposition with p_U into A, and the right datum is contractible by postcomposition with p_U over U (the pullback identifies a map to A with the right triangle with a section of p_U). This also proves uniqueness with the comparisons. Using one common inverse with two unrelated cancellations would not give this argument.

Consequently C(R) → G is monic. Concretely take U to be its kernel pair. Either projection supplies the inverse of p_U by the preceding construction, and the two contractions identify the projections over U with all their data, splitting the diagonal. Either projection is a left inverse to the diagonal. At a generic g the inverse of p_g gives both entries by extending with the extra point. Apply GM. At U = G the inverse of C(R) → G now supplies an inverse of p. This includes G = ℕ and uses no dependent product. It is a result about the property of being an equivalence. The construction cannot choose an arbitrary section at once from its values on the summands.

## 8. The outstanding distinction

The unrestricted rule starts with any term in the extended context, and asks for a section and a comparison with **that term**. In §6, without the assumption on a, E_p need not be monic. The chosen value itself may have a noncontractible object of automorphisms, so the test defining J can discard it. Even replacing the test by mere existence would not supply β. The computations in §§2–5 depend on specific presentations and do not provide a presentation of a general term.

There is a smaller residual problem for the application to truncation. Let (W) assert that a map of groupoids with contractible fibre at a generic point is invertible. Here is the precise reduction, retaining (W) as a hypothesis.

If p : A → B over a groupoid G is invertible on the generic fibre and B is grpd_d for a finite d ≥ 1, then (W) suffices. By T2 on the identity, A is grpd_d as well. At d = 1 apply (W) to p, since the fibre at b is the fibre of p_g at (b,1) for g the image of b. At d > 1 restrict the lax arrow comparison of p to C(A)². Its target is grpd_{d−1} by T2, since its fibres are homs of B. Its fibre map at a pair x,y is invertible. To verify this last assertion, map the two homs to the path groupoid of G between the images of x and y. At a generic path γ their comparison is the hom comparison of p_g at the source and the endpoint transported along γ. **Apply the induction hypothesis over that path groupoid**, since the target hom is grpd_{d−1}. Then apply the same induction hypothesis over C(A)². Extend by D⁻ and D⁺, and apply (EQ-pt) using the generic point lift from p_g. Both recursive calls decrease d.

For (T-hom-pt) the premise that the homs of X are truncated at n−1 gives grpd_{n+1} on X by T1 on the identity. The common-source comparison from parallel (n+1)-cells to C_n X, restricted over C(X)², has target of finite height by closure under globe cotensors and pseudo pullback. Its fibre comparisons are invertible by the assumed hom fillers. Thus the preceding argument applies, and Part B of the cited derivation finishes. This is conditional on (W). The higher cores in §§2–5 do not require (W).

Finally, removing declared schemes rules out the old choice hypothesis. It does not show that the remaining term constructors all commute with passage to a variable groupoid base. Conversely an arbitrary family of semantic values at points is not itself a derivation in the fixed syntax. Neither observation settles the general admissibility question.
