# Is a map of groupoids with contractible fibres at a generic point an equivalence, without dependent products?

## 1. Setting

We work in a type-theoretic presentation of (∞,ω)-categories. Judgments have the form Γ ⊢ t. A context Γ declares objects X, maps f : X → Y, cells of all dimensions between maps, and hypotheses that a cell or a map is invertible. A cell between maps A → B is a *lax* natural transformation: for maps, k-cells A → B are maps A ⊗ Dᵏ → B, with ⊗ the Gray tensor and Dᵏ the k-globe. ⊤ is terminal and is the unit of ⊗. I is the walking arrow D¹. All limits, pullbacks and pushouts are homotopy-coherent. No equality of maps is strict: "commutes" always means "up to a given invertible cell".

A *point* of X is a map ⊤ → X. A *generic point* of X is a variable x : ⊤ → X added to the context. For p : A → X, the fibre A_x is the pullback of p along x. A statement "at a generic point x" is a judgment in Γ, x.

*How a generic point is read.* A premise in Γ, x may be used only at points ⊤ → X that are defined over Γ, or over an extension of Γ. It may not be used at a map U → X from another object U. In models, a point is a global point ⊤ → X. (If a generic point could be instantiated at an arbitrary stage U → X, the question below would be trivial: take the stage B and the identity of B.) A rule with a premise in Γ, x has to hold for every premise of that form in every model. This is stronger than admissibility, see question 2.

A *groupoid* is an object G such that G → [I, G], the constant arrows, is an equivalence. Every object X has a core Core(X) → X, through which each map from a groupoid factors essentially uniquely. A map m : A → B is *monic* if A → A ×_B A is an equivalence. A map of groupoids is (−2)-*truncated* if it is an equivalence, and (n+1)-truncated if its diagonal is n-truncated. An object B has *height* at most d if every cell of B of dimension at least d is invertible, with arbitrary parameters. So groupoids are the objects of height at most 1.

## 2. The rules

1. **Limits.** All finite limits, weighted by finite computads, with lax or invertible cells, with their universal property against all maps and cells W → lim. In particular lax cotensors [Dᵏ, X], where maps W → [Dᵏ, X] are maps W ⊗ Dᵏ → X.
2. **Closed structure.** Internal homs for ⊗ on both sides. X × Y is X ⊗ Y with its mixed cells inverted, and X ⊗ Y → X × Y is an equivalence if X or Y is a groupoid.
3. **Initial models.** For a finite signature that adds maps from given objects, cells of all dimensions, and invertibility conditions, the initial object with such structure under the given objects, or over a fixed object L. So finite colimits, localizations and free fibrations. The universal property is against all objects, with parameters. Nothing is assumed about the points of an initial model.
4. **Full sub-objects.** If c(x) is a cell or a map given at a generic point x of L, there is a map ι : L_c → L, full on all cells, such that c(x) is invertible for each point x of L_c, and a map h : W → L lifts to L_c iff c(h w) is invertible at a generic point w of W.
5. **Fibrations.** Cocartesian and cartesian fibrations E → X are those of (∞,ω)-category theory (Loubaton, arXiv:2406.05425), defined by explicit adjoint data at all levels of homs. They have transport along lax cells W ⊗ I → X, with the universal property of transport.
6. **Descent.** Cocartesian and cartesian fibrations in the sense of 5, and maps between them that preserve the lifts, glue along finite partially lax colimits. Pullback along a cocartesian or cartesian fibration preserves finite colimits.
7. **Detection of distinguished families.** Let E → X be a cocartesian fibration, V an object, and θ a family of arrows of E parametrised by V, that is, a 2-cell between maps V → E. For a point v of V, θ_v is an arrow of E. *Distinguished* is the largest property of such families for which: θ is distinguished iff (i) at a generic point v of V the arrow θ_v is a cocartesian lift, and (ii) the family of naturality squares of θ, parametrised by the arrows of V, is distinguished in the fibration of homs of E over homs of X. (The variance alternates with the level.) The rule: a distinguished family over a cell u is the universal lift of u as a family, so two distinguished families with the same source over the same u differ by an invertible cell. Over X = ⊤ a cocartesian lift is an invertible arrow, and the rule says that a distinguished family is an invertible 2-cell. Distinguishedness may be proved by finite cyclic certificates.
8. **Transport of terms along invertible cells.** Every term respects invertible cells between its parameters.

There is **no** dependent product along a map between groupoids, no universe, and no rule that turns a family of points y(b), given at a generic point b of a groupoid B, into a map out of B.

## 3. The statement, and what is known

> **(W)** Let f : P → B be a map of groupoids. Suppose that at a generic point b of B the map P_b → ⊤ is an equivalence. Then f is an equivalence.

- **(a) Cells.** Let G be a groupoid, V → G a map, and α a cell between maps V → Z. If α is invertible on V_g for a generic point g, then α is invertible. (From 4 and 7.)
- **(b) Fully faithful maps.** If v : J → W is fully faithful for the lax arrow objects, and a generic point of W lifts to J, then v is an equivalence.
- **(c) Monic maps to a groupoid.** If m : M → U is monic, U is a groupoid, and a generic point of U lifts to M, then m is an equivalence.
- **(d) Truncated maps.** (W) holds if f is n-truncated for a fixed n, by induction on n with (c).
- **(e) With dependent products** (W) is easy. The object of inverses of f over B is monic over B, and (c) applies to it.
- **(f) What (W) gives.** Let G be a groupoid and p : A → B a map over G that is an equivalence on the fibre over a generic point of G. If B has height at most d, for a fixed d, then (W) implies that p is an equivalence. The proof is by induction on d, for all G at once: (W) is the case d = 1. For d > 1 the comparison [I, A] → A² ×_{B²} [I, B], over Core(A)², is again a map of this kind with a target of height at most d − 1.
- **(g) Models.** Let 𝒳 be an ∞-topos. Take the (∞,ω)-categories internal to 𝒳, that is, the 𝒳-valued sheaves on Θ that satisfy the Segal and completeness conditions. They are taken to satisfy rules 1–3, 5, 6 and 8. Points are read as global points. Suppose that monic maps in 𝒳 are detected at global points, and that every set of global points closed under paths is the set of global points of a sub-object. This gives rules 4 and 7. Then (W) holds in this model: the map from the constant object on the global points of B to B is an effective epimorphism, and pullback along it is conservative. *Example:* 𝒳 the parametrized spectra (Hoyois, arXiv:1611.02267). In that model sections over a groupoid are **not** determined by sections at points. So (W) is strictly weaker than such a principle.
- **(h) Surjectivity.** Let f : P → B be as in (W). Let C be the pushout of B ⊗ I ← P ⊗ I → P. By 3 it exists. It is the cylinder on B, with the arrow c(b) at a point b collapsed for each point of P_b. At a generic b the fibre P_b has a point, so c(b) is invertible, and the full sub-object B_c of rule 4 is all of B. By (a), c is then invertible as a cell between the two maps B → C. This is surjectivity of f. The same holds for every iterated diagonal of f, since its fibres at points are contractible too. This does not suffice alone: in a general ∞-topos a map all of whose iterated diagonals are surjective need not be an equivalence.
- **(i) Finite groupoids.** If B is obtained from points by iterated finite pseudo colimits (those with invertible cells), then (W) holds for B, by descent.

## 4. Questions

1. Do rules 1–8 imply (W)? Give a derivation, or a model of rules 1–8, with points read as in §1, in which it fails. By (g), such a model cannot be the (∞,ω)-categories internal to an ∞-topos of the kind described there.
2. If (W) is not derivable, is it *admissible*? That is, if the premise is derivable in Γ, b by rules 1–8, is the conclusion derivable in Γ? One would replay the derivation over B, at the diagonal point of B, where P_b → ⊤ becomes f. The steps that do not replay directly are those that use an internal hom [P_b, Z] whose source depends on b, and initial models with parameters that depend on b. Over B they ask for a dependent product along P → B.
3. If (W) is not derivable, is this consequence of it derivable? **(T)** Let X be a groupoid and n ≥ 0 fixed. Suppose that at a generic pair of points x, y of X the groupoid of paths from x to y is (n−1)-truncated. Then X is n-truncated.

A derivation should say where it uses the hypothesis at a generic point as more than surjectivity, in view of (h).
