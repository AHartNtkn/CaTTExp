# Are equivalences over a groupoid detected at a generic point, without dependent products?

## 1. Setting

We work in a type-theoretic presentation of (∞,ω)-categories. Judgments have the form Γ ⊢ t. A context Γ declares objects X, maps f : X → Y, cells of all dimensions between maps, and hypotheses that a cell or a map is invertible. A cell between maps A → B is a *lax* natural transformation: for maps, k-cells A → B are maps A ⊗ Dᵏ → B, with ⊗ the Gray tensor and Dᵏ the k-globe. ⊤ is terminal and is the unit of ⊗. I is the walking arrow D¹. All limits, pullbacks and pushouts are homotopy-coherent. No equality of maps is strict: "commutes" always means "up to a given invertible cell".

A *point* of X is a map ⊤ → X. A *generic point* of X is a variable x : ⊤ → X added to the context. For p : A → X, the fibre A_x is the pullback of p along x. A statement "at a generic point x" is a judgment in Γ, x. Substituting a point defined over Γ is allowed. Substituting a map U → X from a general object U is not.

A *groupoid* is an object G such that G → [I, G], the constant arrows, is an equivalence. Every object X has a core Core(X) → X, through which each map from a groupoid factors essentially uniquely. A map m : A → B is *monic* if A → A ×_B A is an equivalence.

## 2. The rules

1. **Limits.** All finite limits, weighted by finite computads, with lax or invertible cells, with their universal property against all maps and cells W → lim. In particular lax cotensors [Dᵏ, X].
2. **Closed structure.** Internal homs for ⊗ on both sides. X × Y is X ⊗ Y with its mixed cells inverted, and X ⊗ Y → X × Y is an equivalence if X or Y is a groupoid.
3. **Initial models.** For a finite signature that adds maps from given objects, cells of all dimensions, and invertibility conditions, the initial object with such structure over a given object L. So finite colimits, localizations and free fibrations. The universal property is against all objects, with parameters. Nothing is assumed about the points of an initial model.
4. **Full sub-objects.** If c(x) is a cell or a map given at a generic point x of L, there is a map ι : L_c → L, full on all cells, such that c(x) is invertible for each point x of L_c, and a map W → L lifts to L_c iff c(h w) is invertible at a generic point w of W.
5. **Fibrations.** Cocartesian and cartesian fibrations E → X are defined by explicit adjoint data at all levels of homs. They have transport along lax cells W ⊗ I → X, with the universal property of transport.
6. **Descent.** Cocartesian and cartesian fibrations, and maps between them that preserve the lifts, glue along finite partially lax colimits. Pullback along a cocartesian or cartesian fibration preserves finite colimits.
7. **Detection of distinguished families.** Let θ be a family of arrows, parametrised by V, in a cocartesian fibration. If θ is distinguished at a generic point of V, and so are its naturality cells, and theirs, and so on, then θ is distinguished as a family. "And so on" is read coinductively, by finite cyclic certificates.
8. **Transport of terms along invertible cells.** Every term respects invertible cells between its parameters.

There is **no** dependent product along a map between groupoids, no universe, and no rule that turns a family of points y(g), given at a generic point g of a groupoid G, into a map out of G.

## 3. What is known

- **(a) Cells.** Let G be a groupoid, V → G a map, and α a cell between maps V → Z. If α is invertible on V_g for a generic point g, then α is invertible. (From 4 and 7.)
- **(b) Fully faithful maps.** If v : J → W is fully faithful for the lax arrow objects, and a generic point of W lifts to J, then v is an equivalence.
- **(c) Monic maps to a groupoid.** If m : M → U is monic, U is a groupoid, and a generic point of U lifts to M, then m is an equivalence.
- **(d) Truncated maps.** Let f : P → B be an n-truncated map of groupoids, for a fixed n, with contractible fibre at a generic point. Then f is an equivalence, by induction on n with (c).
- **(e) With dependent products** the question of §4 is easy. The object of inverses of f over B is monic over B, and (c) applies to it.
- **(f) Models.** Let 𝒳 be an ∞-topos, and take category objects in 𝒳, with points read as global points. Suppose that monic maps in 𝒳 are detected at global points. Then the question of §4 has a positive answer in this model: the map from the constant object on the global points of B to B is an effective epimorphism, and pullback along it is conservative. *Example:* parametrized spectra. In that model, sections over a groupoid are **not** determined by sections at points, so (W) is strictly weaker than such a principle.
- **(g)** f is an ∞-connected map: the image of f, formed by 3, is all of B by (c), and the same holds for every iterated diagonal of f. This alone does not suffice, since ∞-connected maps need not be invertible.

## 4. Questions

> **(W)** Let f : P → B be a map of groupoids. Suppose that at a generic point b of B the map P_b → ⊤ is an equivalence. Then f is an equivalence.
>
> **(W_G)** Let G be a groupoid and let p : A → B be a map over G, with A and B arbitrary. Suppose that at a generic point g of G the map A_g → B_g is an equivalence. Then p is an equivalence.

1. Do rules 1–8 imply (W_G), for all G, A and B? Give a derivation, or a model of rules 1–8 in which it fails. By (f), such a model cannot be category objects in an ∞-topos with points read as global points.
2. If (W_G) is not derivable, is it equivalent, given rules 1–8, to (W)? And what is the weakest natural rule that gives it, stated without dependent products?

*Fallback, only if 1 resists:* the case of (W) where B is arbitrary and P is obtained from B by a finite signature as in rule 3.

A derivation should say where it uses the hypothesis at a generic point as more than surjectivity on points, in view of (g).
