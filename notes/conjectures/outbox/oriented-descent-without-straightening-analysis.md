# Oriented descent and the scope of Yoneda

The stated axioms have no nontrivial model of the prescribed kind. The issue is the unrestricted reading of maps in DJ. The free cocartesian fibration represents evaluation on **cocartesian functors**. The universal property for all slice functors fails even over the ordinary walking arrow.

After imposing the cocartesian restriction in DJ, there are two independent positive results. The enriched [cosieve calculation](oriented-descent-without-straightening-cosieves.md) establishes the hom formula in the cartesian-enriched presentation of higher categories. It also proves exponentiability of every map to the walking arrow there. The [walking-arrow calculation](oriented-descent-without-straightening-walking-arrow.md) gives the relative collage and the comparison into it for `B = D¹` with `(∞,1)`-categorical fibres. It also gives the cylinder localisation for that base. These calculations use model-level results about enrichment and Gray cotensors. They leave the derivation for general `B` and all finite marked computads from the corrected synthetic axioms open.

## 1. The one-arrow obstruction

Put `C = I = (0 → 1)` and take `Q = I × I → I` by first projection. This is a cocartesian fibration by the pullback axiom applied to `I → 1`. Equivalently, over an arrow `u` the lift at `(b, a)` is `(u, id_a)`. The fibred hom maps are projections to terminal categories wherever the source hom is nonempty. Their higher lifts and the whiskering condition are the product ones.

The slice `0 ↓ I → I` is isomorphic to `id_I`. Its two objects are `id_0` and `u`, and its nonidentity arrow projects to `u`. In this example both the lax and the ordinary slice have this description because the base has only identity higher cells.

An all-map morphism `0 ↓ I → Q` over `I` is a section, hence a functor `I → I` in the second coordinate. There are exactly three:

| Second coordinate | Value at `id_0` | Image of the arrow |
| --- | --- | --- |
| Constant at `0` | `0` | `id_0` |
| Identity | `0` | `u` |
| Constant at `1` | `1` | `id_1` |

These sections are inequivalent. An equivalence would induce equivalences at both endpoints, and the only equivalences in `I` are identities. The fibre `Q_0 ≃ I` has two inequivalent objects. In particular the fibre of evaluation at `0 ∈ Q_0` has two components. Thus DJ's parenthetical assertion on all maps fails already on components of mapping spaces. Sending the distinguished arrow of the slice to a cocartesian arrow in `Q` rules out the identity in the second coordinate. With that restriction, evaluation is an equivalence in this example.

## 2. Collapse if unrestricted DJ is retained

The obstruction also has a natural form that does not depend on the cardinalities of the example. For any category `K`, use the cocartesian projection `I × K → I` and the identification `0 ↓ I ≃ I`. Unrestricted DJ says that restriction at `0` induces

```text
Map(I, K) → Map(1, K)
```

as an equivalence, naturally in `K`. Yoneda forces `1 → I` at `0` to be an equivalence. The prescribed walking arrow has two inequivalent endpoints, so the axioms contradict its existence in either of the named higher-category models.

Even if an abstract interpretation allows this collapse of the walking arrow, DESC₀ then forces the initial and terminal objects to be equivalent. Use an unmarked edge of a constant diagram at `1`, with endpoint fibrations `∅ → 1` and `1 → 1` and the unique transport between them. Over a point every category is a cocartesian fibration and every functor is cocartesian. The base of the gluing is `I`. With `I ≃ 1`, both endpoint restrictions of the glued fibration must be equivalent. They are required to be `∅` and `1`, respectively. Finally the fully marked empty diagram and pseudo universality along `K → 1` imply that `K × ∅` is initial for every `K`. Since `∅ ≃ 1`, every `K` is initial. This argument uses the empty computad as an instance of the finite-computad axiom.

Thus there is no nontrivial independence problem for the axioms with unrestricted DJ. Any meaningful model or derivation needs the cocartesian reading of DJ.

## 3. What the corrected problem requires

Take the free property to mean

```text
Map_cocart/C(x ↓ C, Q) ≃ core(Q_x).
```

The core on the right matches the use of mapping spaces. A higher-categorical enhancement must specify the enrichment and its marked cells. In particular, the displayed equivalence gives no identification for the unrestricted slice hom out of `x ↓ C`. The product example detects this distinction before any choice of higher enrichment matters.

Pseudo universality gives a reduction that uses no cosieve hom computation. For an unmarked edge with `B = γ(x)`, put `S_B = B ⊗ I` and form the base pushout `C_h = S_B ⊔_{B × {1}} γ(y)`. Pullback of a cocartesian `E → C_h` gives

```text
E ≃ (E|S_B) ⊔_{h*E_y} E_y.
```

Thus the relative collage determines the cylinder-piece form of descent at that edge, by ordinary pushout pasting. Its universal property gives a map into `E'|S_B` over `S_B`. To get the comparison into `h*E'_y` over `B` requires the separate assertion about maps **into** a fibration over a cylinder. Replacing the latter with the universal property of the collage would change the mapping problem. The walking-arrow calculation proves both assertions for that base by calculating the mixed homs in each direction.

The enriched cosieve calculation settles the geometric pushout lemma in the model in which the mapping categories and the enriched coend are defined. It does not equip an arbitrary abstract model of the corrected finite axioms with that enrichment. Likewise the walking-arrow calculation uses a presentation of the Gray square and its cotensor tests. An axiom-only proof for general `B` would still need a comparison that accounts for higher cells in its mixed homs, including their compatibility with the higher generators and the marking of the index. Neither the one-arrow obstruction nor the model-level proofs give an independence result for that corrected formulation.
