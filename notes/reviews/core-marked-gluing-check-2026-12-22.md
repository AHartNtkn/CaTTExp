# Check of the core-marked gluing (`kernel-soundness.md` §35.7)

2026-12-22, by the thread "Verify coherence for homwise Steiner diagrams". By hand, argument level. Checked: the base definition, the limits row and the Full row, as on main at b281220e.

**Verdict: the base definition fails, in two independent ways. The tensor row should not be built on it.** In both cases the counterexample of §35.6 comes back. The syntactic parts of the limits and Full rows hold and can be reused. The natural repair puts D-data at every level and works in C, the inductive (∞,ω)-categories, instead of 𝒱.

Notation: 𝓔 is the syntactic oriented category, enriched in 𝒱 = ∞Cat^coind, and G = 𝓔(⊤, –). "Tower-only" means tower-invertible but not in D.

## 1. P_D is not a functor on 𝓔

§35.7 says that base maps act on P_D by functoriality, since they preserve D. That gives an action of closed *terms*. The gluing needs an action of the hom-objects 𝓔(X, Y), and these are complete, so tower-only cells are paths in them.

Let g : p → q in Z be tower-only and A = [D¹, Z]. The maps ⌜g⌝, ⌜1_p⌝ : ⊤ → A are joined by a path in 𝓔(⊤, A) = GA. A functor P_D on 𝓔 sends this path to a homotopy between P_D⌜g⌝ and P_D⌜1_p⌝ : P_D⊤ → P_D A. At the point of P_D⊤ this is a path from ⌜g⌝ to ⌜1_p⌝ in P_D A. By §35.2 and FULL-mark, g would be `inv`. So P_D does not factor through 𝓔.

*Can the hom be defined without functoriality?* Take the full subobject of (1) on the pairs (f, h) that admit a filler σ_Y f ≃ P_D(h) σ_X. This condition is not invariant under equivalence in (1). Let A have an upstairs point u with σ(u) = ⌜1_p⌝, and take maps out of the unit. Then (u, ⌜1_p⌝) has a filler and (u, ⌜g⌝) has none, yet they are equivalent in (1). A full subobject in 𝒱 is replete, so it contains both. Then a glued point lies over ⌜g⌝ with upstairs part u, which is the configuration §35.7 says is excluded.

So the base must be a category 𝓔_D whose hom-objects have only D-cells as paths. Those are not coinductively complete, hence not in 𝒱.

## 2. Marks on cores do not determine marks on cotensors

σ is given on S^≃ only, that is, on objects. The limits row computes P_D(lim) = Cone_D correctly, but it does not construct σ for the glued limit. For the cotensor by D¹ one needs a map from the arrows of S to P_D[D¹, X]. An arrow of S determines a closed 1-cell of X only up to a path in GX, so up to tower-only 2-cells.

*Counterexample.* Tower-only 2-cells exist whenever tower-only 1-cells do. If g has a tower inverse h and both law cells g h ⇒ 1 and h g ⇒ 1 were in D, they would be finite inverse data, and g would be in D by evidence. So let γ : a ⇒ b : x → y in X be tower-only. Take S = D¹ with s picking a, which is the same as picking b, and σ picking x and y.
- The base maps ⌜a⌝, ⌜b⌝ : ⟦D¹⟧ → X, with the identity of D¹ upstairs, are both maps of core-marked objects from (D¹, ⟦D¹⟧). Their σ-data concern x and y only.
- So the cotensor by D¹ must have points over ⌜a⌝ and over ⌜b⌝, with the same upstairs part and the same path in G. σ of the cotensor has one value there, but ⌜a⌝ and ⌜b⌝ are not joined in P_D.
- One level up, the cotensor by D² has ⌜1_a⌝ and ⌜γ⌝ over one upstairs point. Full([D², X]; θ. θ inv), or the point-dependent body Full(⊤; _. θ inv), accepts the first and rejects the second. This is §35.6's counterexample one dimension up.

This holds even if §1 is repaired at the level of objects. Every level needs its own σ.

## 3. The limits row

- P_D(L) ≃ Cone_D(X_•) holds at sketch level, with fully faithfulness from (LAM-inv) as stated.
- "This covers limits" does not follow. A glued cone has arrows of S_i as its comparisons, and σ_i says nothing about them (§2). Only limits with no unmarked comparison are covered (products, and pseudo limits, where the comparisons are paths in S_i^≃). Lax limits, commas and cotensors are not.

## 4. The Full row, with bodies whose objects depend on the point

- **Items 1 and 2 hold**, given §35.2 and (LIFT-inv), also for bodies such as y ↦ D(y). A D-path e : a ≅ a′ gives Φ(e) : D(a) → D(a′) with inverse and laws in D, and c(a′) is conjugate to c(a). I tested D(y) = Full(⊤; _. θ(y) inv) at ⌜1_p⌝ and ⌜g⌝, and one more nesting, with D(y) as a parameter of the body of a second Full. Along D the test is stable. The failure is only along tower-only paths.
- **Item 3's formula is wrong as displayed.** S′_A is defined by the upstairs test alone. Let σ(u) = ⌜g⌝ with u upstairs a degenerate arrow. The upstairs test holds. Also ⌜1_p⌝ ∈ GF is joined to ⌜g⌝ in GA, so u is in S′_A ×_{GA} GF. But σ_A(u) = ⌜g⌝ is not in P_D F, so σ_F does not land where it is claimed to. *Fix:* require the base test too, S′_A := the points u with σ_A(u) ∈ P_D F at which the upstairs test holds.
- **The upstairs half of invariance is missing.** "Read at any representative" needs the displayed test to agree at (u, a) and (u, a′), not only c(a) and c(a′). For a dependent object this means that the displayed object over D(a) is carried to the one over D(a′) along Φ(e). Φ(e) is not a subterm of the body, so induction on the derivation does not supply this. It has to be proved in the gluing, by induction on object formers, as the displayed version of §35.2.
- **Item 4** then holds over a correct base. The points of W carry actual representatives up to D, which is what the argument needs.

## 5. The repair

Replace GX by G_D X, the Segal Θ-space whose value at θ is the space of closed θ-diagrams in X with paths in D, and glue along S → G_D X.
- This puts σ at every level at once. P_D X is its space of objects, and GX is its coinductive completion.
- G_D X is Rezk-complete at every level: a cell with inverses whose laws are in D has finite inverse data, so it is in D by evidence. It is not coinductively complete. So it lies in C, the inductive (∞,ω)-categories.
- P_D is functorial on the homs 𝓔_D(X, Y) by construction, which answers §1. G_D[Dᵏ, X] is built from all levels of G_D X, which answers §2.
- G_D preserves marked limits by the limits row's own computation, applied at every θ.

Two claims of §35.7 are then lost:
- *"Everything stays in 𝒱".* The upstairs parts cannot be kept coinductively complete. The residual's upstairs part is (S\T) ×_{S\G_D Y} G_D(X\Y), and at S = ∅ it is G_D(X\Y). So the formers have to be interpreted in C.
- *"The clock rule needs nothing".* (INV-clock) concludes a path from an infinite tower, and that fails in C.

## 6. Relation to the other check and to the new response

This check was done without knowledge of `kernel-soundness-36-2-32-4-35-6-check-2026-12-22.md` §4, which reached main at the same time. That check also finds that §35.7 fails and that the displayed objects have to live in C. The two reasons above, the error in the Full formula and the missing displayed form of §35.2 are additional.

The response in `kernel-soundness.md` §37 glues over E_D in C, which is the repair of §5. Two things to look for when checking it:
- its §4 should prove transport of the *displayed* objects along D-paths, not only of the syntactic test (§4 above);
- its Full object should require the base test as well as the upstairs test.
