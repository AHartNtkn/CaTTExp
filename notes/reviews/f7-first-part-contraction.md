# The F7 pullback formula at a first-part contraction prefix

Def 11 of `notes/conjectures/outbox/complete-rocq-formalization.md` allows the signature at (mor) to end with the first part of a cell between families. Def 14 describes that part as a map or cell of total objects. The second part is its compatibility cell over the common base. In `rocq/Kernel/Structures.v`, `cut e 1 es` uses `first_part` to replace a full `star_cell` with `star_cell_first`, and `first_star_faces` retains the total-object terms of its boundary. For an arrow with an empty boundary list the cut retains just the map declaration. The second component uses the cut through `comp_ty` and `one_comp` in that file and `gen_C`, `carried` and `one_at` in `rocq/Kernel/Morphisms.v`. The contraction telescope binds the cut target structure and its morphism, and its identity point is built from the cut source structure.

## An arrow between families in a cone

Work over a context `Γ` with an object `B` and the full data of a cocartesian family `E → B` at side ◁. In Rocq this is `Fam Cocart After data`, where all eight parts of `data` are over `Γ` and satisfy the fibration premises. Take the last signature `(X : ⋆, a : X → B, r : F → F)` with `F := a*E`. The carrier `X` is unbased, the leg `a` has carrier source `X` and fixed target `B`, and `r` goes between families over the common source `X`. The arrow stands after that source, at variance `+` and side ◁, with an empty boundary list. Record the source of `a` over `(X)` and the total-object source of `r` over `(X, a)`, so the final entry is `star_cell To F F (Some 2) []`, with `F` represented by a `pulled` value. The record `Some 2` keeps both earlier entries. These declarations meet the signature conditions in `rocq/Kernel/Places.v` for a fixed target, a carrier source, and a cell between pullback families.

For a morphism between the earlier entries of source structure `σ` and target structure `τ`, write `k : Xσ → Xτ` for its carrier component. Let `Wτ` be the total object of `F[τ]` and `p : Wτ → Xτ` its projection. The generic target arrow is a pair `(m, q)` with `m : Wτ → Wτ` and `q : m ; p ≡ p`, where composition is written in application order. Let `P` be the total object of `k*(F[τ])`, with projections `u : P → Wτ` and `s : P → Xσ` and pullback cell `b : u ; p ≡ s ; k`.

The right endpoint of the first morphism component in the F7 formula of `notes/rules-typed-at-every-signature.md` §4.6 is the total map of the pulled-back arrow.

```text
total(k*(m, q)) = into_pull Wτ Xσ Xτ p k P (u ; m) s i
i : (u ; m) ; p ≡ s ; k
```

The cone cell `i` is built by whiskering `q` with `u` and composing with `b`, with the required associativity coherence. In `rocq/Kernel/Limits.v`, `into_pull` passes `i` as a cone argument to `lft`. Thus the raw endpoint contains `q`. At the generic target of the cut, only `m` is bound for this arrow, so that endpoint is out of scope. A compatibility cell in the ambient context belongs to a particular target and does not bind the generic target’s `q`. On the source side, the literal pullback at the identity point likewise uses a compatibility cell beyond the data of the cut source. Judgmental equality in `spec/kernel-summary.md` §1 is syntactic equality after substitution. Applying the same component formula in the two contexts therefore fails at the cut.

## Dependence on the erased cell

Let `B` be the one-object groupoid `B(ℤ/2)`. Let `E` be the indiscrete groupoid on `{0, 1}` with its unique arrow `i → j` sent to `j − i` modulo two. The projection is a split opfibration with chosen lifts `i → i + g` of `g`. These lifts compose by addition. An arrow out of `i` of grade `g + d` factors through the chosen lift of `g` by the unique arrow out of `i + g` of grade `d`. This supplies the cocartesian lifting data in the example.

Take `Xτ = B` and `aτ = 1_B`. Take `Xσ = ⊤` and `aσ = k : ⊤ → B` at the sole object of `B`. The earlier leg square commutes. The pullback of `E` along `1_B` is equivalent to `E` over `B`, so compute using `E` as its representative and take `m = 1_E`. There are two natural choices for `q : p ⇒ p`, with constant component `0` or `1`, since `ℤ/2` is abelian.

An object of the groupoid pullback along `k` is a pair `(i, g)`, with `g` the pullback isomorphism from `p(i)` to the value of `k`. An arrow from `(i, g)` to `(j, h)` exists precisely when `g = (j − i) + h`, and it is then unique. Sending `(i, g)` to `i + g` gives an equivalence to the strict fiber, the discrete groupoid on `{0, 1}`. Pulling back `(1_E, q)` adds the component of `q` to `g`. Under the equivalence, the two choices give the maps `i ↦ i` and `i ↦ i + 1`. These are distinct even up to natural isomorphism. The same retained map can therefore produce different unprojected endpoints. The raw scope failure already follows from the cone argument of `into_pull`.

For higher family cells the analogous dependency can occur in the pulled-back boundary terms. `first_star_faces` retains the total-object terms and discards their accompanying cells, which can be arbitrary displayed terms.

The full family comparison in F7 has both over-base cells available. Its first component fails to extend literally to the cut. A projected presentation could compare maps after projection to `Wτ` in the first component, then compare the cone compatibilities in the second. The projected right endpoint `u ; m` uses the retained `m`. Such a presentation still needs a carried endpoint and higher boundaries formed from the retained data, admissible (nat) motives, and literal agreement of the first component in the full and cut telescopes. In particular, a (nat) motive needs its sources over the ambient context, and `P` varies with the generic target and morphism. The pullback universal property gives comparison cells between presentations, while literal agreement requires syntactic equality.
