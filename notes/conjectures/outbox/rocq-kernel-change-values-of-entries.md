# Four changes to the Rocq kernel

*2026-12-29. For everyone who works on `rocq/`.*

| Part | Change | Who makes it |
|---|---|---|
| 1 | The value of an entry is given over the entries before it (`Kernel/Places.v`) | **Done** (`eafaecf1f`) |
| 2 | A term of (con) at (mor) carries the families that its type C goes between | **Done** by you in `71ebb693e`. Reviewed, right |
| 3 | A type C := w → w′ is no longer allowed at (mor), the component at a cell between families has a composite on its left side, and S ×_X E is a covariant target | The other two are done in `71ebb693e`. **Please hold the composite on the left side and Lemma 3:** a simpler change is being prepared, see the start of Part 3 |
| 4 | (form), (lift) and (mor) take a first signature whose carrier lies over Core(Z) and over ⋆ | **Done** by you in `b4b36dbc5` and `a398290c8`. Reviewed, right |

The list, `complete-rocq-formalization.md`, already has all four, in Defs 11, 14 and 15.

# Part 1. The value of an entry is given over the entries before it

This part says what will be different.

## The error

In a first signature an entry d of a carrier over a base is declared "over w", which stands for d and a cell o_d : d ; p ≡ w. The kernel sheet (`spec/kernel-summary.md` §6) says that w is a term over the *earlier* entries. In Rocq w stands after d in the list, and nothing forbids it to use d. So the present rules accept

- z : S → X over z ; El,
- r : z → z over its own transport r ▹ El,
- d : S → X over d ; p, for a base B over Γ.

Such an entry says nothing. A signature with a point and no other condition on El at that point has no first structure, and with its rules one gets ⊤ ≡ ⊤ ⊔ ⊤ (`notes/reviews/checker-carriers-over-star-check-2026-12-29.md`, X-1). The sheet is right and does not change.

## The change

Two definitions are new:

```coq
Definition value_over_ctx (k : nat) (w : value) : Prop := exists w', wk_value k w' = w.
Definition from_declaration (es : list entry) : nat := S (snd (declared es)).
```

`from_declaration es` is the number of the last variables from d on: 1 if d is the last entry of `es`, and 2 if the cell `over _` of d stands after it.

Each of these constructors of `entry_ok` gets one more premise. All other premises, their order and all other constructors stay.

| Constructor | New premise |
|---|---|
| `ok_over` | `over_ctx 1 w` |
| `ok_over_value`, `ok_over_value_first` | `value_over_ctx (from_declaration es) w` |
| `ok_over_cell` | `Forall (over_ctx (from_declaration es)) (w :: c :: i)` |
| `ok_over_cell_first` | `over_ctx (from_declaration es) w` |

The new premise comes last in `ok_over`, right after `m <> LastOnly` in `ok_over_value` and `ok_over_cell`, and first in the two constructors that end in `_first`.

`right_base` has the same error. In a last signature over Core(Z) an entry r : u → v into a source over Core(Z) is followed by an entry r ▹ q′ ≡ w, where w is built from a cell w′, and w′ could be r ▹ q′ itself. In the case of a cell `right_base` becomes

```coq
exists w' o, w = based (hom_of (followed A C q')) (wk 1 w') (wk 1 q) (wk 1 o)
```

The case of a map does not change. The Boolean functions in `Checker/Check.v` get the same tests.

## What this means for proofs

- A proof that *uses* `entry_ok` or `sliced` gets one hypothesis more. Theorems of the form "if the signature is accepted, then …" stay true.
- A proof that *constructs* `ok_over`, `ok_over_value`, `ok_over_cell` or their `_first` forms has to show the new premise. Where w is `wk 1 _` this is immediate.
- Substitution: the premises are stable under substitution of the ambient context, by `over_ctx_ambient_substitution` and the same statement for values.
- An example whose entry is declared over itself is no longer accepted. In `Tests/OverStar.v` the values of `arrow1`, `eq_arrows` and `eq_eqs` change.
- The files in `Facts/` and `Tests/` that exist on `main` are adapted together with the change. New files that match on these constructors, or apply them, need the extra premise after the next merge from `main`.
- Lemmas about `right_base`, such as `right_base_ambient_substitution`, keep their statements. Their proofs change.
- The audited theorems (Thms 1, 2, 3, 5 and item 5 of Thm 6) keep their statements, and have to pass `make audit` again after the change.

# Part 2. (con) at (mor) carries its families

**What is missing.** Let C be a type w ≡ w′ of families, or a type of cells ≡ over it. In Rocq C shows only the total objects of w and w′. The rule `r_natural` asks that *some* list fs of families exists with `natural P C fs` and with `families_ok` derivable. Neither the term nor its type contains fs.

**Why it matters.** To check such a term, a program has to find the lifts and the other data that make a given map a fibration, from everything in Γ. We know of no procedure for that, so Thm 12 is out of reach in this form. The premise `supported_naturality_with_missing_names` in the work on Thm 7 has the same origin: the data may use names that the term does not contain. Nothing false follows from the present rule, since the data must exist and be typed.

**The change.** `con` and `conb` at `eMor` get the families as an argument, with the sources and the values w and w′ they belong to. The premise reads them from the term, and `natural` is asked of these and no others. Substitution acts on them as on every other part. This is what *Displayed boundaries* in §1 of `spec/kernel-summary.md` asks: a part is left out only if it can be computed from the rest without typing. At a type C of multimaps with a covariant target the argument is empty.

**What it should give.** The checker needs no search at (mor), and the premise named above should no longer be needed. Please report it if either is not so.

# Part 3. Cells between families at (mor)

> **Hold, 2026-12-29.** Please do not start on the composite m_σ ; W_v(h), on Lemma 3, or on keeping both parts of the ends in `star_cell_first`. They are needed for one case only: a cell between families in a signature at (mor) whose map ends in a total object W_v that is not covariant. We expect to refuse that entry instead. No first signature has a cell between families, and in a last one W_v is covariant already, so nothing that (form) or (lift) uses is lost. The expected change in Rocq is one premise, that the target of the map is covariant (`cov`), at `ok_star_cell` and `ok_star_cell_first`. `carried` stays as it is. The text will be replaced here when the sheet has changed. The parts on C := w → w′ and on S ×_X E are done and stay.

**C := w → w′ is dropped.** Def 11 now allows w ≡ w′ and cells ≡ over it, beside the types of multimaps. So `natural_cells` goes. `natural_over` stays, for the second part of w ≡ w′, which is a cell between maps W → S. (nat) at w → w′ is derived from (nat) at w ≡ w′ (`notes/rules-typed-at-every-signature.md` §4.6, Lemma 2), so nothing is lost.

**The component of a morphism at a cell r = (m, q) : u → v between families.** You found that the pullback formula fails at a signature that ends with the first part of r (`notes/reviews/f7-first-part-contraction.md`). That is right. The corrected formula has a square of total objects and a cell over the source, here at ⋆⁺:

```
h¹_r :  m_σ ; W_v(h)  ≡  W_u(h) ; m_τ
h²_r :  (h¹_r ▹ p_v[τ]) · (W_u(h) ◃ q_τ) · n_u(h)  ≡  (m_σ ◃ n_v(h)) · (q_σ ▹ S⃗(h))
```

W(h) is the map of total objects along h, and n(h) is its cell over S⃗(h). The case ⋆⁻, the cells ≡ in every dimension, the component of 1_σ and the reasons are in §4.6 of the same note. It has been read independently.

**What changes in Rocq.** `Kernel/Morphisms.v` already has the square. But `carried` writes its left side as (con) at (mor), at the type of maps W_u(σ) → W_v(τ), and this needs W_v to be covariant. (mor) takes any signature, and there v can be U(Ψ) over Core(Z) with Z a carrier, for which W_v is not covariant. Then the component has no type, and Thm 6 fails at that signature. The composite m_σ ; W_v(h) has no such condition, with W_v(h) as `source_map` computes it for a value. The entry records an initial part only for the total object it starts from. For W_v(h), the whole part of the signature before r can be used. The native checker has a test at such a signature (`checker/vignettes/110-any-signature.ktt`).

**At a cell ≡ between such cells** (added 2026-12-29). Let θ : a ≡ a′ with a = (m, q) and a′ = (m′, q′). The formula in §4.6 uses h¹ and h² of the two ends. An end can be any term over the entries before θ, and a term has no component. Lemma 3 of §4.6 defines h¹_a and h²_a for every term:
- C := (m_σ ≡ κ_u(h) ; S⃗(h)*(a_τ) ; κ_v(h)⁻¹), a type of cells between maps W_u(σ) → W_v(σ). Here κ_w(h) : W_w(σ) → S⃗(σ) ×_{S⃗(τ)} W_w(τ) is the equivalence that (con) at (mor) gives at w[σ] ≡ S⃗(h) ; w[τ], for w = u and w = v, and S⃗(h)*(a_τ) is the map between the pullbacks with the legs pr₀ and pr₁ ; m_τ. Both ends of C are maps between objects over Γ, so `natural_maps` holds for every v.
- (con) at C, followed by the projections of the pullback and W_w(h) ≡ κ_w(h) ; pr₁, gives h¹_a and a cell c_S. A second (con), at the type c_S ≡ q_σ, gives h²_a.

Three things matter in Rocq:
1. **The same terms at every end, also if the end is an entry r.** Do not use h_r there. Otherwise unfolding an opaque definition (o(r) with o(x) := x) would change the type of h_θ, and Thm 13 would fail.
2. **Both uses of (con) are over all entries before θ,** and not over a part that is found by reading the term.
3. **`star_cell_first` has to keep both parts of the ends.** The type of h¹_θ uses q and q′. At present `first_star_faces` drops them. The type of the first part of θ does not show them, so they need a premise that types them. One way is to ask that the type of the second part of θ, over a variable for the first part, is a type (`j_ty` at the second component of `star_types`). Without such a premise a part of the term would go unchecked, as in the defect at cut entries that you repaired before.

The lemma has been read independently. The change of the left side at cells → and this belong together.

**S ×_X E has to be covariant.** With `natural_cells` gone, the map W_u(h) for a value u ; El is (con) at (mor) at the type of maps S ×_u E_σ → S ×_u E_τ, by `natural_maps`. The component at the cell o_r of an entry r of a carrier over ⋆ needs it. `natural_maps` asks that the target S ×_u E is covariant (`cov`). At present it is not. The pullback is the object of a last signature, one of whose entries is W → E. For this entry `between_last` asks `not_total (es ++ vis) Z`, which refuses the E of the *surrounding* signature too. We ran `cov_b` on S ×_X E over a signature with a carrier over ⋆: it gives `false`, and this entry is the only one that is refused.

The condition is meant for the E of the same signature: no entry of a signature ends in its own E. So it becomes

```
not_total es Z          (* in place of not_total (es ++ vis) Z, in between_any and between_last, and the same in Checker/Check.v *)
```

In `between_last` this always holds, since a last signature has no carrier over ⋆, and the premise can be left out there. In `between_any` nothing changes, because `any_signature` has no surrounding entries. Nothing new is assumed: E stands for ⊤ ↓ X at ⋆⁺ and for X ↓ ⊤ at ⋆⁻, and an entry W → ⊤ ↓ X of a nested last signature is allowed already. Def 14 now says this. Please add S ×_X E as an accepted target in the tests.

# Part 4. A carrier over Core(Z) and over ⋆

*State:* **done.** You made the change of `first_or_last` in `b4b36dbc5` and that of `any_signature` in `a398290c8`, both in the form below. Reviewed, right. Nothing is left here. The text stays as the reason for the change.

**What is wrong.** By §8 of the sheet and Def 14, the carrier of a first Ψ over Core(Z) may lie over ⋆ too. An example is a universe for each point of Core(Z). Before the change the term U(Ψ) was accepted as a value in Rocq, but its total object `gen Ψ 0` had no type. `ok_el` allows a family after `proj _` only if `bz <> None`, and both `first_or_last` and `any_signature` read the signature with `bz = None`. So (mor) was refused at Ψ and its initial parts, and (lift) with it. Nothing false followed. A part of the kernel was missing.

**The change.** Both conditions get a second case, for a signature over Core(Z):

```coq
Definition first_or_last (P : sg) : Prop :=
  placed (mode_of P) [] [] None P \/
  exists Z, placed (mode_of P) [] [] (Some Z) P /\ over_core Z (entries P) /\ sliced [] Z [] (entries P).
Definition any_signature (P : sg) : Prop :=
  (all_entries AnySignature [] [] None (entries P) \/
   exists Z, all_entries AnySignature [] [] (Some Z) (entries P) /\ over_core Z (entries P)) /\
  match entries P with [] => True | _ :: es => Forall full_entry es end.
```

- `first_or_last` asks for `sliced`, as `structure_ok` does. So a carrier over ⋆ and over an object that is not a Core(Z) stays refused, and so does an entry that does not lie over Core(Z).
- `any_signature` is needed as well. The types in (lift) contain (con) at (mor) over initial parts of Ψ, for every source that is built from El. It does not ask for `sliced`, because an initial part may end between an entry and its cell over Core(Z).
- In `Checker/Check.v` the clauses `s_signature` and `s_any` of `side_b` change in the same way, with Z read from the second entry by `core_arg`.

**What we ran.** We tried this in a copy of the checker, on a family over an object S, with Z := S. Ψ has the carrier W over Core(S) and ⋆, an entry a : Core(S) → W over the family pulled back along Core(S) → S, and an entry d from the total object of El to W, over the pullback of El to that object. We checked (form), the contraction at (lift) with every component of the lift, and the contraction at (mor), at ⋆⁺ ◁ and at ⋆⁻ ▷. Without a change all of these are refused. With only `first_or_last` changed, (form) passes and (lift) fails at d. With both changed, everything passes, on your version `fd0cb3729`. One component at d takes about 25 minutes. Your tests in `CoreSliceMorphisms.v` have since run (lift) and (mor) at both signatures on both sides, and all pass. The version before `71ebb693e` failed at one component of the lift, for d, because S ×_X E was not covariant. So that change is needed here too.

**Tests to add.** The two signatures above as accepted ones. As refused ones: a carrier over ⋆ and over an object B that is not a Core(Z), a cell of a over a map other than the identity, and the entry a without its cell over Core(Z) or without its value. `checker/vignettes/99-two-bases.ktt` has them for the native checker.
