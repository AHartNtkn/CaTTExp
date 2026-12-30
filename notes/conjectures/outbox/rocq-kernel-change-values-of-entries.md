# Seven changes to the Rocq kernel

*2026-12-29. For everyone who works on `rocq/`.*

| Part | Change | Who makes it |
|---|---|---|
| 1 | The value of an entry is given over the entries before it (`Kernel/Places.v`) | **Done** (`eafaecf1f`) |
| 2 | A term of (con) at (mor) carries the families that its type C goes between | **Done** by you in `71ebb693e`. Reviewed, right |
| 3 | A type C := w → w′ is no longer allowed at (mor), S ×_X E is a covariant target, and the map of a cell between families ends in a covariant object | **Done** by you in `71ebb693e` and `160451d4d`. Reviewed, right. The composite on the left side and Lemma 3, which stood here before, are **not needed** |
| 4 | (form), (lift) and (mor) take a first signature whose carrier lies over Core(Z) and over ⋆ | **Done** by you in `b4b36dbc5` and `a398290c8`. Reviewed, right |
| 5 | A map over Γ into Core(Z) is a projection of its source, and no family is made up for it | **Done** by you in `3c11fe816`. Reviewed, right |
| 6 | At (arrow), the move mv of a cell of dimension j ≥ 1 is one coherence, not (con) twice | **Done** by you in `aa92f30e3`. Reviewed, right |
| 7 | A nested signature may be over Core(Z′) whatever the signature around it is over. It settles `Tests/CoreSliceLiftCounterexample.v` | **Done** in `a16e6d388`. The general proof for ordinary lifts is in `09687fe62`. See [`nested-structures-over-core-answer.md`](nested-structures-over-core-answer.md) |

The list, `complete-rocq-formalization.md`, already has all seven, in Defs 11, 13, 14, 15 and 16.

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

**C := w → w′ is dropped.** Def 11 now allows w ≡ w′ and cells ≡ over it, beside the types of multimaps. So `natural_cells` goes. `natural_over` stays, for the second part of w ≡ w′, which is a cell between maps W → S. (nat) at w → w′ is derived from (nat) at w ≡ w′ (`notes/rules-typed-at-every-signature.md` §4.6, Lemma 2), so nothing is lost.

**The map of a cell between families ends in a covariant object** (2026-12-29, replaces the text on the composite m_σ ; W_v(h) and on Lemma 3). You found that the pullback formula fails at a signature that ends with the first part of a cell r = (m, q) : u → v between families (`notes/reviews/f7-first-part-contraction.md`). That is right. The component is that of two entries between total objects, here at ⋆⁺:

```
h¹_r :  (W_u(1) ; m_σ)⟨h⟩  ≡  W_u(h) ; m_τ
h²_r :  (W_u(1) ◃ q_σ)⟨h⟩  ≡  W_u(h) ◃ q_τ
```

This is what `carried` in `Kernel/Morphisms.v` writes today, and it **stays as it is**. The first line is (con) at (mor) at the type of maps W_u(σ) → W_v(τ), so W_v has to be covariant. It is not if v is a U(Ψ) over Core(Z) for certain Ψ with a carrier in Z. Before `160451d4d` such an entry was accepted by `any_signature`, and its component had no type. So Thm 6 failed there.

*The change.* The entry is refused. `ok_star_cell` and `ok_star_cell_first` get the premise that every other entry has for its target:

```
cov (es ++ vis) [] bz (val_total (snd (star_ends F G)))
```

and in `Checker/Check.v` the two clauses of `entry_step` get

```
&& check_cov previous (es ++ vis) [] bz (val_total (snd (star_ends F G)))
```

- **The second list is `[]` and not `hid`.** Inside a Ψ over Core(Z) the carriers around Ψ change only by pullback along Core(h), so they count as fixed here, as if they were in the context. With `hid` in its place the premise is too strong: it refuses a universe that is closed under maps, and examples in three other files of the native checker.
- No first or last signature loses an entry. A first one has no cell between families. In a last one the source is a carrier or X.N, so v is not U(Ψ) itself but a pullback of a fixed family, which is covariant. There the premise can be proved from the others (at `m = LastOnly`), and you may leave it out if you prove that.
- A U(Ψ) that is not covariant stays allowed as the value of an entry and as the source of a cell.
- A cell ≡ between such cells needs nothing more. `star_cell_first` keeps what it has, and nothing is recorded about its ends.
- The reasons are in `notes/rules-typed-at-every-signature.md` §4.6. We ran the change in a copy of the checker, on the 983 exported items of the native checker's files about carriers over ⋆: every verdict agrees with the native checker's, apart from 7 items that got no answer in the time limit. All your quick tests and four of the slow groups pass with it. The proofs in `Facts/` we did not adapt.

*Tests to add.* As refused ones: a cell between families that ends in a U(Ψ) that is not covariant, from a covariant source, from another U(Ψ), and with a cell ≡ between two of them. As accepted ones: the same U(Ψ) as a value and as the source. `checker/vignettes/110-any-signature.ktt` has them.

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

# Part 5. A map over Γ into Core(Z) is a projection of its source

*State:* **done.** You made the change in `3c11fe816`, with `slice_value_origin` for the values that stay. Reviewed, right. Nothing is left here. The text stays as the reason for the change. It settled the question that `rocq/Formalization.md` leaves open about `lies_value` and vignette 99, line 28.

**What is wrong.** `lies_value` takes a value w that occurs only in the derivation. If w is `itself N (Fam v s G)` with a family over Γ, then `family_ok` checks only the scope and the number of the terms G. So the derivation can name any map over Γ into Core(Z), with arbitrary terms in place of the lifts, and nobody types them. Your checker refuses this since `1b69bd8ae`, but the rules allow it, so Thm 12 cannot hold as things are.

**The decision.** The map is allowed, and the rule says so openly. If w : S → Core(Z) is over Γ, then its type is, so Z is over Γ. No morphism moves w or Core(Z). Every arrow of Core(Z) is invertible, so w is a family over Core(Z) up to ≡, and the lifts are not used. Two readers checked this by hand. To refuse the map instead, the rules would have to ask whether some fibration data for it exist, and no program can read that from the entry.

**The change.** In `Kernel/Places.v`, one new clause:

```coq
| lies_fixed hid Z vis S_ q : over_ctx (total entry_size hid) (core Z) ->
    fixed_in vis hid S_ -> fixed_in vis hid q -> lies_over hid Z vis S_ q
```

- `lies_value` no longer needs values `itself N F` with F over Γ. Please exclude them there, so that no derivation contains made-up data.
- In a value `pulled X t N F` with F over Γ, the source displays the total object of F and its map to N. Only these two are read, so the lifts need no type there either. It is enough to ask for the two terms in place of a whole family.
- The map q is always displayed, and so it is typed by the entry: in `over w` of the entry, in the cell o of `right_base`, or in the fibre product. `sliced_fixed` and `sliced_cone` display no projection. They stand in last signatures, whose sources contain a carrier, so `lies_fixed` does not apply to the whole source there. `formed_slice_has_typed_projections` has to be proved again with the new clause.
- In the checker, `demanded_projection` accepts q if Core(Z), S and q pass the three scope tests. This is your earlier `raw_ambient_projection_b`.

**What we ran.** We tried this in a copy of your checker at `656769860`: the scope test in `demanded_projection`, and the total object and map alone in `recover_family_origin`. On the native checker's files about ⋆ and Core(Z) (vignettes 82, 86 to 100, 103 and 110) no verdict differs: 1,874 items accepted by both, 50 refused by both, 16 without an answer in 8 seconds. We did not adapt the proofs in `Facts/`, and did not run your tests with it.

Vignette 99 has since been extended by a cell between maps that lie over a map w over Γ (lines 71 and 75, accepted), and by the same cell without `based` and a fibre product along a map through the carrier (lines 76 and 77, refused). With the change every item of it that gets an answer agrees with the native checker. So the one clause covers the cells too.

**Tests to change.** Vignette 99, line 28, and the bare map in `CoreSliceMorphisms.v` become accepted, and so does the composite of two identities. These stay refused: a map that is an outer entry (99, line 34), a map that mentions the carrier (99, line 36), and an object in the place of the map, at full generator formation. When the change is in, delete the lines of vignette 99 from `Tests/replay-known.txt`, and let `check-slice-replay.sh` expect `require_verdict 99-two-bases 28 K 1 0 0`.

# Part 6. The move mv at (arrow) is one coherence

*State:* **done.** You made the change in `aa92f30e3` (`arrow_move`). Reviewed, right. Nothing is left here, and the text stays as the reason for the change.

**What changes.** In the type of κᵢ at (arrow), mv moves c[i] along κ₀ : c[0] ≡ p and κ₁ : c[1] ≡ q. For maps (j = 0) it is one coherence. For cells (j ≥ 1) `mv` in `Kernel/Named.v` is `con_eq` twice. The sheet (§4.10) now makes it one coherence there too. Nothing false followed from the old form. The two forms are equal up to ≡.

**Why.** A coherence can mention only coherences in its type, and (con) is not one. So with the old form no coherence can speak of a moved c[i] at j ≥ 1. Constructions with arrows of dimension 2 need such coherences. The native checker always had the new form, and 18 of its items differ from your table only for this reason (vignettes 18, 38, 40, 41, 74 and 166).

**The change.** The new move takes the cell c and the arrow slot, since the context of the coherence has c, a, b and e and not a variable for c[e]:

```coq
(* c[e] moved along k : c[a] = p and l : c[b] = q, for a cell c of positive dimension: one coherence *)
Definition mv_cell (I : arrow_slot) (c : cel) (p q k l : tm) : tm :=
  let H := hom_of c in let G := generic 0 H in let o := shape_size H in let g := I_at I in
  let J := Slot (var g) (var (S o)) (var (o + 2)) (var (o + 3)) g in let C := Cel G (var o) in
  let side b y := let A := set_gap g (end_hom J b G) in eqT (ty_of A) (term (at_end J b C)) y in
  let T b := ty_of (set_gap g (end_hom J b G)) in
  gencoh (generic_ctx 0 H ++ [ty_of G; maps [] (I_ob J); maps [] (I_ob J); cell To 0 (maps [] (I_ob J)) (I_0 J) (I_1 J);
            T false; side false (var (o + 4)); T true; side true (var (o + 6))])
    (ty_of (tens J G (var (o + 4)) (var (o + 6))))
    (shape_args H ++ [term c; I_0 I; I_1 I; I_i I; p; k; q; l]).
```

In `arr_part`, the last case uses `mv_cell I C p q k0 k1` if `bs` is not empty, and `mv` as it is now if it is empty. The second case of `mv` and `con_eq` are then not needed for (arrow).

**What it costs you.** Item 5 of Thm 6 is proved for the old form. The clause of `Thm6_arrow` for bs ≠ [] moves an arbitrary m : ∂ᵢ(a, b). The new form moves only c[e], so the clause becomes: for c of the type H, and k : c[0] ≡ a′ and l : c[1] ≡ b′, the term `mv_cell` has the type ∂ᵢ(a′, b′). The proofs about the second case of `mv` change with it: `ArrowMoveHigher.v`, and parts of `ArrowMoveScope.v`, `ArrowRuleSubstitution.v`, `ArrowHeadBounds.v` and `UnfoldingArrowRows.v`.

**What we ran.** We tried this in a copy of your rules at `3c11fe816`, with an export that writes mv out as a coherence. On 104 vignettes of the native checker no verdict differs: 10,959 items accepted by both, 227 refused by both, 23 without an answer in the time limit. Of the 18 items that differed before, 17 are now accepted by both, and one of vignette 166 gets no answer in 130 seconds. We did not adapt the proofs in `Facts/`, and did not run your tests with it.

**After the change.** The replay writes mv by name for the free arrow only (the line `M` in `Tests/replay.ml` and in the native checker's export). That special case and the lines about S178(a) in `Tests/replay-known.txt` can then go. We remove them when your change is on `main`.
