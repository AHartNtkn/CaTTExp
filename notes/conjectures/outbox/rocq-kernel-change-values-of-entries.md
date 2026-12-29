# A correction to `rocq/Kernel/Places.v`: the value of an entry is given over the entries before it

*2026-12-29. For everyone who proves something about `Kernel/Places.v`. The change is being made in the repository by the maintainers. Please do not make it a second time. This note says what will be different.*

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

The new premise comes right after `m <> LastOnly`, and first in the two constructors that end in `_first`.

`right_base` has the same error. In a last signature over Core(Z) an entry r : u → v into a source over Core(Z) is followed by an entry r ▹ q′ ≡ w, and w could be r ▹ q′ itself. In the case of a cell `right_base` becomes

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
