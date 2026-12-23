# Retiring `Lim{…}` and `Mu{…}` in the native checker: a plan

*Thread "Build a runnable kernel checker and dogfood proofs", 2026-12-23. This is a plan for rebuild item 4's last part (ledger S94). Nothing in it is built yet. Slice 0 was added after a probe of `liftS`. Read in `reviews/checker-lim-mu-retirement-plan-check-2026-12-23.md`: sound, and E-1 to E-3 are applied.*

## Why this is next

After use₁ at level 2 (`checker-use1-higher-levels.md`), most of the label reads left in the corpus (`kcheck --cohinv-audit`, summed over the vignettes) come from the old limit and initial-model formers. They are formers of the old BREP, and the checker takes their invertibility from their labels:

| Reads | Source |
|---|---|
| 144 | `beta`, `beta'` |
| 32 | `betaCL` |
| 28 and 28 | `LamC`, `LamCU` |
| 44 | level-1 cells into a limit former, marked by (T-lim), with no datum |
| 61 | level-3 β-cells into a variable with the datum |
| 14 | cones (`cone`) |

That is about 350 reads. On the sheet (spec §6, "The rule"), every one of these is a cell of type ≡, a cell given by (lift) or (unit), or a cell between such cells. A cell of type ≡ carries its own Inv, so once the formers are the sheet's, these reads go away.

## The translation

The sheet's last structures already exist in the checker (`Last{…}`, `liftS`, `ups`, `Mor`, `Nat`, `Unit`, vignettes 61–62). The plan keeps the surface names and makes each old former notation for the sheet's term.

| Old former | The sheet's term |
|---|---|
| `Lim{ diagram \| θ }` | the cone `Last{ (W : *) … }`. A vertex v gives an entry a_v : W → A_v. An arrow x : v → w gives a cell entry r_x : a_v ; x → a_w, or r_x : a_v ; x ≡ a_w when x is marked `inv`. A 2-cell of the diagram gives a cell entry one dimension up. |
| `pi(L; v)` | `ups(L; a_v)`, and `ups(L; r_x)` at an arrow leg |
| `Lam(L; W; c⃗)` | (lift)'s [c⃗] at the carrier |
| `beta(L; …; v)` | \|e_v⁻¹\|, for the cell e_v : c_v ≡ [c⃗] ; π_v of (lift) at the entry a_v, since the old `beta` has type [c⃗] ; π_v → c_v. `beta'` is \|e_v\| (review E-1). |
| `eta(L; f)` | \|u\|, for u : [f ; π⃗] ≡ f by (unit) at C(h) := ([τ] ≡ h) with τ := f ; π⃗ and p := refl, read at h := f (§11, *Uniqueness*; the shape of `ResUnit` in vignette 65; review E-2) |
| `LamC`, `LamCU` | an arrow f → f′ into the limit. When the last entry is a cell, this is (lift→): [φ, m] (§11, *Arrows into a limit*). When it is a leg, it is (lift) in multimaps (W, I ▸ –) followed by (arrow) at j = 0 (slice 0; review E-3). A cone with several entries takes them one at a time, since ∀Δ is ∀Δ₀ with the last entry added. |
| `betaC`, `betaCU`, `betaCL` | the two cells of (lift→), [φ, m] ; p ≡ φ and mv([φ, m] ; υ_r) ≡ m, read as cells |
| `Mu{ Δ }`, `rec`, `cone` | `First{ Δ }`, (lift) and morphisms (`Mor`) |
| (T-lim), (O-init) | the datum derived by (GRPD-intro) at the limit or the initial model (item 2, `grpd-k-cotensor.md` §§3, 5) |

Every Inv in the right-hand column comes either from a cell of type ≡ or from the rule. None of them reads a label.

## Slices

The slices are not independent. `LamC` reads `Lam`'s structure, so `Lam` cannot become (lift) until Λ on cells is (lift→) as well. And (lift→) needs one thing the checker does not have yet. An arrow f → f′ into ∀Δ is a structure of Δ in the multimaps (W, I ▸ –), and `liftS` takes structures in maps only: (lift) of `Last{ (W : *) (a : W -> A) (b : W -> B) }` at entries `dlift(f, f2, x) : (V, I ▸ A)` is refused. The sheet derives the multimap case by currying (§11, *Structures in multimaps*: curry σ to a structure on L\A/R, lift, and evaluate), using the residual case of (lift), which the checker has (`cutc`, `rescell`). So the order is:

0. **(lift) in multimaps (L, –, R ▸ A)**, derived by currying through the residuals, and with it (lift→) and (unit→) as derived terms. Vignette first.

1. **Cones over discrete diagrams:** ⊤, products, and `Lim` with objects only. `pi`, `Lam`, `beta`, `beta'` and `eta` become notation. Check that the corpus still passes, and that the audit shows β reads going away.
2. **Arrows in the diagram.** Lax arrows become → entries, pseudo arrows become ≡ entries, and their legs and β's are translated.
3. **`LamC`, `LamCU`, `betaC`, `betaCU` and `betaCL`** become notation for slice 0's (lift→) and (unit→). In practice slices 1 and 3 land together, because `LamC` reads `Lam`.
4. **2-cells in the diagram.** These are entries with j = 2, read through (arrow) at j = 2.
5. **`Mu{…}`** becomes First, with `rec` as (lift) and `cone` as morphisms.
6. **(T-lim) and (O-init)** become the derived datum at the former. This removes the 44 reads into limit formers.

## Risks

- **Syntactic type equality.** The corpus states many types in terms of the old formers. Translating at elaboration keeps a stated type and the term built for it in one form, because both are elaborated the same way. A type that mentions a β cell's ends, though, now has (lift)'s cell, whose ends are written by (nat). For a cone, (lift)'s cell at a is (1 ; f)⟨h⟩ ≡ [σ] ; π_a. So β also needs the ≡ p⟨h⟩ ≡ p for a target over Γ, which the sheet gets from (nat) at that type, and a unit law. That can differ syntactically from what the old former wrote. Each slice runs the whole corpus before it lands.
- **Lax versus pseudo.** The old `Lim` decides from the arrow's mark whether a cone cell is → or ≡. The sheet decides from the entry's type. These agree, but the mark is read in one more place: (T-lim) concludes `grpd` for the limit. That stays a read until slice 6.
- **2-dimensional diagrams.** The old checker refuses β, η and Λ on cells over a 2-dimensional diagram (K8). Slice 4 is the first place where those would exist.
