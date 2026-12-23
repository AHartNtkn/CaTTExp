# Retiring `Lim{…}` and `Mu{…}` in the native checker: a plan

*Thread "Build a runnable kernel checker and dogfood proofs", 2026-12-23. This is a plan for rebuild item 4's last part (ledger S94). Slices 0, 1 and 3 are built and on by default (see "Status"). Slice 0 was added after a probe of `liftS`. Read in `reviews/checker-lim-mu-retirement-plan-check-2026-12-23.md`: sound, and E-1 to E-3 are applied.*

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

## Status (slices 0, 1 and 3)

Built in `checker/src/cone.rs`, for a last signature whose entries after the carrier W are legs a_v : W → A_v (a *discrete cone*). Every cell is (lift), (unit), (nat), (nat-β), (arrow) or a coherence.

| Term | Built as |
|---|---|
| det_j | (nat) at C′(τ⃗, h⃗) := (p⟨h⟩ ≡ p), p := 1 ; σ_j, with (nat-β) as its value at 1_σ. With the target a carrier, C′ := (p⟨h⟩ ≡ h_X ∘ p), and its value at 1_σ is (nat-β) followed by a unit law. |
| e_v : [σ] ; π_v ≡ σ_v | esym([σ]_v) ; det_v ; λ |
| uniq(σ, k, e⃗) : [σ] ≡ k | (unit) at C := ([σ]_W ≡ h_W), p := refl. It is given e_v : k ; π_v ≡ σ_v at each leg, and h_v := det_v ; λ ; e_v⁻¹. |
| η(h) | uniq(h ; π⃗, h, refl⃗) |
| (lift→), `LamC` | p_v := [c_v, c′_v, m_v] by (arrow) at j = 0, then T := First{ (X : *) (m : (V, I ▸ X)) } and σ := [T; [A_v, p_v]⃗]_W ∘ υ_m. Next, κ_z := uniq(…, σ[z], E⃗(z))⁻¹ for z = x₀, x₁, where E_v(z) : σ[z] ; π_v ≡ c_v is two associativity coherences, β of the cone, β of T at m and κ_z of (arrow). The result is mv(σ[i], κ₀, κ₁). |

The surface has `betaS`, `betaS'`, `betaSE`, `etaS` and `etaSE` for these terms. On a `Last{…}` cone, `pi`, `Lam`, `beta`, `beta'`, `eta`, `eta'`, `LamC`, `betaC`, `LamCU`, `betaCU` and `etaTri` are notation for them (vignette 75). A discrete `Lim{…}`, the checker's ⊤ and P₁(C) are elaborated as such cones by default; `KLIM_LEGACY` turns the old former back on, for comparison only. Then (T-lim), the source conditions of initial models, the action S(h) of a source and the cone rule at a projection end all read the cone as the limit it stands for. Under `KLIM_LEGACY` these five readings are off, and a cone has no object marks, so a `Last{…}` cone gains only the notation (review K-1). The audit names (T-lim) at a cone "(T-lim) at a cone".

The slice-3 terms:

| Term | Built as |
|---|---|
| `betaC` | Φ := LamC(m⃗) = mv(σ[i], κ₀, κ₁), then Φ ▹ π_v ≡ mv(σ[i] ▹ π_v, κ₀ ▹ π_v, κ₁ ▹ π_v) and mv(σ[i] ▹ π_v, E_v(x₀), E_v(x₁)) ≡ m_v, through the lemma Lk : (uniq(σ, k, e⃗) ▹ π_v) ; e_v ≡ e_v(σ). Lk is (unit) at the type of that ≡, with (unit-β) as its value at [σ]. The rest are coherences of ≡ (C1–C22 in `cone.rs`). |
| `LamCU`, `betaCU`, `etaTri` | the same construction with given ends u, u′, where κ_z goes on through uniq(u ; π⃗, u, refl⃗) |
| (T-lim) at a cone | Λ on cells of the legs' inverses |

At a list apex V = ⟪A, B⟫ the arrow's multimap is (A, B, I ▸ C): T's entry and the coherence heads take the list's inputs one by one (heads keyed by arity). A coherence head over multimap nodes whose contraction leaves ≡ terms in its type is checked by (SLOT-coh) at its lowest maps, the ≡ levels above them being cells like any other there. `rw` steps inside a leg of a cone's `Lam` by Λ on cells with identities on the other legs; insertion closes a gap under `LamC` leg by leg; and hole filling knows β of a cone on paths.

Inv of β and η is built by the rule. Inv of `LamC` with invertible legs is still (LAM-inv), a read of the legs' Inv. The audit names it "LamC (cone)", and slice 6 has to derive it.

The corpus passes in both modes (75's (T-lim) check fails under `KLIM_LEGACY`, as it should). Label reads over the corpus go from 437 to 386: `Beta` 144 → 118, grpd₁ at a former 44 → 27, `LamCU` 28 → 21, `LamC` 28 → 26 plus 14 "LamC (cone)". Vignette 45's old check that η_f is syntactically `LamCU` of the β cells is now a check that the two are parallel. The `Beta` reads left are over diagrams with arrows (slice 2); next are slices 2, 4, 5 and 6.

