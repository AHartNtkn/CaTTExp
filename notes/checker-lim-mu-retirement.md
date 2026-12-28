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

## Slice 5 in detail: `Mu{…}` as a first structure

The old `Mu{ Δ }` is BREP's ∀Δ.X: a map W → N is Λ(W; c), with c : W → X under the binder (X, entries of Δ). A model σ gives the projection rec(N; σ) : N → X[σ], and β(N; σ; W; c) : Λ(W; c) ; rec(N; σ) → c[σ]. On the sheet N := First{ Δ }, with carrier N, generic structure υ, and [σ] : υ → σ by (lift). The translation:

| Old former | The sheet's term |
|---|---|
| `Mu{ Δ }` | `First{ Δ }` |
| `rec(N; σ)` | [σ]_X |
| `Lam(N; W; c)` | c read at the generic model: X := N, each entry e := υ_e, and the bound model's projection rec(N; X, …) := 1_N |
| `beta(N; σ; W; c)` | \|nat_c(σ)\|, where nat_c(σ) : c[υ, 1] ; [σ] ≡ c[σ, [σ]] is the naturality of the body along the lift. It is built by recursion on c (below). |
| `eta(N; h)` | Λ(W; h ; rec) = h ; 1_N, so η is the right unitor |
| `cone(N; σ; τ; h; c⃗)` : gen ; h → rec(N; τ) | (unit) twice. gen := [υ]_X ≡ 1_N is (unit) at the identity morphism (vignette 5's step 3, a probe below), and [τ]_X ≡ h is (unit) at the morphism (h, c⃗), whose cells are the ≡ of Inv(c_e). The old rule needs every c_e to be inv, so these exist. |
| `LamC(N; W; γ)` | γ read at the generic model, as for `Lam` |
| `betaC(N; σ; W; γ)` | the naturality of the cell body γ, by the same recursion one dimension up |

**nat_c by recursion.** A body is built from the entries of Δ, the bound projection π := rec(N; X, …), terms that do not mention the binder (parameters), composition, identities and coherences.
- At an entry e, nat is β of the first structure at e, \|det_e\|⁻¹ ; [σ]_e. This is the dual of the cone's det, built in `cone.rs` already for T's β.
- At π, it is the left unitor 1 ; [σ] ≡ [σ].
- At a parameter, it is refl.
- At a composite or a coherence, it is whiskering and the associators. A coherence of the operation case is natural along its arguments' ≡'s through the same cells.
A body outside this grammar keeps the old β, with an audit label of its own ("Beta (Mu body)"). These bodies cover the corpus: an entry, comp(π, e), comp(c, π), mcomp(e; π, id), and cutc(…) in vignette 24.

**Probe** (`project-files/scratch-checker/first-nat-probe.ktt`). ℕ := First{ (X)(z : ⊤ → X)(s : X → X) }. β at z is \|det_z⁻¹ ; [σ]_z\| with det_z from (nat) and a unit law, and gen ≡ 1_N is `Unit{ N | N, zero, succ | [k⃗ => gen ≡ k₀] | 1_N, NatB_z, NatB_s | refl }`. Both check with no label read.

**Left for later in slice 5:** carriers marked `grpd k` (`Mu{ (X : *)^{grpd 1} … }`, six uses), which unfold to entries on the sheet (`grpd-k-cotensor.md` §5); `match` and families over an initial model; and insertion, `rw` and holes under the binder, which read Λ's body.

**Plan check** (`notes/reviews/checker-mu-slice5-plan-check-2026-12-23.md`). The translation is faithful. Two gaps: N-1, nat for a map whose source or target is a source other than X (pairing into a cone source, `cutc` into a cotensor, `mcomp` for multimap entries), and N-2, the cone at any σ, which is one (unit) at the composite morphism [σ] ; (h, c⃗).

## Status (slice 5, step 1)

Built in `checker/src/mufirst.rs`. On any first structure, `rec`, `Lam`, `beta`, `beta'`, `eta`, `eta'`, `cone`, `cone'` and `LamC` are notation for sheet terms (vignette 76, which is vignette 5 over `First{…}`, with no label read). With `KMU_SHEET` set, a `Mu{ Δ }` whose Δ is one carrier X followed by unmarked operations S → X, S X or a fixed object, is elaborated as `First{ Δ }`; any other Δ keeps the old former.

| Former | Built as |
|---|---|
| rec(N; X, …) under the binder | the lift [X, …]_X at the generic variables. This replaces the plan's 1_N: β at the generic model, which cone bodies use, needs the projection to be a lift. |
| `Lam(N; W; c)` | c at υ, so zero is υ_z and succ is [υ]_X ; υ_s |
| nat at an entry e | (lift) at e after det_e (cone.rs's `cone_det_at` at a morphism out of υ), and λ⁻¹ ▹ [σ] when the source is X |
| nat at the projection | (G ▹ [σ]) ; λ, with G : [υ]_X ≡ 1_N by (unit) at 1_υ |
| nat at comp(f, g), id(X) | associators, whiskering of ≡ (one coherence each, `mf_as`, `mf_wl`, `mf_wr`) and unitors |
| `eta(N; f)` | \|(f ◃ G) ; ρ\| |
| `cone(N; σ; τ; h; c⃗)` | \|U⁻¹\|, U : [τ]_X ≡ [σ]_X ; h by (unit) at the morphism k : υ → τ with k_X := [σ]_X ; h and k_e := det_e(k) ; associators ; (β_e(σ) ▹ h) ; c_e's ≡ (from its Inv), whiskered by [σ] at a source X. This is any σ (review N-2; vignette 76 checks it between two arbitrary models). |
| `LamC(N; W; γ)` | γ at υ |

A body outside the grammar is refused with a reason (vignette 76's `fail` on comp3); no label is read for it. Review: `notes/reviews/checker-mu-first-step1-check-2026-12-23.md` (no findings).

## Status (slice 5, step 2)

The class is now on by default (`KMU_LEGACY` turns the old former back on, for comparison). The whole corpus passes in both modes, and label reads over the corpus go from 386 to 279. Step 2 added:

| Piece | Built as |
|---|---|
| `etaTri(N; f; σ)` | one coherence over G generalised (u : N → N, G : u ≡ 1_N): (\|f ◃ G ; ρ\| ▹ L) ≡ \|α ; f ◃ ((G ▹ L) ; λ)\|, at G and L := [σ]_X |
| β on paths (hole filling) | υ_j ; [σ]_X ⇒ S([σ]) ; σ_j and [υ]_X ; [σ]_X ⇒ [σ]_X, as two-atom redexes |
| `rw` inside a model | a step in entry k of σ gives [σ] → [τ] as the sheet's `cone` at h := 1, with coherences at the other entries (invertible steps only, as before) |
| `match` | rec at the model of the clauses |
| `fam`, DESC₀ | over a first structure whose operations have fixed sources; the colimit's leg at j is υ_j |
| a colimit source | an old `Mu{…}` may have a first structure M(X) as a source: positivity reads its operations, and M(h) is [M(B), S_j(h) ; o_j]_Y with o_j M(B)'s operation at υ |
| `LamC(N; W; ?)` | a hole at the expected type itself |

## Status (slice 5, step 3)

Review of step 2: `notes/reviews/checker-mu-first-step2-check-2026-12-23.md` (one minor finding, W-1: `LamC` over a first structure did not check its apex; it now does, vignette 76).

An operation's source may now be a discrete cone of X and fixed objects, such as X × X (review N-1, first part). On the sheet the action of such a source S on h is (nat) of the identity, S(h) := 1_{S(N)}⟨h⟩. Three lemmas connect it to the cone, each by (nat) over the carrier with its value at 1 from (nat-β) and unit coherences:

| Lemma | Built as |
|---|---|
| S(h) ; π_k ≡ π_k ; h (≡ π_k at a fixed leg) | (nat) at C′(t, k) := (S⟨k⟩ ; π_k ≡ π_k ; k) |
| nat at a pairing c = [c⃗] into S: c[υ] ; S([σ]) ≡ c[σ] | uniq at S(A), with each leg through the lemma above, β of the two cones and nat of c_k |
| S([σ]) ; q ≡ S([σ] ; h), for the user's pairing q = [π_k ; h] | two maps into a cone with ≡ legs are ≡ (uniq twice) |

β, the cone rule and `rw` in a model use these. The cone rule's structure cell at such a source is c_e : σ_e ; h → q ; τ_e, with q written as a pairing, as the old former has it. A `Mu{…}` with such sources is now on the sheet by default. Vignette 13's binary trees read no label, and label reads over the corpus go from 279 to 270.

## Status (slice 2, step 1)

Review of slice 5, step 4: `notes/reviews/checker-mu-first-step4-check-2026-12-27.md` (no findings).

A diagram with lax arrows has the cone Last{ (W : *) (a_v : W -> A_v) … (r_f : a_y -> comp(a_x, θ_f)) … }, with one cell entry per arrow f : x → y, in the direction of the old former's legs and components (`src/acone.rs`). The checker recognises such a signature by its shape, so a cone written out as `Last{ … }` already takes `pi`, `Lam`, `beta`, `beta'` and `eta`:

| Former | Built as |
|---|---|
| `pi(L; v)`, `pi(L; f)` | υ at the leg, υ at the cell entry (type π_y → π_x ; θ_f) |
| `Lam(L; W; c⃗)` | (lift) at the carrier |
| `beta` at a vertex | as for a discrete cone |
| `beta` at an arrow: (Λc ◃ π_f) ; assoc′(Λc, π_x, θ) ; (β_x ▹ θ) → β_y ; c_f | (lift)'s cell at r_f, Nat⟨[σ]⟩(1 ◃ c_f) ≡ [σ] ◃ υ_f, with det at the cell, Nat⟨k⟩(1 ◃ c_f) ≡ conj(k′_y, 1 ◃ c_f, K(k′_x)), by (nat) over the entries before r_f (its value at 1 from (nat-β), and from (nat-β) of the vertices' det). The rest is generic heads (conj inverted, mf_h4, associativity and whiskering of ≡ for 2-cells) and two heads E1, E2 over e_x, e_y that contract to pasting contexts. A cell with a composite end such as υ_f is never a head's variable: it enters only by instantiating a head over cells with variable ends. |
| `eta(L; f)` | (unit) at C := ([σ] ≡ h_W), with σ := (h ; υ_v, (h ◃ υ_f) ; assoc′(h, υ_x, θ)) as the old former has it; the morphism's cell at r_f is det at the cell followed by unit and associator heads |

Vignette 78 checks these over the walking arrow, a lax pullback and the parallel pair, with three controls; it reads no label. `Lim{ … }` with arrows was translated to this cone only under `KLIM_ARROWS=1` (it is the default now, *Default* below), because Λ on cells (`LamC`, `LamCU`) and β on cells (`betaC`, `betaCU`, `betaCL`) over it are not built yet. Under the switch the corpus still fails in vignettes 4, 18, 21–25, 38–41 and 44, all at those formers (or at items that name their results). They need (lift→) for a cone with cell entries. That is step 2.

**Plan for step 2.** Slice 0 builds Λ on cells into a discrete cone as a structure in the multimaps (W, I ▸ –): its legs p_v := [c_v, c′_v, m_v] by (arrow) at j = 0, lifted through T := First{ (X : *) (m : (W, I ▸ X)) }, so that â_v := [A_v, p_v]_X : T → A_v, and λ := mv(([T; â⃗] ∘ υ_m)[i], κ₀, κ₁) with κ_ε from uniqueness at the ends. With cell entries, a structure also needs â_f : â_y → â_x ; θ_f, a 2-cell between maps out of T, and T's own rules give maps and cells of type ≡ only. The sheet's route (§6, *Structures in multimaps*) reads a structure on the list (W, I) as a structure on the tensor W ⊗ I. The checker has the pair row (`cutc(pair0; b)`, `cute`), but only for operations: a cut's ball must be an operation (n = 0). So step 2 is:

1. **2-cells out of T, derived through the residual.** (Correction: a first draft here called this blocked.) For s : b → c between multimaps (W⃗ ▸ Z), Cut(s) : [T; Z, b] → [T; Z, c] is built as the sheet's *Structures in multimaps* says (curry, lift, evaluate), all of whose pieces the checker has: A := [b, c, s] : (W⃗, I ▸ Z) by (arrow) at j = 0 over the list apex; m′ := cutc(r; A) : (W⃗ ▸ Z/I); g := [T; Z/I, m′]_X; M := evr ∘ (g, 1_I) : (T, I ▸ Z). Then κ₀ : M[x₀] ≡ [T; Z, b] and κ₁ : M[x₁] ≡ [T; Z, c] by T's (unit), from υ_m ; M[x_ε] ≡ b (or c) through (lift) at m, `rescell` and (arrow)'s κ_ε, and Cut(s) := mv(M[i], κ₀, κ₁). Its value at υ_m is s up to these cells. (The pair row's own uniqueness is not needed: T plays W ⊗ I, as in slice 0.)
2. **The arrow components, and which gap.** ac_cut (`tcut` in the surface) is built and checks: Cut(s) for s in the last gap, with no label reads. A 2-cell out of T in its own gap corresponds to a cell s in the *last* gap of (W⃗, I ▸ Z), after I, and the old former's arrow component m_f : c_f ; (m_x ▹ θ) → m_y ; c′_f has exactly the orientation of a cell after I. The checker's (arrow) at j = 1 (`dlift`) builds cells *before* I only, so σ_f is built with the two interval directions swapped: Q₀ := [c_y, c_x ; θ, c_f] and Q₁ := [c′_y, c′_x ; θ, c′_f] : (W, I′ ▸ A_y) by (arrow) at j = 0 (I′ the arrow's direction), then Σ := dlift(Q₀, Q₁, m_y, m_x ▹ θ, m_f) : Q₀ →[1] Q₁ (moved along the κ's of Q₀, Q₁), whose ∂ᵢ, Q₀[i] ; q → p ; Q₁[i], is m_f's type. As a multimap [Q₀, Q₁, Σ] : (W, I, I′ ▸ A_y), and read in its last gap it is σ_f := mv(([Q₀, Q₁, Σ] ∘ (1, 1, i′)), κ_y, κ_x) : p_y → θ ∘ p_x, with κ_y : [Q₀, Q₁, Σ] ∘ (1, 1, x′₀) ≡ p_y and κ_x by (arrow)'s (unit) at j = 0 (their ends and cylinders from dlift's κ's). Then â_f := Cut(σ_f), moved along [θ ∘ p_x] ≡ [p_x] ; θ.
3. **Uniqueness into an arrow cone with data at the arrows.** κ_ε needs (unit) into L from a map k with e_v at the legs and, at an arrow, the β-shaped ≡ E_f : (k ◃ υ_f) ; assoc′ ; (|e_x| ▹ θ) ≡ |e_y| ; σ_f. This runs step 1's chain for β at an arrow backwards (heads whose ≡ hypothesis has a variable end, then a cancellation of the invertible |λ|).
   For κ₀ at k := ([T; â⃗] ∘ υ_m) ∘ (1⃗, x₀) and the arrow f, E_f is (det at the cell) followed by Q′ : conj(e_y⁻¹, 1 ◃ c_f, K(e_x⁻¹)) ≡ k ◃ υ_f, and Q′ runs: (a) whisker associativity, k ◃ υ_f ≡ u ◃ ([T; â⃗] ◃ υ_f) with u := υ_m ∘ (1⃗, x₀); (b) step 1's β at the arrow for [T; â⃗]; (c) whiskering (b) by u; (d) u ◃ â_f through â_f := mv(Cut(σ_f), refl, U): (M ∘ (1, i)) ∘ u ≡ (M ∘ (υ_m, 1)) ∘ (1⃗, x₀, i) ≡ A ∘ (1⃗, x₀, i) (T's β at m, then `rescell`) ≡ σ_f(x₀) moved (κᵢ(A)) ≡ P[i] moved (κ₀ of σ_f's M) ≡ c_f moved (κᵢ(P)); (e) the vertex identifications (slice 0's chain at x₀) cancel the moves. κ₁ is the same at x₁ with Q, c′_f.
   Done locally (not merged yet): uniqueness from β-shaped data (`ac_uniq`), the move of step 1's β for [T; â⃗] along u (`acbeta.rs`, over `chain2.rs`), Tk, Ak (the arrow's analogue of Lk, at either end), Cut-β (`acut.rs`), and the evaluation D_f (`adf.rs`) at both ends x₀ and x₁. With G_v := Kp_v⁻¹ ; κ_ε(p_v), Kp_v := (β_v ▹ x_ε)⁻¹ ; Z : p_v(1⃗, x_ε) ≡ u ; â_v, D_f is: σ_f at x_ε is c_f (or c′_f) moved along the κ_ε's (EA: plugging commutes with mv, M(1⃗, 1, i)(1⃗, x_ε) is M(1⃗, x_ε, 1)(1⃗, i) moved, κ_ε(M) and κᵢ(P or Q), with the ≡'s identified by Ak for ky, U₁ and U_θ); u ◃ â_f is σ_f(1⃗, x_ε) moved (WMV, Cut-β and one head); and two ≡-of-≡ heads (over Tk for U) plus one generic head finish. Every head's context contracts (an ≡ whose ends are both composites is first solved for a variable end, `adf_sl`). On top of it Λ on cells into a cone with arrows (`aclamc.rs`) checks against its rule's type for arr(F) and for the lax pullback (two arrows sharing a vertex), with a unary apex. A list apex (W, V) still fails, already at step 1's β at an arrow: the step-1 and `acbeta.rs` heads are unary and instantiated at lst(W, V), while esym and etr outside them are spelled n-ary, so the spellings differ. The fix is to make those heads generic over n inputs, as `adf.rs`'s are.
4. `betaC`, `LamCU`, `betaCU` and `betaCL` then follow slice 0's pattern, with β at an arrow from step 1. betaC at a leg j: Λ(m) ▹ π_j is mv(σ(1⃗, i) ▹ π_j, κ₀ ▹ π_j, κ₁ ▹ π_j); σ(1⃗, i) ▹ π_j is m_j moved along the e_j's (e^L_j, β_j, κᵢ(p_j)); Lk for `ac_uniq` (the same (unit) argument as slice 0's, at a leg) identifies the ≡'s with β_j(c)⁻¹ and β_j(c′)⁻¹; a generic head finishes, as in D_f. betaC at an arrow is an ≡ between the two 3-cell paths of `betacl.rs`, by the same moves one dimension up.

`Lim{ … }` with arrows is now this cone by default (below, *Default*).

**Gaps under KLIM_ARROWS=1 (2026-12-28).** With Λ on cells and betaC at legs built, the corpus under KLIM_ARROWS=1 fails in 12 files. By cause: (a) betaC at an arrow entry (18, 38); (b) Inv of Λ on cells, which the (DES) marks need (04 at the lax pullback): tcut(s) is not inv even when s is (review of step 2a), so Inv(Cut(s)) must be derived, or wait for slice 6; (c) `rw` does not look inside arrow-cone lifts (21); (d) the source and positivity conditions for operations whose sources are limits with arrows, and the P₂-based truncation library on top of them (22, 24, 39, 40, 41); (e) list and multimap apexes, where unary heads instantiated at lst(…) meet n-ary esym and etr (25, and the list-apex case above); (f) a hole in Λ on cells' components gets no expected type yet (44); (g) arrow cones get no (T-lim) object marks, since the cone branch of obj_marks is discrete-only, so the FULL mark at an object mark fails where inv_l(al) goes into a Lim with arrows (23; review G-2 of PR 4190). (g) is a decision read like slice 6's "(T-lim) at a cone". This thread owns all seven. (b)–(g) are closed, and (a) is a read under the new default (*Default* below).

*Closed since (local, 2026-12-28):* (f) Λ and Λ on cells elaborate each component against its type, legs first, so holes and gaps work as over the old former (44 passes). (c) `rw` looks inside lifts into cones with arrows, by the old former's leg-and-arrow bookkeeping (`lim_lamc_core`) with Λ on cells built by `ac_lamc` (21 passes). (b) is the (LAM-inv) read of slices 0 and 3, extended to Λ on cells into a cone with arrows: every component inv (legs and arrow components); like the cone case it is a read until slice 6 derives Inv, and the audit counts it as "LamC (cone)" (04 passes). (g) is (T-lim) at a cone with arrows: the meet over the vertex entries, as for the Lim{…} it stands for, a decision until slice 6 (the audit names it "(T-lim) at a cone"; this branch, and the source conditions of (d), also apply by default to a user-written `Last{…}` cone with arrows, as they have to discrete cones since PR 4052); FULL's object marks now look through the entry types of a cone (23 passes). (d) the source conditions (positivity, the inv-source condition) and the action S(h) read a cone with arrows as its Lim{…}, an arrow's θ fixed or X's identity, and P₂(C) of `trunc 0` is built as that cone under the flag (22, 24 pass). (e) at a cell entry instantiated at a multimap apex, the cell is whiskered by the unary whiskL at lst(W⃗) (S1′), and the generic ≡ heads (esym, etr, refl) read a multimap as the unary lst(W⃗) → C, so an ≡ over it has one spelling inside and outside unary heads instantiated at lst(W⃗) (25 passes, and Λ on cells with a list apex, vignette 81). Left: (a) betaC at an arrow entry, which 18, 38, 39, 40 and 41 need (the P₂-based truncation library uses it).

**Default (2026-12-28).** `Lim{ … }` with lax arrows is the cone by default; `KLIM_ARROWS_LEGACY=1` turns the old former back on, for comparison only. Gap (a) is not closed: betaC at an arrow entry is a read, a primitive whose type is the old former's 4-cell path_B ⇛ path_A written with the cone formers (`ac_bca_type`), and the audit names it "betaC at an arrow (cone)". This is fewer reads than before, not more, because under the old former the same cell was the `BetaCL` read and everything around it read too. Over the corpus (audit totals, a file's imports counted again in each file that imports them) the reads go from 265 to 197: `Beta` 50 → 2, grpd₁ at a former 27 → 0, level-3 grpd_k at a variable with a datum 65 → 8, `LamC` 7 → 4 and `LamCU` 2 → 1, against betaC at an arrow 32 → 76 (the same four files; more Inv queries now reach it because the formers that used to stop them are built) and the decision reads "(T-lim) at a cone" 2 → 27 and "LamC (cone)" 14 → 19, which slice 6 derives. The corpus passes in all four modes (75's designed failure under `KLIM_LEGACY`).

*Progress on (a), 2026-12-28 evening:* kf and kg are identified on vignette 38's instance. kf ≡ β_y(c)⁻¹ in two heads: IKA cancels κ₀(P)⁻¹ ; refl ; ept(κ₀(M))⁻¹ ; reo⁻¹ ; ept(ky⁻¹) against Ak at ky (end 0) into κ₀[c_y, c′_y, m_y]⁻¹, and KFB is `acl_yb`'s pattern with e_L split as v₁⁻¹ ; (v₂ ; v₃), so that the E inside KA (its formal inverse) is generic too. kg ≡ (β_x(c′) ▹ θ)⁻¹ ; as(Λc′, π_x, θ) in two heads: IKG uses Ak at U₁ and Ak at U_θ (end 1, the second moved by MVL to solve for thz(κ₁[c_x, c′_x, m_x])), and KGB adds the unit of T at θ ∘ p_x through T's Tk (moved by MVL2) and the rewrite HE : E′ ≡ E″ (GE, a groupoid law, under CG, a congruence), because e_Lx splits into three ≡'s of which only the whole contracts. What is left of (a) is ks and kt: ks : mv(c_f ; (m_x ▹ θ); kf, kg) ≡ (Λc ◃ π_f) ; (Φ ▹ (π_x ; θ)) and kt likewise with m_y ; c′_f, which should split at c_x (c′_y) into β at f in mv form and the leg's betaC at x (y) in mv form; then the assembly, as `acl_fb`.

*Plan for ks and kt (2026-12-28, night):* ks : mv(c_f ; (m_x ▹ θ); kf, kg) ≡ (Λc ◃ π_f) ; (Φ ▹ (π_x ; θ)) carries U₀ (through κ₀ = za ; U₀⁻¹ inside L1's K_s), while the target carries β_g(c) (lifts and (nat) of c only). An atom census of the terms confirms it: ksN has the two uniq (unit) terms and no Lk, bcx and bcy have the legs' Lk (unit) terms and their (unit-β), β_g(c) has only c's lifts. So ks needs **Lk at an arrow entry** (LKF), the arrow analogue of `ac_lk`: how U(h⃗) carries β at g. Design: (unit) is J over the morphisms h⃗ : σ → υ, so take the family C_g(h⃗) := SY(lifts) ≡ SY(h⃗) ; RW(h⃗), where βB(h⃗) is `ac_beta_arrow`'s construction run over h⃗ (with e_v(h⃗) := h_v⁻¹ ; (det_v(h⃗) ; λ), which is `cone_beta_eq` at the lifts), SY := βB solved for σ_g (σ_g ≡ |e_y|⁻¹ ; (h₀ ◃ υ_g) ; as ; (|e_x| ▹ θ), a generic SOLVE head, with UNSOLVE and the round trip RTS also generic), and RW(h⃗) carries |e_y(h⃗)|⁻¹ ; (h₀ ◃ υ_g) ; as ; (|e_x(h⃗)| ▹ θ) to its value at the lifts by the legs' Lk J-terms J_v(h⃗) (`ac_lk`'s (unit) term at the bound h⃗), the interchange of |U(h⃗)| with υ_g and naturality of as. The base RW(lifts) ≡ refl follows from (unit-β) of U and of the J_v, split in two heads because υ_g (composite target υ_x ; θ) and θ may not meet in one head. At the lamC morphism h⃗ = (k₀, e⃗, B⃗), SY(h⃗) relates to B_g through acu_cell's chain (a round trip). Then ks is one head in the style of KFB/KGB whose context contracts Λc by U₀, c_y, c_x by the arrow objects' κ₀, c_g by κᵢ(P), β_y(c), β_x(c) by the legs' Lk, β_g(c) by LKF, m_x by κᵢ of its arrow object, and the L-cone's atoms (e_L's, X′ of L solved for â_g, T's β's, Cut-β) as in the forward chain; kt likewise at end 1.

*Progress on (a), 2026-12-29:* RWB is built: RW(lifts) ≡ refl, from (unit-β) of uniq's family and of the legs' Lk families, through one abstract chain head (opaque 2-cells, opaque steps, and for each step an ≡ to its canonical form) and five small heads (TRIV, A1B, A2B, N1B, N2B), so LKF cleans to SY(σ) ≡ SY(h⃗) ; RW(h⃗) at the lamC morphism. Two kernel additions were needed, both untrusted-side or definitional: refl at a cell of type ≡ over ≡ (the coherence over the generic m-fold ≡-sphere at a ≡ a, as refl at ≡ over a cell type already was), and the elaborator's contraction plan tries the entries in reverse order when the forward greedy order strands one (x ≡ y twice and an ≡ between them); the kernel still verifies every step. The corpus passes.

*How ks and kt get identified (2026-12-29).* No head can hold both an arrow-component cell (c_g, υ_g, or Λc ◃ υ_g, whose targets are composites with θ) and θ as a separate variable: the cell's target must be a variable or contracted, and contracting it frees the other. So the identification and the assembly are chain-level: rewrites of windows of a composite (`ch_rw`), each by a small head that is either free of the arrow cell or keeps it opaque (a 2-cell variable between variable 1-cells, instantiated at the composites), as in RW. Order of work: (1) congruence of mv2 in kf and kg (the ≡ over ≡ contraction is now available), turning the collapsed chain into ich(Φ, π_g) ≡ mv2(e_y⁻¹, (e′_x ▹ θ)⁻¹ ; as, ks′, kt′; m_g); (2) the assembly path_B ≡ path_A with ks′ ≡ T_s and kt′ ≡ T_t as test-only hypotheses, where T_s is built from SY(σ) (b1f solved for c_g) and the solved form of betaC at x (m_x ≡ |e_x|⁻¹ ; (Φ ▹ π_x) ; |e′_x|), so that the target forms are fixed by what the assembly needs before they are proved; (3) ks′ ≡ T_s: ks′ splits as the mv of a vertical composite into a c_g part (E at the end x₀, moved by κ₀ and the arrow unit) and an m_x part (the cell at i), the c_g part is uniq's B_f at the end-0 morphism (both are L's β at g whiskered by υ_m(x₀) and the evaluation of Cut(σ_f) at x₀), which LKF and RWB carry to SY(σ), and the m_x part is compared with betaC at x; (4) kt′ ≡ T_t likewise at end 1.

*Assembly built (2026-12-29, later).* On vignette 38: MV2K turns the collapsed chain into X′ : ich(Φ, π_g) ≡ mv2(e_y⁻¹, (e′_x ▹ θ)⁻¹ ; as, ks′, kt′; m_g); MV2X splits path_B's first factor as |XS| ; (β_c(y) ◃ m_g) ; |XT| (with RK : rest ≡ |kg⁻¹| and WLC, WRVC moving whiskers along ≡'s); Ξ_Q and Ξ_P are path_A's prefix q₁ … q₇ and path_B's suffix p₂ … p₆ as right-nested ≡ chains with |Ξ_Q| ≡ Q and |Ξ_P| ≡ P, from generic companions of each library coherence (its ≡ form, |≡| ≡ the 3-cell, the ≡ congruence that replaces its 3-cell argument m : u ⇛ v by X : u ≡ v, and congruence in m). `abc_assemble` then gives path_B ≡ path_A from two goals, checked with them as test-only hypotheses:
- OS : VS ≡ Ξ_Q, where VS := (s₂ ◃ RK) ; XS(ks′) ; (A ▹ s) (A : |e_y⁻⁻| ≡ |e_y|);
- OT : (A ▹ t)⁻¹ ; XT(kt′) ; (t₂ ◃ RK)⁻¹ ; Ξ_P ≡ refl.
*Split built (2026-12-29, later still).* On vignette 38 both collapsed moves now split: ksN ≡ VCMV(A, B) and ktN ≡ VCMV(A′, B′), where VCMV(a, b) : mv(s₁ ; s₂; kf, kg) ≡ s₁′ ; s₂′ is built from a : mv(s₁; kf, km) ≡ s₁′ and b : mv(s₂; km, kg) ≡ s₂′. Each step type has its middle move named once (L1: k ▹ q; PA: Z(q, k₀); SQE's K: ept(kb, p₀); rvs/rvt: reo; Kc1/Kc2: ept(ks, p₁); Ks/Kt: κ₁(P)⁻¹, κ₀(Q)⁻¹), and `abc_split` builds the two halves as heads over just the entries each half uses (plus the ≡ hypotheses among them), with ks ≡ VCMV(a, b) as a third head over the step's own context. The nest is walked by `abc_split_rec`: KCOMPC (KCOMP congruence) and VCMVC (KCOMP of VCMVs is the VCMV of KCOMPs) at each KCOMP, MVINVC and MVINVV at each MVINV, and two heads for the collapsed mvh steps (MVR ; vwl⁻¹ and MVR ; vwr⁻¹). A's right end is Λc ◃ π_g and B's is Φ ▹ q, as planned. One kernel change came with it: the cell form of the (SLOT-coh) side condition (`slotcell.rs`) now treats a ≡ left in the type after contraction as a cell, the same as the bare form (`check_slot_head`) already does. Without it, a ≡ between ≡'s over a context with a gap entry (Kc1's) was refused. The default-mode corpus passes with the change.

*KM and the shape of the rest (2026-12-29, later still).* The split's middle move is identified too: KM : km ≡ (e_x ▹ θ)⁻¹ ; as, by the kg identification (IKG, then KGB) run at end 0 of Λ's interval with c in place of c′ (Ak from σ_f's x₁-side data at ε = 0; the SQE data is shared, since the SQE step's middle move is ept(kb, p₀) for the same kb). With KF and KG this puts all three moves of VCMV(A, B) in β form: A : mv(c_g; e_y⁻¹, (e_x ▹ θ)⁻¹ ; as) ≡ l₁ ◃ π_g is βB at the lifts restated, and B : mv(m_x ▹ θ; (e_x ▹ θ)⁻¹ ; as, (e′_x ▹ θ)⁻¹ ; as) ≡ Φ ▹ (π_x ; θ) is betaC at x with anat, restated.

What this means for OS. A head can take an ≡ as a variable only when one end of it is a variable that it contracts, so an ≡ with composites at both ends (βB, anat, betaC at x, θ-whiskered) can only enter a head as an instance of a variable X : u ≡ v whose ends u, v are themselves variables. So OS is built at the instance level as a chain of ≡'s between ≡'s, each one an instance of a small generic head:
1. XS(…ksN…) ≡ XS(…VCMV(A, B)…), a congruence in ks (ks a variable, S : ks ≡ ks′ contracting ks′);
2. XS of a VCMV, transported by MV2K/KSS, ≡ the associator chain of vwl(U, XS_b) and vwr(XS_a, m_x ▹ θ) (a, b variables, all ends abstract);
3. Kα : XS_a ≡ the βB part of Ξ_Q (q₅ … q₇ with |km⁻¹| unfolded by KM), and Kθ : XS_b ≡ the anat and betaC-at-x part (q₁ … q₄), each an ≡ between ≡'s with the same composite ends;
4. vwl/vwr congruences and associativity of ≡ chains reassemble Ξ_Q.
Steps 1, 2 and 4 are generic. Step 3 carries the content. For Kα the route is: LKF and RWB give SY(lifts) ≡ SY(h⃗₀) ; RW(h⃗₀) (SY := βB solved for c_g); a round-trip head RT : βB(acu_cell(B)) ≡ B (generic, with the det cell opaque) turns SY(h⃗₀) into B_f at end 0 solved; and B_f at end 0 is D_f at ε = 0, the end-0 counterpart of the forward chain at i, so A against it is the same construction at the boundary of i. If that last comparison does not close structurally, W2 applies: redefine B_f in `ac_lamc_parts` as the β-shaped form of the forward chain's c_g part at the end, which uniq, Lk and LKF accept because they are generic in B_f.

*Kα, the route (2026-12-29, later still).* The c_g half's steps, in order from c_g (printed by KBCA_LEAF): Ks (c_g to P(i) through κ₀(P), κ₁(P)), Kc1 and rvs (to M at i, read J first), SQE along σ_f and SQE along E (to (υ_m ; (L ◃ π_g)) at i), PA (to plug(υ_m ; l₂, x₀) ◃ π_g, moving by Z) and L1s (to l₁ ◃ π_g, moving by κ₀ ▹ π = (Z ; un⁻¹) ▹ π, un := uniq(k₀, e₀, B_f) at end 0). Only L1s involves uniq. So A = A₀ followed by a transport along un, where A₀ (all steps but L1s, plus L1s's Z part) lives at k₀ = υ(x₀) ; l₂ and does not depend on uniq or Φ. On the other side, LKF and RWB give SY(lifts) ≡ SY(h⃗₀) ; RW(h⃗₀), RW(h⃗₀) being the transport along U(h⃗₀) = un. So Kα splits into (i) the two transports along un agree (J-naturality, generic) and (ii) SY(h⃗₀), βB of uniq's own morphism solved for c_g, ≡ A₀ solved for c_g.

For (ii), take W2: let `ac_lamc_parts` build B_f at end ε as the β-shaped form of A₀ (and of its end-1 twin from the kt split), instead of from D_f. This is not circular, since A₀ does not involve uniq or Φ, and uniq, Lk and LKF are generic in B_f. Then (ii) is a round trip: βB(acu_cell(shape(A₀))) solved ≡ A₀ solved. A head may take A₀ as a variable, because A₀'s right end (k₀ ◃ π_g, abstracted as a 2-cell w) is a free variable it contracts, and the conclusion may contain any terms built from the context. So RT is one generic head, once βB and acu_cell are refactored into functions of their parts (the det cells, k′_v, λ_v, e_v, w, p, θ), with no kernel Sg terms. What W2 adds is the move conversions at k₀ (kf₀ ≡ e_y(k₀)⁻¹ and km₀ ≡ (e_x(k₀) ▹ θ)⁻¹ ; as, with e_v(k₀) = as ; (u ◃ e^L_v) ; G_v the entries uniq already uses), i.e. IKA/IKG without the Lk half. Λ's terms change for every vignette with an arrow entry, so the whole corpus is the check that the new B_f has the type uniq expects.

*W2 checked (2026-12-29, later still).* On vignette 38: A₀′ (the c_g half's steps up to PA, then a move along Z alone, L1A) has moves kf₀′ ≡ e_y(k₀)⁻¹ (IKA, then KFB₀: KFB with U and LK taken out) and km₀′ ≡ (e_x(k₀) ▹ θ)⁻¹ ; as (IKG at ε = 0, then KGB₀), the very e_v(k₀) that uniq is given at end 0. Moved by those (MVK), XS, ABSK (|((e_x ▹ θ)⁻¹ ; as)⁻¹| ≡ assoc_r ; (|e_x| ▹ θ)) and ac_v3 give an ≡ with exactly B_f's type, and uniq accepts it in B_f's place. What is left for W2 proper: compute the forward chain after L1 inside `ac_lamc_parts` (it uses only the T-level data, sgt, l₂ and υ_m, never κ_ε or Φ), build B_f at end 0 this way and at end 1 from the kt split's c′_g half, and run the corpus.

*W2 in Λ (2026-12-28).* Under `KLAMC_W2=1`, `ac_lamc_parts` builds B_f at both ends from the forward chain after L1 (`abc_fwd0`, `abc_bf_w2`), and uniq accepts it. The whole corpus passes with the flag, and the default mode is unchanged. Three fixes were needed. The split reads KCOMP whose congruence is the cone's C7, which is what `acs_mvcong` builds at a cone's cell (vignette 18). The move recognizers return an error, not a crash, on non-moves (vignettes 21, 39, 44). And a list apex keeps the old B_f (vignette 81). At a list apex, the β equations are whiskerings at lst(W⃗) (`mf_wr`), while the forward chain's moves are `apl` at W⃗. A bridge between the two cannot be a generic head, because lst would stand in its type. No audited betaC read is at a list apex. Cost: vignettes 40 and 41 take about 22 s and 3.5 GB each with the flag, against about 2 s without it. So W2 stays behind the flag until the round trip (Kα) uses it.

*RT, the shape it has to take (2026-12-28).* On vignette 38 with W2, βB at uniq's morphism h⃗₀ has the factors ac_v3, evcr, ac_va, evcl, ac_e2, while the B_f that uniq is given has ac_v3, evcr, evcl, evcl, abc_gc1. Their ends differ, too. βB recomputes e_v from h⃗₀ (e_v′ = h_v⁻¹ ; (det_v ; λ_v), with h_v = det_v ; (λ_v ; e_v⁻¹)), so e_v′ ≡ e_v only by a cancellation. Hence RT is βB(acu_cell(B)) ≡ B moved along e′_v ≡ e_v at x and y, not βB(acu_cell(B)) ≡ B on the nose.

RT also cannot be one generic head. A head's context must contract to a globular pasting context. π_g : π_x ; θ ⇒ π_y, and so w = k ◃ π_g, has a composite source. A context with both u_x ; θ and u_y over T → B is not linear. And c_g's source c_x ; θ is composite. A head can take one of c_g and w as a variable end that it contracts, but not both. So RT is built like ac_fin and acu_cell themselves, as a chain of small heads, each local to one hom (hom(W, B), with every map abstract) or to one whiskering. The pieces are: CANC, (det ; xp⁻¹)⁻¹ ; det ≡ xp; the congruence of invconj, with invconj(c5⁻¹ ; c6(X)) ≡ X; h4 against h4 backwards (acu's x₁ … x₄); ac_fin's s₁ … s₅ against acu's s₁₂₃ and s₅; and the cancellation e′_v ≡ e_v at the legs. Each piece is the inverse of one step of acu_cell. Then the transports along un (Kα (i)), Kθ and OT remain.

*RT built (2026-12-28, later).* On vignette 38 (under `KBCA_RT` with W2), `ac_rt` gives RT : βB(h⃗) ≡ T_left ; B_f ; T_right⁻¹ at the morphism h⃗ that acu_cell builds from B_f, with T_left = s₁₂₃′ ; s₁₂₃⁻¹ and T_right⁻¹ = s₅⁻¹ ; s₅′ (primes: ac_fin's steps at e′_v = h_v⁻¹ ; (det_v ; λ); unprimed: acu_cell's at e_v). It is a chain of fifteen small heads in `acrt.rs`, each local to one hom: CANC, the invconj congruence and INV56 (βB's X2 against acu's X); H4F (h4 as D ; (|e| ◃ X)), G1, H5a, H5b and G2 (h4 of acu's x₁ … x₄ against acu's Z); the h4 and vwr congruences, vwr over a chain (G5), the C1 cancellations Hc and Hd, and one regrouping head G3. Where an ≡ had composites at both ends (acu's Z : w ; |e2| ≡ |e| ; m, or V : A₀ ; |λ| ≡ B₀ ; |λ|), the head generalizes the right end to a free variable y that the ≡ contracts, states the result up to a coherence N(y) or M(y), and a second coherence head cancels N or M at y's actual value; G2 (G ; v ≡ Z from G ≡ Z ; N and v ≡ N⁻¹) joins the two. `rt_inst` instantiates these heads by matching their entries' types, so only the hypotheses are passed. What remains of Kα: the e′_v ≡ e_v congruences that T_left and T_right are, solved for c_g against SY's e′, and the transports along un (Kα (i)).

One kernel fix came with it. `apply_step` (contraction) substituted only the removed end into the earlier steps' replacements. When an earlier replacement mentions the ≡-entry itself (m removed by X : t ≡ m, where t mentions e, before e is contracted), the contracted type kept e, and the head was refused with an argument mismatch. Both removed entries are now replaced. The corpus passes in all four modes with the fix. The fix only ever refused heads, never accepted wrong ones: the leftover variable is outside Θ₀, so the contracted head failed to check.

*Kα, concrete (2026-12-28, later).* Under W2, B_f at end 0 is v3 ; (w₀ ◃ |absk|⁻¹) ; XS(e_y(k₀), want, MVK(c_g; cy, cx)⁻¹ ; hp), where hp is the KCOMP of the forward chain's c_g halves (fwd0's ks leaves, end 0) followed by L1A(za). On vignette 38 (`KBCA_KA`), the split A of ksN has the same eight leaves as hp, and the first seven are the same terms. The eighth differs only in its argument: L1A(κ₀) in A against L1A(za) in hp, with κ₀ = za ; un⁻¹. So A is hp followed by the transport L1A(un⁻¹), up to move congruences. The plan from here:
1. L1A over a composite: L1A(ka ; kb) ≡ MVK(split)⁻¹ ; KCOMP(L1A(ka), L1A(kb)), and KCOMP associativity up to MVK of the move associators. Together: A ≡ MVK(P)⁻¹ ; KCOMP(hp, L1A(un⁻¹)).
2. XS of a KCOMP splits into the two XS's pasted.
3. The moves: KF gives kf_A ≡ e_y(lifts)⁻¹ and cy gives kf_hp ≡ e_y(k₀)⁻¹, so e_y(lifts)⁻¹ ≡ e_y(k₀)⁻¹ ; (un⁻¹ ▹ p_y). This is the leg's Lk J-term at h⃗₀ in move form; the same holds at x through KM.
4. On the β side: SY(lifts) ≡ SY(h⃗₀) ; RW(h⃗₀) by LKF and RWB; SY(h⃗₀) ≡ SOLVE(T_left ; B_f(0) ; T_right⁻¹) by RT and SOLVE's congruence; B_f(0) contains XS(hq) as above.
5. Kα (i) is what is left: RW(h⃗₀), T_left and T_right against XS(L1A(un⁻¹)) and the moves of 3. Both are transports along U(h⃗₀) = un, so it is a (unit) J-term over h⃗, with family [mv-side transport along U(h⃗)] ≡ [β-side RW(h⃗) with T's at h⃗], and the base at the lifts from (unit-β) and RWB, as in LKF.

*Kα steps 1 and 2 built (2026-12-28, later still).* On vignette 38 (`KBCA_KA`, W2): step 1, A ≡ MVK(P_A, Q_A) ; KCOMP(hp, L1A(un⁻¹)), by L1AC (L1A over a composite, with SP : (ka ; kb) ▹ p ≡ (ka ▹ p) ; (kb ▹ p)) and one regrouping head LV per leaf (from S : X ≡ MVK ; KCOMP(Y, c), KCOMP(a, X) ≡ MVK(PW, PW) ; KCOMP(KCOMP(a, Y), c), where X and Y are free variables that S and the leaves contract). Step 2 works in the move form XC(ks) : s₂ ; |kg⁻¹| ≡ |kf⁻¹| ; s of a move cell ks : mv(s; kf, kg) ≡ s₂, with its laws as local heads: X1 (XC under MVK, through AC : |G⁻¹| ≡ |G′⁻¹|), X3 (XC of a KCOMP: XC(k₂) ▹ |kg₁⁻¹| and |kf₂⁻¹| ◃ XC(k₁) between three coherences), XCC (congruence), and XSXC (the existing XS(e, kb, ks) ≡ XC(ks) ; (|e⁻¹⁻¹| ≡ |e|) ▹ s). So XC(A) is XC(hp) and XC(L1A(un⁻¹)) pasted, up to MVK of step 1's move ≡'s, and B_f(0) contains XC(MVK(cy, cx)⁻¹ ; hp).

What is left in Kα, read off these forms. Both sides contain XC(hp) once. Solving B_f(0) for it and substituting into XC(A) leaves, on the A side, XC(L1A(un⁻¹)) and the move ≡'s (P_A, Q_A, then KF and KM to e_y(lifts) and (e_x ▹ θ)⁻¹ ; as), and on the β side T_left, T_right (RT), RW(h⃗₀) (LKF) and cy, cx (W2). Everything else is the same β at the lifts, whiskered. So Kα (i) is an equation between two ways of moving e_y(k₀) to e_y(lifts) along un: KF ∘ (P_A) ∘ cy⁻¹ on one side, and the legs' Lk term J_y(h⃗₀) inside RW, with CE_y : e′_y ≡ e_y from RT, on the other (likewise at x). Both are built from the same atoms: KF comes from IKG and KGB, which use the legs' Lk (`ac_tlk`), and RW from J_y. Whether they agree structurally, or need a J-term over h⃗ (generalizing h⃗₀ and un = U(h⃗₀), with the base at the lifts from (unit-β)), is the next thing to find out. A 4-level equation between two ≡'s of ≡'s of maps is not a coherence in general, so it has to come out of their construction.

*OS steps 1 and 2 built; the Kα (i) atoms (2026-12-28, later still).* VS's XS part now reaches XC(A) and XC(B) on vignette 38 (`KBCA_OS`): XSXC, then X1I (XC under MVK⁻¹) for KSS's ESS and for MV2K's (KF, KG), then XCC along the split ksN ≡ VCMV(A, B), then X2 (XC of a VCMV: s₁′ ◃ XC(B) and XC(A) ▹ s₂ between three coherences). The probe also shows that KF's Lk half is exactly RW's J_y(h⃗₀) followed by L2_y: `ac_lk` is the (unit) term of `ac_lk_fam` at uniq's morphism, then `cone_l2`, the step from e′_y = h_y⁻¹ ; (det_y ; λ) to e_y that RT's T's are also made of. So after XC(hp) and βB(lifts) are factored out, Kα (i) has these atoms on both sides: un = U(h⃗₀), J_x(h⃗₀), J_y(h⃗₀), L2_x, L2_y, and coherences. On the A side: XC(L1A(un⁻¹)) (the interchange of un with π_g), and KF ⊖ cy, KM ⊖ cx (IKA/IKG are shared, KFB = KFB₀ plus LK = J_y ; L2_y). On the β side: RW(h⃗₀) (FL, |J_y|, |J_x|, N1 = |U| with υ_g, N2 = U with as) and T_left, T_right (L2's). Each atom can be a head variable with a free end: U : l₁ ≡ H contracts H, J_v : (U ▹ υ_v)⁻¹ ; β_v ≡ R_v contracts R_v (R_v standing for e′_v), L2_v : R_v ≡ E_v contracts E_v. So Kα (i) should close as a few heads over those variables, split where π_g and θ cannot meet in one head (as for RWB).

*Plan for OS.* Every step's ks (L1s, PA_s, SQE's K_s twice, the two MVINVs, and Ks of r′) runs between vertical composites, so each is ≡ (one generic head per step type) to VCMV(aᵢ, bᵢ), the mv of a composite split at a middle move: aᵢ carries the left factor (Λc ◃ π_g down to c_g: κ₀'s transport, Z, E at x₀, σ_f against N at x₀, reo, Kc, and κᵢ of c_g's arrow point) and bᵢ the right (Φ ▹ q down to m_x ▹ θ). A composition head turns the nest into VCMV(A, B). Ξ_Q is likewise VCMV-shaped at the middle 1-cell Λc ; q (β_c(g) on the left, anat and betaC at x ▹ θ on the right). OS then splits into Kα : A ≡ β_c(g)'s part (E at x₀ against uniq's B_f at the end-0 morphism, then LKF and RWB) and Kθ : B ≡ the anat + betaC-at-x part (kb's naturality along i against the leg chain at x, whiskered by θ). OT is the same at end 1.

*Progress on (a), 2026-12-28 later:* the forward chain is complete and collapsed on vignette 38's instance: ich(Φ, π_g) ≡ mv2(kf, kg, ks, kt; m_g), from L1, L2, E, SQE (twice: along E and along σ_f = mv(N, κ_y⁻¹, κ_x)), S12, CYLMV and MVI with κᵢ(R) (each turned around by MV2I or MVHI), folded by MV2C and collapsed by MV2MV2 and MVH2. What is left is the identification: kf : c_y ≡ l ; π_y with β_c(y)⁻¹, kg : c′_x ; θ ≡ l′ ; (π_x ; θ) with (β_{c′}(x) ▹ θ)⁻¹ ; assoc⁻¹, and ks, kt with the 3-cells built from β at g and the legs' betaC; then the solving step to path_B ≡ path_A. The pattern for each identification is `acl_yb`'s: one generic head whose context abstracts every non-coherence ≡ of the chain as a variable with a fresh variable end (κ(P), κ(M), arr_uniq0's ends, T's β, k′_y, Z, κ_ε through Lk/Ak), so that it contracts, and whose conclusion is the collected ≡ ≡ the target.

*Progress on (a), local (earlier):* `acbca.rs` has L1 (ich of a moved cell), L2 (ich(F(e), π) as the after-I square sqa(F ◃ π, e), moved by PA_s, PA_t), the ≡ E : σ ◃ π_g ≡ mv(σ_f, …) (associator, β at g for L in conj form with a unit law, whiskering by υ_m, Cut-β), and SQE (sqa along E). All four check on vignette 38's instance. Left: S12 to CYLMV, MVI and κᵢ(R) as ≡'s (`grpd2.rs` has them, used there only to carry Inv), an mv2 inversion and nest collapse, and then the identification, which is the long part: the collapsed moves (from κ_ε, Z, PA, ept(E), reo, κ(M), κ(R), K_s, K_t) must be shown ≡ to path_B and path_A's (β_c and β_{c′} at x, y and g, the legs' betaC). One constraint shapes it: π_g has the composite target π_x ; θ and so is never a head's variable, and neither is any cell whose ends are both composites (β at g, the legs' betaC), so the identification is a chain of small generic heads with abstract ends, not one head.

**Plan for (a), betaC at an arrow g : x → y.** The type is `betacl.rs`'s path_B ⇛ path_A, with the cone formers in place of the old ones; the result is coh_abs of an ≡ path_B ≡ path_A. With Φ := Λ(m) = mv(σ(1⃗, i), κ₀, κ₁), σ := L ∘ υ_m over T:

1. *Interchange at the generator.* ich(mv(x, k_a, k_b), π) ≡ mv-form of ich(x, π) (a generic head, as acl_wrmv one dimension up), and ich(plug(F, i), π) ≡ the evaluation at i of F ◃ π, for F over (W⃗, I) (a generic head: plug at i of a whiskered 2-cell is the interchange square).
2. *β of L at g.* υ_m ◃ (L ◃ π_g) ≡ υ_m ◃ â_g up to β^L at x and y, by ac_beta_arrow for L over T (step 1), whiskered by υ_m.
3. *Cut-β at i.* υ_m ◃ â_g ≡ σ_f moved (Cut-β, acut.rs), and the evaluation of σ_f at i is m_f moved: σ_f = M[–, i] with M from the arrow cell R at j = 1, whose κᵢ(R) gives r′ = mv2(Ks, Kt; m_f). This is D_f at i, the analogue of adf_df at the ends.
4. *The ends.* κ_ε ◃ π_g through Ak (acsig.rs), as Lk at the legs, which identifies the moved ≡'s with β_c(g), β_{c′}(g) and the legs' betaC (already built).
5. *Assembly.* One generic head over the ≡'s collected in 1–4 and m_g gives path_B ≡ path_A, as acl_fb does at a leg.

A shorter route to the same cell, tried first: path_B and path_A are what evaluating at the generator i does to the two sides of step 1's β at g for the cone M̂ := σ ; π⃗ over the apex (W⃗, I) (a list apex, so it needs (e)). Evaluation at i turns Λ_{M̂} into Φ (up to κ₀, κ₁ and η), β_{M̂}(x), β_{M̂}(y) into betaC at x and y (as built), M̂_g into m_g (step 3 above), and a composite or whisker into the interchange-laden composites of `betacl.rs` (ich, anat, brk, va), by generic heads that distribute evaluation at i over composites. So betaC(g) is the evaluation at i of β_{M̂}(g), moved by those heads. One constraint shapes both routes: an ≡ head's context must contract to a globular pasting context, so a directed variable with a composite end (π_g : π_y → π_x ; θ, c_g, m_g, an instance of `bcl_ich`) may occur in a head only if an ≡ of the head contracts it first (checked: a head over π_g alone is refused). So each step's head names those cells only through an ≡ that has them as a variable end: m_g through D_f at i, c_g and c′_g through β at g solved for them, m_x and m_y through betaC at legs solved for them, and ich(Φ, π_g) through step 1's lemma.

*Where the square at i comes from.* The kernel composes at most one cell in an mcomp, so the evaluation at i of a cell over (W⃗, I) is a term only for a cell in the gap before an I: `dcyl(x)` = x[i] (arrow.rs). The cell after I is derived (review R-1). The sheet's betaC at a cell entry is mv([φ, m] ; υ_r) ≡ m (§11, (lift→)), and [φ, m] ; υ_r has the type ∂(φ, r), which is the type of the globular interchanger ich(Φ, π_g). So the chain is:

- ich(Φ, π_g) ≡ mv-moved ich(σ(1⃗, i), π_g), with Φ = mv(σ(1⃗, i), κ₀, κ₁) (a generic head, as acl_wrmv);
- σ(1⃗, i) = υ_m(1⃗, i) ▹ L, so ich(σ(1⃗, i), π_g) ≡ ich(U_i, L ◃ π_g) up to associators, U_i := υ_m(1⃗, i) (a coherence);
- L ◃ π_g ≡ â_g up to β^L at x and y (step 1's β at g for L), and â_g = Cut(σ_f) moved;
- Cut(s) = mv(M_s(1, i), κ₀, κ₁) for a map M_s : (T, I ▸ Z), so ich(U_i, M_s(1, i)) is the square of N := M_s ∘ (υ_m, 1) at its two I's, which is dcyl(N(1⃗, i, –)) at the second I, since N(1⃗, i, –) is a cell before it (a generic head over υ, M_s and the two points);
- N ≡ A as in Cut-β (E), so dcyl(N(1⃗, i, –)) ≡ dcyl(A(1⃗, i, –)) moved; κᵢ(A) gives σ_f, and σ_f = M(1⃗, 1, i) with M := [P, Q, R] from (arrow) at j = 0, so its square at i is R(i), and κᵢ(R) gives r′ = mv2(K_s, K_t; m_g);
- the ≡'s collected are identified by Ak, Lk and the legs' betaC, and path_B ≡ path_A is the assembly (associators and `betacl.rs`'s bracketing heads).

Most of the square machinery exists in `grpd2.rs` (use₁ at level 2): `sqa`, the Gray cell x ⊗ e of a cell x in the last gap (after the I) with a cell e of that I, and S12, which identifies sqa at one I of M : (W⃗, J, K ▸ C), moved by `reo`, with `gcyl` (the cell before the other I) at the other. So the after-I square of υ_m ◃ â_g is sqa, and S12 turns it into the before-I square that κᵢ(R) evaluates. What is new: ich(plug(F, e), π) against sqa(F ◃ π, e) for a map F over (W⃗, I) and a 2-cell π out of its target, sqa across ≡'s and composites, and the assembly.

Progress on point 2 (local, not merged yet): `acsig.rs` builds σ_f : [c_y, c′_y, m_y] → θ ∘ [c_x, c′_x, m_x] from the old arrow component (the same derivation shape as `grpd2.rs`: P, Q, p′, q′, r′ := mv2(Ks, Kt; m_f), R by (arrow) at j = 1, M := [P, Q, R], σ_f := M[–, i], and its ends identified by (arrow)'s (unit) at j = 0 through the heads acs_ki, acs_mvcong, acs_mvcancel, acs_thz, acs_thi), and â_f : â_y → â_x ; θ as Cut(σ_f) moved along T's (unit) (`ac_tuniq`, `acs_tas`). All heads pass the rule.

## Status (slice 5, step 4)

Review of step 3: `notes/reviews/checker-mu-first-step3-check-2026-12-27.md` (no findings).

Cell entries are on the sheet when they run between points with fixed sources, such as the loop l : b → b of vignette 7 or a : s → t of the walking arrow. Three pieces are built, all from (nat), (unit) and coherence heads:

| Piece | Built as |
|---|---|
| `betaC(N; σ; W; l)` : (υ_l ▹ [σ]) ; β_v → β_u ; σ_l | (nat) of the lift at C′ := Nat⟨k⟩(υ_l) ≡ conj(k′_u, υ_l ▹ k_X, k′_v), with its base NatB_l, one head that writes a cell as conj(m(u)⁻¹, c ▹ 1, m(v)⁻¹), one from det_i's own C′, and a congruence of conj; then a head that turns X : conj(e, w, e′) ≡ m into w ; e′ ≡ e ; m |
| the cone's component at a cell entry | the same C′ for the morphism k, the points' cancellation k′_i ≡ r_i (one head), a head H6 that carries β at the points and betaC of σ, and a head that uses the user's d_l : (σ_l ▹ h) ; c_v → c_u ; τ_l with its ≡ and the point's D_u : abs(ce_u) ≡ c_u |
| `rw` inside a model with cell entries | the old `rec_cone` path (S75(e′), S75(e″)), now over either representation: its structure cells are the same, and the cone at the end is `mf_cone` |

A `Mu{…}` with such cell entries is a first structure by default, and model arguments of `rec`, `beta` and `betaC` close gaps to Δ's entry types as before (vignette 44). Vignette 77 checks β on cells, the cone at one and at two cell entries, between arbitrary models, `rw` at a cell entry and at a point under one, and four controls. Label reads over the corpus go from 270 to 265 (vignettes 7 and 21's D1 and S read none).

**What still reads the old initial-model formers** (after step 3):
- marked Δ: `^inv` operations and `^inv` cell entries (vignettes 6, 7's S¹, 10), and `grpd k` carriers (vignettes 16, 22); cell entries between unmarked points are built in step 4;
- operations whose source is a limit with arrows, a tensor, a cotensor or a colimit of X (vignettes 13's T2, 22, 24; the rest of review N-1), and multimap entries (vignette 25);
- `betaC`, `LamCU` and `betaCU` over an initial model (vignette 9).
BetaCL (32) and the Beta reads of vignettes 4 and 39–41 belong to limits with arrows (slice 2).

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

**Plan for that piece of slice 6 (not built).** Inv(Φ) for Φ := LamC(m⃗) with every m_v invertible is (S-conj) from |U|, where U := uniq(c⃗, [c⃗′], E⃗) : [c⃗] ≡ [c⃗′] and E_v := e_v(c⃗′) ; ε_v⁻¹, ε_v the ≡ of Inv(m_v). What is needed is Φ ≡ |U|, which is uniqueness of cells into a cone, the sheet's (unit→) at a discrete cone. Its proof has four steps:
1. **≡-uniqueness (EU).** Two ≡'s α, β : g ≡ f into the cone whose legs are ≡ are themselves ≡. This comes from Lemma W, w ≡ uniq(σ, k, e⃗(w)) for every w : [σ] ≡ k, by (ind) on w. Its base case needs uniq at the point e⃗(refl) of the space of morphisms, which is ≡ to the lift's cells only up to a path in a dependent fibre. So it needs dependent congruence of `Unit` in its cell arguments: (ind) on the first cell, then on the second, each with an explicit base, using the transport's (coh-β).
2. **Multimap η.** For c : (V, I ▸ L), Σ_c := [T; [A_v, c ; π_v]] ∘ υ_m ≡ c, by T's (unit) and the cone's uniq.
3. **(unit→).** For θ : f → f′, LamCU(f; f′; θ ▹ π⃗) ≡ θ. This is (arrow)'s (unit) at θ̂ := [f, f′, θ] with its legs, step 2, and EU for the κ's.
4. **Inv.** Φ ▹ π_v ≡ |U| ▹ π_v by betaC and the lemma Lk at U. Then (unit→) at both, and congruence of LamCU in its legs, which is (coh′) since the legs do not depend on one another.

The same (unit→) gives η_f ≡ LamCU(β⃗), the claim vignette 45 used to make syntactically (review of PR 4052).

*Progress on step 1.* The probe `project-files/scratch-checker/cone-unit-arrow-probe.ktt` checks the dependent congruence of `Unit`, the cells ex(w) of an ≡ w (one (ind) each), and Lemma W. So EU holds in the fibre form: α ≡ β whenever ex(α) and ex(β) are joined by a path in the fibre. What is left for step 3 is to compute ex at the κ's of `LamCU` and at the ≡ that steps 2 and (arrow) give. That needs a transport lemma for ex along an ≡ of the end, the cone's lemma Lk in the fibre form, and the legs of step 2's ≡, where T's (unit) enters. This is a long chase of the kind betaC needed, roughly twice its size. It is parked behind slice 5, which removes more reads.

The corpus passes in both modes (75's (T-lim) check fails under `KLIM_LEGACY`, as it should). Label reads over the corpus go from 437 to 386: `Beta` 144 → 118, grpd₁ at a former 44 → 27, `LamCU` 28 → 21, `LamC` 28 → 26 plus 14 "LamC (cone)". Vignette 45's old check that η_f is syntactically `LamCU` of the β cells is now a check that the two are parallel. The `Beta` reads left are over diagrams with arrows (slice 2); next are slices 2, 4, 5 and 6.

