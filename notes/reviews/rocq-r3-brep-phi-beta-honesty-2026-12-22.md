# Honesty review: R3, β at a general cone target (Rocq)

Date: 2026-12-22. Scope: `git diff 77c2bd42 r3-beta -- rocq` (commits 89451aac and 2a7fe4c6; the merge of the cylinder branch is excluded). That diff is `rocq/Kernel/BrepPhi.v` (head `g_beta`, the template, `phi_rule` case), `BrepPhiNatural.v` (β case of `phi_natural` and its lemmas) and `BrepPhiExamples.v` (β examples). I compared it against spec 09 §9.3 (BREP-β, line 396, and the mark paragraph, line 456), spec 05 §5.4, `Kernel/Brep.v`'s `b_beta`, `Naturality/Cylinder.v` (`cyl_ctx`, the ends), `Naturality/DimOne.v` (`k1`) and `Kernel/Cones.v`. I read it in the context of the earlier review `rocq-r3-brep-phi-honesty-2026-12-22.md`.

**Verdict: PASS WITH FIXES.** I found no axiom, no unsound rule and no claim that goes beyond the code. The β result is the component of a cell of cones from π ∘ Λc to c, with Θ and the apex fixed, at the generic instance over D = instantiate P q v E. The fixes are: the ledger is out of date, two examples are weaker than their comments say, and the Δ-nonempty case has no example.

## 1. Build and assumptions

- The whole project builds with `make -j3 -f Makefile.rocq` and no errors.
- The diffed files have no `Admitted`, `admit`, `Axiom` or `Parameter`, and neither do `Cylinder.v`, `DimOne.v` or `Cones.v`.
- In a scratch file outside the repository, `Print Assumptions phi_natural` and `Print Assumptions phi_results_typed` each print *Closed under the global context*.
- `phi_results_typed` (`BrepPhiTyped.v:29`) did not need to change. β is a `plain_rule` (`BrepPhi.v:272`), so `phi_plain` covers it, and `result_typed` is read off the appended premise `has_ty D ds result`.

## 2. The rule against BREP-β

`BrepPhi.v:258-277`. The parameters are p = len P and the arity is D = instantiate P q v E with marks `ns ++ shift_marks p q ms`. These are exactly `b_beta`'s parameters, arity and marks (`Brep.v:183-192`), so the head is β at the generic model `model P q v E`, and an instance σ is a substitution of D. The premises are:
- `has_ctx P ns`;
- `has_tm P ns L (W → U)`, where L = Λ at the **same index** ix (`:266`) and U = ∀[v];
- `has_ctx (beta_ext …) ds`, that is, D followed by one cell per component;
- from `plain_rule`, that the result is well formed.

The result is `t_cell j [args βs]`, the j-th cell type with the earlier β heads substituted. This is the pattern for results with several parts, one head per component.

**Ends.** `beta_cyl` (`:142-143`) is `cyl_ctx k1 (Cone(Θ)) (sel_cone n)`. `sel_cone n = false^(n+1) ++ true^n` (`:141`), so Θ's n variables and the apex are fixed and the n components are selected. By `cyl_ctx` (`Cylinder.v:139-149`), component t then takes levels n+1+3t (minus), n+2+3t (plus) and n+3+3t (cell), and `t_cell` reads level n+3+3t (`:192`). `t_cyl_sub` (`:186-189`) maps the fixed levels to template variables 0..n (θ', W) and each component to `[t_minus t; c_t; cell_t]`. So the minus end is `t_minus` and the plus end is template variable 2n+3+t, which `beta_args` (`:198-199`) fills with `sub_terms c`. The cell type t↑ : a_t → b_t has the direction minus → plus (`Cylinder.v:84-123`), as spec BREP-β requires: π_σ ∘ Λc ≅ c.

**Can a mismatched c get through?** No. The plus end is literally the index's c. L is Λ at the same ix, so its `has_tm` premise runs Λ's own rule, whose premise `has_sub D … c F` (`:253`) makes c a cone over W. `beta_ext` checks it again: each cell type `arr T a b` requires b : T at the plus copy. There is no second cone that could disagree with the first. In scratch tests, the β heads are not typed for any of these:
- components swapped at the product, with fuel 40 and with fuel 200;
- a non-cone 2-cell α : g ⇒ g at the arrow limit;
- a wrong cone cell `id_W` in the Δ-nonempty case below; its Λ is also not typed.

**Template comments.** I checked the level layout of the comment at `:156-160` against `t_legty`, `t_minus`, `t_cyl_sub`, `beta_args` and `beta_ext_from`:
- 0..n−1 are θ', n is W, n+1 is U, n+2 is L, n+3+t is π_t, 2n+3+t is c_t and 3n+3+t is cell t.
- `beta_ext_from` (`:202-209`) puts cell t' at level len D₀ + t'.
- "The template has no former" is the computed check `t_pure` (`:194`). It covers `t_minus` too, because `t_minus` enters only through `t_cell`. `u_t_cell` uses it in `phi_natural` (`BrepPhiNatural.v:132-142`).

**The minus end's arrow components.** In `assoc_ty` (`:152-158`) the source is g1 ∗ (g2 ∗ g3) and the target is (g1 ∗ g2) ∗ g3, as its comment says. At an arrow t : x → y of Θ (`:176-181`), `a1 = L ∗₀ π_t : L∗π_y ⇒ L∗(π_x ∗ θ't)`. `a2` is assoc at (W, U, L, θ'x, π_x, θ'y, θ't), and `a1 ∗₁ a2 : L∗π_y ⇒ (L∗π_x) ∗ θ't`. That is the cone component shape p_y ⇒ p_x ∗₀ f (Cones.v, `arrow_cone_cell`). So the comment "(L ∗₀ π_t) ∗₁ assoc" is right.

**Inferred types.** I printed the inferred types in a scratch file and decoded the coherences:
- `pβ 0 : (W→A) | L ∗₀ π_A ⇒ f`, and `pβ 1 : L ∗₀ π_B ⇒ g`. The minus end of `pβ 0` agrees exactly with `whisker 0 0 (W→U) Λc (U→A) π_A` (`checks … = true`).
- `aβ 2` is a 3-cell between 2-cells of type L∗π_B ⇒ f ∗ h.
  - Minus end: `((L ∗₀ π_h) ∗₁ assoc) ∗₁ (β₀ ∗₀ h)↑`, where `k1`'s cylinder of the whisker has β₀ inside, with unitors.
  - Plus end: `β₁ ∗₁ α`.
  - So the cell has the naturality form p_t⁻ ∗₁ (cell_x ∗₀ h) ⇛ cell_y ∗₁ p_t⁺, with p_t⁻ the precomposite component and p_t⁺ = α, the given cone's component.
- **Δ nonempty (D ≠ P), scratch only.** The setup is P = (A, W, f : W→A), E = (A, X, z : A→X), q = 1, Θ the arrow, θ = (A, X, z) and c = (f, f∗z, id_{f∗z}), so D = (A, W, f, X, z).
  - Λ is typed over P, and β₀, β₁, β₂ are all typed over D.
  - The legs sit at the model (A, X, z), and the plus end of β₂ is β₁ ∗₁ id_{f∗z}.
  - So the generic instance at instantiate P q v E works.
  - The examples' helper `beta_` (`BrepPhiExamples.v:192-195`) applies β to `id_sub_n (len P)`. That is right only when D = P, which holds in all committed uses, but it would mislead a later example with D ≠ P.

**The `inv` verdict.** Spec §9.3, line 456, says: "BREP's comparison cells β, η and cone come with their inverses as formers, and are `inv` by BREP's mark clause". BREP-β (line 396) is "an invertible cell". Each head here is one component of that invertible cell of cones, and a component of an invertible cell of cones is invertible. The spec states the converse explicitly ("a cell of cones is invertible when all its components are"), and this direction is standard. It also matches `b_beta`'s `inv_verdict` (`Brep.v:192`). Justified.

**The low_dim restriction.**
- `low_dim` (`:137-139`) admits only entries ⋆ and `arr ⋆ (var _) (var _)`, so Θ has dimension ≤ 1 and no composite boundaries.
- It is stated at `:30-32` ("β … is here for Θ of dimension at most 1 … Not here yet: β for higher Θ") and at `:129-136`.
- Nothing in the code claims more. The ledger, however, was not updated (F1).

**Restrictions inherited from ∀, legs and Λ, unchanged:**
- Θ's marks are ignored in the pattern (`:258`);
- a filler list in the index is accepted even though it is unused at low_dim Θ, so the index is not canonical (a junk `fs` is accepted). This is the same kind of non-canonicity as the earlier review's F7, and it is harmless.

## 3. phi_natural

The β case (`BrepPhiNatural.v:227-245`) is a real proof. It goes through `u_t_cell` (purity of the template), `u_beta_args`, `u_beta_ext`, `u_formers_at` and `u_legs_at`, with no new hypothesis beyond the section's `separate` and `bodies`. The statement of `phi_natural` (`:178`) is unchanged, and the β case is closed.

## 4. Examples and controls (BrepPhiExamples.v:191-222)

Each example against its claim:

| Example | What it checks | Assessment |
|---|---|---|
| `product_beta_typed` | `pβ 0` and `pβ 1` are typed | genuine |
| `product_beta_0` | only the target of the inferred type, `arr _ _ (var 3)` | weaker than its comment `β_0 : L ∗₀ π_A ⇒ f` (`:198`), which names the minus end too; I checked the full type in scratch and it is right (F2) |
| `product_no_beta_2` | no β at j = n | genuine, but trivial: `phi_rule` returns `None` on `Nat.ltb j n` |
| `arrow_lam_typed`, `arrow_beta_typed` | typedness only | nothing pins the ends of `aβ 2`; I decoded them by hand (§2) and they are right (F2) |
| `swapped_no_beta` | `typed … = false` | a genuine control, and still false at fuel 200; it is a lookup failure, not a soundness refutation, which is acceptable given R1's complete checker |
| `cell_not_low` | the boolean `low_dim cellΘ = false` | true as stated ("β is stated for Θ of dimension at most 1 only"), but it tests the function, not that the β head is refused at a 2-cell Θ |

No example has D ≠ P (F3).

## Fixes

- **F1 (ledger).** `notes/open-issues.md` S86 (line 178) and `notes/archive/port-scope.md` R3 (line 35) still list β as "Next"/open. `BrepPhi.v:136` refers to "ledger S86" for the open higher-Θ case, but S86 does not mention it. Record in both: "β (BREP-β) at a general Φ for Θ of dimension ≤ 1, as the cylinder of the cone context (`k1`), `inv`, with `natural` and `result_typed` extended; β for higher Θ open."
- **F2 (examples state their types).**
  - Replace `product_beta_0` (`BrepPhiExamples.v:202`) by a full check, which I verified holds (`= true`): `checks [] PW (pβ 0) (arr (obs 2 0) (whisker 0 0 (arr star (var 2) prodU) Lp (arr star prodU (var 0)) fstl) (var 3))`, with `Lp` the pairing Λ and `prodU`, `fstl` the product and its first leg at (var 0, var 1).
  - Add a check for `aβ 2` that its plus end is `β₁ ∗₁ α` and its minus end begins with `(L ∗₀ π_h) ∗₁ assoc`, for example by matching the outer composite and comparing the inner pieces with `eqb_tm`.
- **F3 (Δ nonempty).**
  - Generalise `beta_` (`:192-195`) to apply β at `id_sub_n (len (instantiate P q v E))`, or note that it assumes D = P.
  - Add the D ≠ P example from §2, which I tested in scratch: P = (A, W, f), E = `AXa`, q = 1, θ = (A, X, z), c = (f, f∗z, id_{f∗z}), typed over D = (A, W, f, X, z) for j = 0, 1, 2. Add the control with c₂ := id_W refused.
- **F4 (minor, controls).**
  - Add a refusal of β at the arrow limit with a non-cone cell, for example α : g ⇒ g, which is untyped in scratch.
  - Optionally, show that β at `cellΘ` with otherwise valid data is refused, rather than only `low_dim cellΘ = false`.

## Fixes applied (by the author, 2026-12-22)

- F1: S86 and the R3 row now record β for Θ of dimension ≤ 1, `inv`, with `natural` and `result_typed`; higher Θ open.
- F2: `product_beta_0` checks the full type (minus end L ∗₀ π_A, plus end f); `arrow_beta_plus` checks that β_2's plus end is β_1 ∗₁ α. The minus end of β_2 is not pinned by an example.
- F3: `beta_` applies β to the identity of D = instantiate P q v E; `delta_beta_typed` is the Δ-nonempty case.
- F4: `arrow_bad_cone` (α : g ⇒ g refused for Λ and β). The other F4 points are left as noted.
