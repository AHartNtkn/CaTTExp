# Check of `k-core-inputs.md` (PR 2367)

Independent check, 2026-12-22, by "Review the Rocq port". Argument level, by hand; no machine check. Ledger S90; coverage gap G10.

**Verdict: CORRECT WITH FIXES.** All eight statements hold as stated, and they cover every use in `k-core-theorem.md`. The fixes are one swapped pair of names (F1), one mark that needs a short extra argument (F2), and three omitted sentences (F3–F5). None changes a statement.

## 1. Theorem 7

**Step 1 (A × I as a pushout).** Right, with F2.
- *Higher cells of A need no separate cell.* `inv` for a cell with parameter P = [I, A] includes the naturality cells at arrows of P. The arrow of P given by a 2-cell α of A yields the mixed cell α ⊗ I. The higher ones follow in the same way.
- P ⊗ σ is monic but not full at the level of functor objects. This is enough: the text only uses "a cell factors iff it is `inv`, uniquely", read for families W ⊗ P ⊗ D².

> **F2.** "t ∘ n is `inv` iff t has mix(A | I)" needs one more line. (MIX-intro) asks for its square at a generic a : (X, I ▸ A) **and** a generic b : (I, Y ▸ I). n is the case b = 1. *Repair.* The object of arrows of I is [2], the pushout of two intervals (0 → m → 1), and m is the identity arrow. Over a point of [2] the square is an identity, or t ∘ n. Over each interval, b is a connection I ⊗ I → I. The cell u ⊗ b then has a degenerate top cell, so the family is a pasting of t ∘ n and coherences, and it is `inv`. (LIFT-inv) for the pushout joins the two. This is a finite computation with free shapes.

**Step 2 (one edge), the step the author flagged.** The argument is right.
- *Direction of the 2-cell* (F1). In A ⊗ I the generating square at u : a → a′ runs from (a ⊗ e ; u ⊗ 1) to (u ⊗ 0 ; a′ ⊗ e). Only this direction can occur: Ê exists for every f over A, preserving or not, and for such f only the comparison tr_u ∘ f ⇒ f ∘ tr_u exists.

> **F1.** So α goes from the path with transport tr_u(E₁) ∘ u₀*f to the path with transport u₁*f ∘ tr_u(E₀). In the note g and g′ are the other way round. With g and g′ exchanged, κ_α : γ(α)_! ∘ E_g ⇒ E_{g′} is a cell tr_u(E₁) ∘ u₀*f ⇒ u₁*f ∘ tr_u(E₀), which is the filler of (tr-map) with its own direction. The sentence "It runs from the lift through u₁*f ∘ tr_u(E₀) to the 2-cell f ▹ λ_u after λ" has to be reversed too.

- *κ_α is that filler.* The naturality cell of λ at λ_u lies over α, and by (tr-mark) it is distinguished. The hom fibrations are cartesian, so it is the lift of α with the given target λ ∘ λ_u. Its source is f(λ_u) ∘ λ, which is the distinguished lift over g followed by a vertical cell. That vertical cell is the comparison of f(λ_u) with the lift of u at f e. ✓
- *`inv` as a cell between maps.* (tr-cc) needs f ▹ λ_u distinguished as a family, so its naturality cells too. This is where preservation at every level is used. ✓
- *The extension to α marked.* θ is `inv`, so DESC₁ applies at the partial marking, and (P ⊗ σ)*E″ ≃ E′. ✓

> **F3.** Steps 3 and 6 compare maps over A × I with maps over A ⊗ I. Add: for maps that preserve, restriction along P ⊗ σ loses nothing. The cells θ of Desc for {α} marked and for nothing marked satisfy the same condition, because a cocartesian θ has an `inv` component at α already in the unmarked case. So a preserving map over A × I is a preserving map over A ⊗ I. (`dj-over-l.md` §15.2, item 4.)

**Steps 3 and 4.** ✓

**Step 5 (localisation).** ✓ The cancellation the author flagged is right. b ∘ ℓ(z, v) is distinguished, being isomorphic to a composite of distinguished arrows. Let κ be the comparison from the lift of (1, e) at v_! z to b. Then κ is also the comparison between two distinguished lifts of one arrow at z, so it is `inv` by (tr-cc). This works for families, as (LOC-fib) asks. All premises of (LOC-fib) in spec §9.2 are met: w lands in the marked cotensor, it is vertical, and it is stable.

**Step 6 (universal property).** ✓ with one sentence.

> **F4.** For uniqueness one starts from a preserving map h : L → F over A and applies DESC₂ to M → F × ⟦Γ⟧. That map must be shown preserving over A × ⟦Γ⟧. It is: a distinguished cell of M over A × ⟦Γ⟧ is, up to an `inv` cell, a distinguished cell of some E_x whiskered with arrows w. h keeps the first, and h w is `inv`.

**Step 7.** ✓ Over ⊤ every map is preserving, so L and the pseudo colimit represent the same thing.

## 2. Lemma 1: from the comma of a family to the comma of a map

Right. I checked the points where the family case does not decide the map case.
- *Direction.* A cell of F ↓ G is (a, v, φ : Gv ∘ u ⇒ u′ ∘ Fa). So Hom ≅ H ↓ H′ in this order, with H from the D-part. The projection to Hom_D(d, d′) is the one to the first input, which is the `cart` template. One level up, the boundary of D² ⊗ I gives H′(β) ∘ φ ⇒ φ′ ∘ H(α), the same pattern. So the recursion closes with the right variance.
- *The P-part.* ε^♮ at (a, v, φ) is (a, 1, φ), so distinguished means a and φ `inv`. For a family there is no a, which is what the older certificate leaves out.
- *(CF-wh).* ✓
- *The map with θ.* The naturality cell of θ : F′π ⇒ bF at a is bFa ∘ θ_p ⇒ θ_{p′} ∘ F′πa, which is the direction needed, and it is `inv` when a is. On homs it becomes a map of commas with a lax cell on the *second* input. That is the dual case, so the statement for `cart` has to be read with θ : bG ⇒ G′δ. It is covered by "the cart templates are the total duals". One clause saying so would help.

## 3. (LOC-fib) as a colimit among fibrations, computed at points: is it enough?

**Yes, at every use.** I went through all colimits in `k-core-theorem.md`.

| Place | What is used | Covered by |
|---|---|---|
| Lemma 2, item 3 (Cyl) | M_g over A × I, its ends, the map to Λ_A, homs between points over 0 | Theorem 7.1, step 6 before localising |
| item 5, L | localisation of Č at 𝒲, in Fib(A) | (LOC-fib) itself; F5 |
| item 5, K_A = Q(L, τ) | colimit in Fib(A), map to Λ_A, restriction to a point | 7.2, 7.3; τ is preserving by the functoriality clause |
| item 7 | the fibre L_a and T3 there | base change, 7.4 |
| item 8 | K_C → K_A\|_C | 7.3 |
| Prop. 1, step 1 (K) | DESC₀, all marked | no colimit in Fib |
| Lemma 3 (A, X, T) | pseudo colimits of objects, over ⊤ | absolute; T2 uses only their fibres over groupoids |
| §4, step 1, D̄ = Q(D, σ) | fibration over X, its fibres, i*D̄ ≃ D̄, the map to q x ↓ T | 7.2–7.4. T3 is applied in Fib(X) to σ : D_n → (i*D)_n and the inclusion (i*D)_n = D_{n+1} ⊂ D, both preserving |
| §4, step 1, D^T | DESC₀, all marked | no colimit in Fib |
| §4, step 2 | Q(H, σ) at points y | 7.4 |

No step uses the total object of one of these as a pseudo colimit. The infinite sum ∐_n D_n causes no trouble, since the *graph* is finite.

> **F5.** The note checks that 𝒲 is product-indexed. (LOC-fib) also asks that it be vertical and stable. Both hold. The arrows have constant λ and N, and constant A-part. They are stable by the cancellation of step 5, applied in ℕ\Cyl, and the condition "the target is in Č" is stable because Č's marks are. Say so.

## 4. The other lemmas

- *Improvement (I)*: ✓ ε changes by an `inv` cell, so distinguished cells do not change.
- *Lemma 2*: ✓ Both collapses of I ⊗ Dᵐ and Dᵐ ⊗ I give W ⊗ Dᵏ with ends s, s′, so the fibre is C_m(Hom). E is a comma for S → N; the case m = 1 is right.
- *Lemma 3*: ✓ I recomputed both comparisons. r_F α_f ∘ η_F f ≅ f η by τ_r for F, and f ε_E ∘ α_f r_E ≅ ε_F f by naturality of ε_F and τ_r for E.
- *Lemma 4*: ✓ r_q ε_q is `inv` by τ_r and η_q, so the source part of ε_q is `inv`. That is what the base change along E → X needs.
- *Lemma 5*: ✓ The hypothesis at level 1 is enough, since the inclusion is `inv` on homs. (FULL's clause at points gives the map on (E′ ↓ S)^♮.)
- *Lemma 6*: ✓
- *Lemma 8*: ✓ For L_i R_i ≅ R_i L_i the two cells over T are the same pasting (γ at g i, the cell of g at i, then γ). So no interchange is involved.

## 5. The repaired steps of `k-core-theorem.md`

The coverage table (G10) also asks for a second look at the steps repaired by K1–K3. I read them while checking the uses: item 4 (the marks and the meet), item 6 (least index on Core(Č_a)², empty hom over 1 → 0), item 7, (Det) through (G-abs), and the lemma in T1. They are right.

## 6. Owners

F1–F5: "Check the strict inner interchange proof" (author).
