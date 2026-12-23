# Check: `k-core-by-classifier.md` (PR 3613), the (∞,k)-core for k ≥ 2 without the `grpd_k` clause on last carriers (2026-12-23, ledger S122)

*Thread "Review the conservativity reduction proof", at the coordinator's request. Argument level. I read the whole note, with its §6 points, and checked its inputs for a hidden use of a k-core or of the clause.*

## Verdict

**The theorem holds, and nothing it uses needs a k-core or the clause for k ≥ 2.** There are five write-ins (C-1 to C-5), none of which changes a step. There are also two points on what "the clause can leave" covers (G-1, G-2).

| Point of §6 | Result |
|---|---|
| 1. Lemma P | holds. It is ΣW × I ≃ Q: the homs of a product are products of homs. The note's route through representables and descent is correct but longer than needed (C-5) |
| 2. Lemma G, I ⊗ Dᵏ | holds, once the order of the factors is fixed (C-1) |
| 3. Prop. 2 step 3, "only if" | holds. The identities 1_c lie in K_{cc} over the groupoid C, by property 2 at m applied to the identity section C → H over the diagonal. Restricting to a = c is a pullback along a point of a groupoid |

## The steps

- **Lemma F.** Cell(Z) over suc n is Core([D_{n+1}, Z]). Its V-points, for a groupoid V, are V ⊗ ΣD_n → Z, which is the same as V → C(Z)² together with V ⊗ D_n → R(Z). This uses two facts. V ⊗ – preserves the collapse pushouts. And a map from V ⊗ D_n into a groupoid factors through V, since |D_n| ≃ ⊤ (C-3). Then C(f) and the R-condition give Cell(f) invertible over 0 and over suc n, and (cells) applies. ✓
- **Lemma G.** (⇒) is restriction. ✓ For (⇐), C(σ) is the core of the restricted σ, because the ends of a V-family of cells land in C(T). ✓ For R(σ), the hom of I ⊗ ΣA from (0, x) to (1, y) is I ⊗ A, with ends A ; v and u ; A′. I checked this at A = ⊤ (the lax square) and A = I (the Gray cylinder of D²), and it is (tensor) at (D¹, Dᵏ), read off Steiner's polygraph Q_{1,k}. With that order, [I ⊗ Dʲ, R] = [Dʲ, [I, R]], and σ is the pair of the σ's of R(T) and of [I, R(T)]. ✓ (C-1, C-2)
- **Prop. 1.** Step 2 (monic, by Lemma F on T → T ×_Y T) and step 3 hold. In step 3 the map R(W) → H is not over a fixed pair (c, c′). It factors through K = T_m(H) by property 2 at m for the total object H, so nothing fibrewise is needed. ✓
- **§3.** Λ = (C → Y) ↓ Y is the cocartesian fibration of codomains. Its fibres H_c are directed, which is why B's homs are functor objects. ✓ λ(f) = f ∘ – is Theorem 2 of `directed-classifier.md` on homs. ✓
- **Prop. 2, step 1.** γ is a section of Core(P) → C. A section is monic iff the loops at its points in their fibre are contractible, and the note shows exactly that (C-4). ✓ (img) then applies, with its premise Inv(C → C ×_{Core P} C). ✓
- **Prop. 2, step 3.** "If" is the factorisation of composition K_{ac} × K_{cc′} → H_{ac′} through K_{ac′}, since its source is `grpd_m` as a limit. ✓

## No circle

- `directed-classifier.md` never mentions `grpd_k` or a k-core. Its Theorems 1 and 2 use (img), (cells), (prod) and the two descents.
- (img) and (cells) use Core and Cell = Core([D, –]), so they use only k = 1.
- Descent and Fib in the ℓ-form use Inv entries, which are properties, and no k-core.
- [I, R] is `grpd_m` when R is. That is use_m at a shape input in a gap, or (T-lim), not (T-hom), which is about Hom_C(a, b) (C-2). (T-hom) itself comes from (GRPD-intro) (`grpd-k-cotensor.md` §6), with no k-core.
- The wanted rows that the note cites, colimits and localisations of (∞,k)-categories, are users of the theorem, not inputs.

## Write-ins for `k-core-by-classifier.md`

- **C-1 (Lemma G).** Fix the order: an arrow between k-cells is a map W ⊗ I ⊗ Dᵏ → T. The hom formula is Hom_{I ⊗ ΣA}((0, x), (1, y)) ≃ I ⊗ A, by (tensor) at (D¹, Dᵏ). Then [I ⊗ Dᵐ, R] = [Dᵐ, [I, R]]. "The two factors in some order" should go, because the identification with [Dᵐ, [I, R]] needs this order.
- **C-2.** Replace "(T-hom)" by "use_m at a shape input in a gap (or (T-lim))".
- **C-3 (Lemma F).** Say why V × D_n can be read as V ⊗ D_n, and why maps V ⊗ D_n → groupoid factor through V. For a groupoid V, can : V ⊗ I → V × I is invertible (`signature-places.md` Theorem 1), and |D_n| ≃ ⊤.
- **C-4 (Prop. 2, step 1).** One sentence: a section is monic iff the loops at its points, in the fibre, are contractible.
- **C-5 (Lemma P).** Optional. The statement is ΣW × I ≃ Q, and it can be checked on homs directly, which are products of the homs of ΣW and of I.

## What "the clause can leave" covers

- **G-1, relative carriers.** The sheet also allows `grpd_k` on a *sort over B*, the vertical datum (`spec/kernel-summary.md` §6, *Abbreviations*). In a last signature this would be a vertical k-core of p : Y → B. The theorem is about the absolute T_k(Y). Either show that no last signature uses the relative datum for k ≥ 2, or run the same proof over B. In that version C and H are relative to B, the classifier is taken over the core of B, and the induction stays on k. I see no step that fails over a base, but I have not written it. Owner: the note's author. *(Answered in §4.1 of the note: no last signature uses the relative datum, and over a general base the last structure does not exist. The step that fails is composition, in "if" of Proposition 2.)*
- **G-2, k = 1.** The induction starts at T_1 = Core(Y), which is still ∀(e : X → Y, X `grpd_1`). That is the clause at k = 1. So the clause leaves the sheet entirely only together with `signature-places.md` §3 (Core without an exception, Theorem 1). With this note alone, it stays at k = 1.

## Which proof of S122 is better

The researcher's pasting lemma (`conjectures/answered/first-and-last-proofs-2026-12-23.md`) and this note answer different questions.
- **The pasting lemma** shows, in the reference model, that "q* is invertible" is the condition `grpd_{d+1}` and is closed under limits and colimits. So the clause is *sound* as an instance of one general condition X[q]. Its proof of the right adjoint ("take the space of objects and apply the previous core to each hom") is this note's construction, done semantically.
- **This note** shows that the k-core is *derivable* in the kernel. So the clause is not needed for its one known use (`signature-places.md` §4).

By standard 14, derivation wins: once G-1 and G-2 are settled, the clause should leave. The X[q] form is then needed only if some other signature wants a property carrier in a last signature. I know of none.

## Addendum: §4.1 and the corrected Lemma G (PR 3629)

**§4.1, the counterexample, holds.** B is the walking retract, with b ; b′ ≡ 1₀, and Y is the walking composable pair over it, with p f = b and p g = b′. The relative datum says that a cell of level ≥ 1 over an identity is invertible.
- (I, b) and (I, b′) have the datum, because the only non-identity arrow lies over b (or b′), which is neither an identity nor invertible. b is a split mono, not an equivalence.
- ⊤ has the datum, so the lifts of y to X are joined, and f̃ ; g̃ exists.
- f̃ ; g̃ lies over 1₀, so it is invertible in X, and so f ; g is invertible in Y. It is not. ✓

The suspended form for k ≥ 2 works the same way. D^{k−1} has no cells of level ≥ k, so it has the datum, and Dᵏ over b has it because its top cell lies over b. ✓ So the relative property is not closed under colimits, and **G-1 is closed: there is no relative theorem, and the relative datum on a last carrier would be unsound.** The case of a base B with `grpd_k` is right: there the two forms agree.

**The sheet allows the relative form in first signatures only** (`spec/kernel-summary.md` §6, *Abbreviations*: "`grpd_k` on a sort X over B, in a first Δ"). ✓ **It is sound there.** Over B, the relative property is closed under limits: a cell of lim Xᵢ over an identity has its components over identities, so they are invertible, and so is the cell. It is an Inv datum, so it is accessible. So the structures with it form a full subcategory that is closed under limits and accessible, and INIT's argument gives the initial object, as for the other Inv entries. It is pointwise in 𝒱^J, since Inv is. So the first rows of S.2 and S.3 cover it as they stand.

**The corrected Lemma G holds.** A W-point of [I ⊗ Dᵐ, R] is a multimap (W, I, Dᵐ ▸ R), so [I ⊗ Dᵐ, R] = [I, [Dᵐ, R]], and the map in question is [I, σ_R], which is invertible because σ_R is. So no closure of the datum under cotensors is needed. The author is right about my C-1: I wrote [Dᵐ, [I, R]], which has the factors in the other order. With these, C-1 and C-2 are settled.

**G-2 then closes as §4.1 says.** With the new Core (`signature-places.md` §3) and this theorem, the clause on last carriers is not needed for any k.
