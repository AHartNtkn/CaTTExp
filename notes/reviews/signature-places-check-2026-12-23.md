# Check of `signature-places.md` §§2–3 (S122): the table of places, the base by "over", and Core by X ⊗ I

*2026-12-23, by "Prove the whole kernel sound", at the coordinator's request. Independent reading against `spec/kernel-summary.md` §§4, 6, 7 and 11 as on main, and against the lemma of `reviews/linear-signatures-and-groupoid-clause-check-2026-12-23.md` §2. Argument level.*

## Verdict

**The note holds.** Theorem 1 is correct and not circular. The table admits nothing unsound. `trunc n` is refused in every disguise, by a theorem rather than by a syntactic check. (nat) refuses B\A exactly as now. Without the displayed base, the false case (X, z : ⊤ → X, p : X → A) does not come back. There are five precisions for Theorem 1 and one for §2. None of them changes a statement.

| Point pressed | Verdict |
|---|---|
| Theorem 1, steps 3 to 5 | **holds**, with precisions T-1 to T-5 (§1) |
| "No circle" | **holds** (§1.2). The one use of "groupoid" is the *definition*, applied to ⊤ (X → ⊤ is a fibration). It does not use Core, the clause, (img) or (cells) |
| Does every admitted signature have its first or last structure? | **yes** (§2). The last side of the table is the present sheet's last side without the clause. The first side is a subset of the present one, by transposition |
| `trunc n` in any disguise | **refused by a theorem** (§2.2). Every property that a last signature can state is closed under colimits computed on carriers, and no `trunc n` is |
| Can more "invertible map out of a colimit expression" entries come in through the same clause? | **yes, and they are all sound** (§2.3). Such an entry is X ⊗ φ or X.φ for a fixed φ, and both of its ends preserve colimits |
| (nat) refuses B\A | **yes** (§3). The condition is the sheet's present one, word for word in content |
| The false case without the displayed base | **not back** (§4). Precision B-1 |

## 1. Theorem 1, ⇐

### 1.1 The steps

- **Step 1.** The note says "k ∘ can ≡ 1". What is needed is the retraction k′, with can ; k′ ≡ 1 on X ⊗ I. That gives □ ≡ (can ▹ □) ▹ k′ up to the unitors, and so □ is invertible. With both k and k′ given, can is invertible, so this is only wording. (T-1)

  "The image of □ in X × I is invertible" needs two facts that the note should cite:
  - a cell into a product is invertible if its components are (arrows into a limit, derived from (tensor));
  - the components are the images of the interchange cell under X ⊗ I → X ⊗ ⊤ ≅ X and X ⊗ I → ⊤ ⊗ I ≅ I. By (tensor) at the shapes, ⟦D¹⟧ ⊗ ⟦D¹⟧ → ⟦D¹⟧ ⊗ ⟦D⁰⟧ is a map of shapes, and it sends the square to an identity cell, a coherence of type ≡.

  (T-2)
- **Step 2.** Every input of (effective) at → is there:
  - E₀ = X → X is the identity, and it is a fibration (`fibrations-by-lifts.md` §3);
  - E₁ = X × X → X is the base change of X → ⊤ (same §3; (base-change));
  - h is the diagonal, and it lies over X.

  D = (X ⊗ I) ×_X E₀ is X ⊗ I itself, so the leg is the section M. ✓
- **Step 3.** "Every arrow of E₀ is a lift of itself, so a lift in G" needs two facts:
  - E₀ ≅ ι₀*G, by the end clause of (effective), and an invertible map over the base preserves lifts, since lifts are given by Inv(P);
  - ι₀*G → G is a map of fibrations over ι₀, by (base-change), so it sends lifts to lifts.

  Both hold. The same facts give the claim for (a, 1) in E₁. M(c_x) and M(c_y) are lifts by `descent-one-rule.md` §2. ✓ (T-3)
- **Step 4.** λ₁ and λ₂ lie over two arrows that are joined by the invertible □, not over one arrow. So first move λ₁ along □⁻¹. A lift moved along an invertible cell of the base is a lift, since the entries of P move with it. Then (tr-cc) applies. i₁(1, a) is the comparison, by the uniqueness clause of (tr-lift). The orientation of □ does not matter, because □ is invertible. The ends check:
  - λ₂ ends at (y, x);
  - λ₁ and M(ι₁ a) = i₁(a, a) end at (y, y);
  - (1, a) : (y, x) → (y, y) lies over 1_y under the first projection.

  ✓ (T-4)
- **Step 5.** i₁(1, a) is invertible in G. The map ⟨i₁, p₁, β₁⟩ : E₁ → ι₁*G is invertible, and a cell into ι₁*G is invertible if its components are. So (1, a) is invertible in E₁ = X × X, and so is a. ✓

### 1.2 The parameter, and why it matters (T-5)

The note leaves V := [I, X] out. That is fine only if every fact used is applied at maps out of V, and they are: (effective), lifts, (base-change), (tr-lift) and (tr-cc) are all stated for maps out of any W. **It has to be done that way.** Invertibility of a at points would only show that the arrows of X are invertible. In (∞,ω) that is not "groupoid": a non-invertible 2-cell between invertible arrows is allowed. Inv(ev₁) is invertibility of a as a lax cell between maps V → X. By §4 of the sheet ((eqv)), it includes the naturality cells of every dimension. Those are exactly what makes the higher cells of X invertible, since an arrow of V is a square of X. The proof at V gives this, because step 5 then concludes Inv for a cell of maps out of V. The note should say "at V" in steps 1 to 5.

### 1.3 No circle

Step 2 to step 5 use:
- (effective) at → and its end clause;
- Fib, (base-change), (tr-lift) and (tr-cc), which come from §7 and the telescope terms of §11;
- `descent-one-rule.md` §2, which uses no groupoid;
- (tensor), and arrows into a limit;
- (eqv).

I searched `descent-one-rule.md`, `fibrations-by-lifts.md`, `fibrations-from-cells.md`, `fib-two-forms-agree.md` and `descent-from-algebras.md`. **One mention of groupoids is used:** "every A → ⊤ is a fibration" is derived in `fibrations-by-lifts.md` §3 from the `grpd_1` datum of ⊤. That datum is given by (unit) for the empty signature and by (shape). It is the *definition* of a groupoid, applied to ⊤. It is not Core, and not the clause on last carriers. So there is no circle. The note's sentence "no use … of a groupoid" should say "no use of Core or of the clause; the groupoid ⊤ enters by definition".

The ⇒ direction (Theorem C′ of `groupoid-on-the-left.md` at W := I) needs no (C1′), no descent and no Core. ✓

The corollary holds. In every model of the remaining rules, the new Core(Y) is the old one, because Theorem 1 is derived.

## 2. Soundness of the table

### 2.1 Existence

- **Last.** The table's last side ("one carrier, the rest fixed", targets open) is the present sheet's last clause: exactly one linear source, the others over Γ, targets covariant. The `grpd_k` clause is removed from it. The extension Y.N is the present linear N ×_P X. So existence is the present argument: the lemma of `linear-signatures-and-groupoid-clause-check-2026-12-23.md` §2.
  - Each source preserves colimits. For the Gray tensor that is because C is biclosed. For N ×_P – it is base change along a fibration, which is exponentiable (Gepner–Heine, Theorem 1.8.11; the dual for the cartesian variance).
  - Targets only need to act on maps.
  - So structures are closed under colimits computed on carriers, and the last structure exists in presentable models.

  The new Core (sources X, X × I = X.N with N = I over ⊤, and (X, I)) is an instance. **§1.3 has to keep "N → P a fibration".** Base change along an arbitrary map does not preserve colimits in C, so that word is what makes the extension sound.
- **First.** "Ends in a carrier" is a subset of the present "target `lim`", by the transposition of §1.2. The coinductive `lim` targets are lost, and the note says so. A subset of a sound class is sound.
- **Models other than C.** The rows of `kernel-soundness.md` for (form) and (lift) at last signatures already cover this class, by the same lemma. The separate row for the clause goes once the sheet adopts §3. The rows for Core become rows for an ordinary last structure, together with Theorem 1, which is derived. I own that edit, and will make it when the sheet changes.

### 2.2 `trunc n` in any disguise

The pressing question was whether some other way of writing `trunc n` could pass the syntax check. The answer does not depend on the syntax.

Let Δ be any last signature that the table admits, and Π the class of objects that carry a Δ-structure in which the other carriers are fixed. By 2.1, Δ-structures are closed under colimits computed on the carrier. If the structure is a property (unique up to ≡), Π is closed under colimits. `trunc n` is not closed under colimits for any n ≥ −2:
- ⊤ ⊔ ⊤ is not contractible;
- S^{n+1} = ⊤ ⊔_{S^n} ⊤ is not n-truncated.

So no admitted last signature states `trunc n`, in any form. The present sheet's remark about `trunc −2` becomes a corollary, and needs no sentence of its own.

### 2.3 More invertibility entries

Through the same clause one can write "φ_X : F(X) → G(X) is invertible" (inverse data k, k′ and two cells of type ≡) **exactly when both F and G are admitted sources**: X ⊗ K⃗ with fixed K⃗ on either side, or X.N. Examples that pass:
- X ⊗ ∂I → X is invertible. It holds only for the initial object.
- X ⊗ K → X ⊗ K′ is invertible for a fixed K → K′.
- X × S¹ → X is invertible.

All of these are closed under colimits, because both ends preserve colimits. So they are sound, and every one is an instance of 2.2. Nothing that fails closure can enter: a map into X with its inverse out of [K, X], C_kX or P_{n+2}(X) needs a source that the table refuses. This is the precise form of the condition "allowed only where objects with it are closed under colimits". **The table enforces it.**

### 2.4 Text that has to follow

- "Arrows into a limit" (sheet §11, line "Let Δ … be a cone without a `grpd_k` datum") still names the datum. Core is not a cone, so the clause applies to it no more than before. The words "without a `grpd_k` datum" stay only while k ≥ 2 keeps the clause (§4 of the note).
- The relative `grpd_k` over B (sheet §6, sorts) appears on the sheet only in first signatures (`⋆^{≤n}`). There its entries end in the carrier, so the table admits it. I found no last signature with a relative datum. If one is needed, §3 has no relative form yet: X ⊗ I → (X × I) ×_{B × I} (B ⊗ I) is not a base change along a fibration.

## 3. (nat) and B\A

The table's (nat) condition, "C is a last entry without its carrier", gives:
- sources over Γ;
- a covariant target;
- at every depth, a carrier only in the sources of a first Δ′ and the targets of a last Δ′.

This is sheet §6 (nat) as it stands, so nothing is narrowed or widened. B\A = ∀(Z; (B, Z ▸ A)) has B in a source of a last entry, which is a fixed place, so it is refused. ✓ The reason for the refusal is unchanged: with B\A, every h : A → B would have a retraction.

## 4. The base by "over"

**The false case does not come back.** In (X : ⋆ over A; z : ⊤ → X over w), w has to be a term (⊤ ▸ A) over the earlier entries. Those end in carriers, and z is not earlier, so w comes from Γ. Every "over" term is determined by recursion. The display is the only part that ends in an object over Γ, and it is declared, not free. A second carrier does not help. With Y unbased, y : ⊤ → Y and z : Y → X over w, the term w : Y → A is again built from Γ and !_Y.

**From w to t** holds. The naturality w ≡ S⃗(!) ; w[t] is the §11 consequence of (nat): every term is natural, and C's sources are over Γ and A, with only B varying. ✓

**B-1 (precision).** At a cell entry r : u → v over ω, the type of ω is w_u → w_v. Here w_u is "the over of the term u": u ; p, moved along the cells o of the operations in u. This is a definite term by recursion on u, and §2 should define it, since ω's type is not well formed otherwise. With that, t's cell r♭ := ω[t] has the type u[t] → v[t] after the unitors at p = 1, and the cell of ! at r is o_r. ✓

## Items

| Item | Owner |
|---|---|
| T-1 to T-5 and B-1, written into the note | "Make the kernel uniform in CaTT style" |
| §2.4: the remaining mention in "Arrows into a limit", and no relative form of §3 if a last signature ever needs one | the same thread |
| The rows of kernel-soundness S.2 and kernel-coverage for Core, once the sheet adopts §3 | this thread |
| k ≥ 2 (note §4, `k-core-theorem.md` against the present rules) | the same thread, as its §7.4 says |
