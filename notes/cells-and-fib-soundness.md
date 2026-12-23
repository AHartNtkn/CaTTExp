# Soundness of (lift) and (unit) at cells, and of Fib(X) in the ℓ-form

*2026-12-23, "Prove the whole kernel sound", for S.2 of `kernel-soundness.md`, at the coordinator's request. Argument level, **unread**.*

**Sources.**
- The rule at cells: `cells-of-structures.md` §5 (PR 3239), with the corrected k-cell of cones from `fibrations-from-cells.md` §1 (PR 3260). At a source N ×_P X (P = ⊤ gives A × X), the component is the value at the apex (W, ⟦Dᵏ⟧).
- The ℓ-form of Fib(X): `fibrations-from-cells.md` §2.

## 0. Results

1. **(lift) and (unit) at k-cells are sound in C and in D** for cones, with the corrected definition (§1). The same holds for first signatures with sources over Γ, by currying (§2). The model's side is W ⊗ ⟦Dᵏ⟧, and in a component the shape ⟦Dᵏ⟧ stands left of the entry's ⟦Dʲ⟧. That matches the sheet's interchanger, so the table of §5.1 has the right types.
2. **One more definition is needed: a carrier with the `grpd_k` datum, for example Core(Y)** (§1.3). The recursion of §5.1 has no clause for the datum. Without one, (lift) at cells is false for the core: a non-invertible k-cell into Y has no lift into Core(Y). *Fix:* at such a carrier, the k-cell of structures carries Inv of its carrier component, in the dimensions the datum names.
3. **Coinductive objects, and first structures with the carrier in a source** (ℕ, Img, W ⊗ –): these are claimed only at k = 0, which is the existing row. §3 says what holds in C for them.
4. **Fib(X) in the ℓ-form.** The data (α, o, ℓ, c, Inv(P)) on p exist exactly when p is a cocartesian fibration. When they exist, they form a contractible object (§4). The two counterexamples to the u-forms (over ΣM and over ⊤) are excluded, because P is read at a generic parameter W.

## 1. Cones

### 1.1 The side

- **Cells of maps.** A k-cell between maps W → U is a multimap (W, ⟦Dᵏ⟧ ▸ U) (sheet §5), so a map W ⊗ ⟦Dᵏ⟧ → U in C.
- **Cells after κ.** A j-cell r between maps out of U is (U, ⟦Dʲ⟧ ▸ T). Its composite with κ is W ⊗ ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧ → T, so ⟦Dᵏ⟧ stands on the left.
- **Check at k = j = 1.** Put α := κ and β := r in the sheet's interchanger (§2), (f ◁ β) ; (α ▷ g′) → (α ▷ g) ; (f′ ◁ β). That gives c_r · (v ◃ κ) → (u ◃ κ) · c′_r, which is the row of §5.1's table. The orientation of the Gray tensor is the one fixed in S.3 ("Orientation").

### 1.2 The theorem

> **Theorem 1.** Let Φ be a cone over Γ in C, with linear sources (L, X, R) or N ×_P X, and with ≡-entries allowed. Then for every W and k ≥ 0, sending a map g : W ⊗ ⟦Dᵏ⟧ → ∀Φ to its components υ ∘ g gives an equivalence of spaces onto the k-cells of cones of the corrected definition. It is relative to the ends: a single cell over ⟦∂Dᵏ⟧, as in `higher-from-lemma-u.md` §1. So the solution space of (lift) is contractible, and (unit) is the other direction.

*Proof.* By induction along the telescope Φ = (Φ₀, e). Put U₀ := ∀Φ₀ and κ := the U₀-part of g.
- **Operation e : (L, X, R ▸ T).**
  - U ≅ U₀ × L\T/R. A map W ⊗ ⟦Dᵏ⟧ → L\T/R is (L, W, ⟦Dᵏ⟧, R ▸ T).
  - That is a k-cell between the values, in the gap after W.
- **Operation e : (N ×_P X ▸ T),** over the earlier entry b : X → P.
  - U is the object over U₀ whose fibre is the maps N ×_P (b u₀) → T. It exists because N ×_P – has a right adjoint (pullback along a fibration preserves colimits; Loubaton arXiv:2406.05425 Thm 3.2.3.15, read in PR 3243).
  - So a map W ⊗ ⟦Dᵏ⟧ → U over κ is a map N ×_P (W ⊗ ⟦Dᵏ⟧) → T, along b ∘ κ. That is the corrected component. Where κ moves b, the two ends have different sources, which is the second problem of `fibrations-from-cells.md` §1.
- **Cell e = r : u → v of dimension j**, between multimaps whose object is H (L\T/R, or the relative function object above).
  - U = U₀ ×_{H/⟦∂Dʲ⟧} H/⟦Dʲ⟧. So a map W ⊗ ⟦Dᵏ⟧ → U over κ is an extension of a map from the boundary W ⊗ ∂(⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧) to W ⊗ ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧.
  - ⟦Dᵏ⟧ ⊗ ⟦Dʲ⟧ is its boundary with one (j + k)-cell attached. The Gray tensor of globes is the Steiner complex with one top generator (Steiner; Campion arXiv:2311.00205).
  - So the extensions are the (j + k)-cells of the type of the total cell. That is the type of §5.1.
- **≡-entries.** The same, with the free invertible cell ⟦Jʲ⟧. The top cell is then invertible.

Each step is an equivalence of spaces over the previous one, so the composite is too. In D this holds by the reflection Q, as for the other rows of S.2. ∎

### 1.3 The `grpd_k` datum on a carrier

*Update 2026-12-23 (`reviews/cells-of-structures-check-2026-12-23.md` §6, PR 3287).* The fix goes in the rule's text, not into a clause of its own. Every entry whose source is not X keeps the apex description, its value at (W, ⟦D¹⟧). That covers the datum on C₁X, the sources A × X and N ×_P X, and directed cells in another gap. For the datum, the apex value says that every cell of level ≥ k of W ⊗ I → Y is invertible, which is the Inv below, so the counterexample does not arise. The same review checks that k = 1 gives all k, so soundness needs checking only at arrows between maps.

> *In the spec's version (2026-12-23)* the clause for arrows leaves out carriers with the datum, so this fix is not needed there (`cells-of-structures.md` §5.2).

- Core(Y) = ∀(X; ι : X → Y; Inv(ev₁)). Its Φ₀ = (ι) has U₀ = Y. The datum has a source C₁X, which is not linear, and it is a property of the carrier, so the recursion of §5.1 gives it no component.
- With nothing at the datum, a k-cell of structures on a groupoid W is any k-cell κ : W → Y. Its lift would be a k-cell W → Core(Y). But Core(Y) is a groupoid, so every such cell is invertible.
- For W = ⊤ and a non-invertible 1-cell of Y, (lift) fails.
- **Fix.** At a carrier with `grpd_k`, a k-cell of structures includes Inv of its carrier component wherever the datum asks (for k ≥ the datum's index). With this, Theorem 1 holds: W ⊗ ⟦Dᵏ⟧ → Core(Y) is the same as |W ⊗ ⟦Dᵏ⟧| → Y, and |W ⊗ ⟦Dᵏ⟧| ≃ W × ⟦Jᵏ⟧.

## 2. First signatures with sources over Γ

- A k-cell between maps U → V out of U = μΔ is a map U → V/⟦Dᵏ⟧. By (lift) at k = 0, that is a Δ-structure on V/⟦Dᵏ⟧, relative to the ends.
- Its components:
  - at an operation d : (S ▸ X), a multimap (S, ⟦Dᵏ⟧ ▸ V), so a k-cell;
  - at a j-cell entry, (S, ⟦Dʲ⟧, ⟦Dᵏ⟧ ▸ V). Here ⟦Dʲ⟧ stands left, because r comes first and κ after it.
- This is the type "κ ⊗ e" of §5.2, read in the order of the chain.
- Based signatures (over B) use V/⟦Dᵏ⟧ ×_{B/⟦Dᵏ⟧} B.
- Sound by the k = 0 row together with currying (S.2, "structures in multimaps").

## 3. What §5 does not claim, and what holds in C there

- **First structures with the carrier in a source** (ℕ, W ⊗ –, Img).
  - k-cells between morphisms υ → σ are the morphisms υ → σ/⟦Dᵏ⟧ over the ends.
  - σ/⟦Dᵏ⟧ is a structure through the strength S(V/⟦Dᵏ⟧) ⊗ ⟦Dᵏ⟧ → S(V) of a covariant S.
  - So the rule at cells, stated this way, would be sound by the k = 0 row. That is an available extension, not a gap.
- **Coinductive objects.** `cells-of-structures.md` §5.2 restricts these to k = 0. *Corrected 2026-12-23 after `reviews/cells-and-fib-soundness-check-2026-12-23.md` (PR 3289): the restriction is right, but my first reason was wrong.*
  - *The reason.* Take streams, U = ∀(hd : X → A, tl : X → X) = A^ℕ. Maps into a coinductive object are not structures on their source, already at k = 0. A point ⊤ → U is any stream, but a structure on ⊤ lifts only to a constant stream. So no clause "k-cells into U = data on W" can be an equivalence.
  - *What I had claimed, withdrawn.* I said that componentwise data (κ_hd, κ_tl) determine the cells. That is false. At W = ⊤ and σ = σ′ = (a, 1), those data give only the diagonal sequences (κ_hd, κ_hd, …), while the cells const_a → const_a in A^ℕ are all sequences (f_n). The remark that tl would have to be an endomap of the cylinder stands.
  - *What holds at cells.* Cells between morphisms of structures into a last object are contractible, by (lift), (unit) and (nat) at cells. The one-way lift is (lift) at k = 0 with carrier W ⊗ ⟦Dᵏ⟧.

## 4. Fib(X) in the ℓ-form

*Read (`reviews/fib-l-form-soundness-check-2026-12-23.md`): Theorem 2 is true, but its proof below needs three repairs, given there. Step 1 fails when E has directed 2-cells, GH Thm 4.5.6 does not speak of algebras, and the cotensor in step 3 must be W\E.*

```
Fib(X):   E,  p,  α : T E → E,  o : p ∘ α ≡ cod,  ℓ : pr_E → α,  c : (ℓ ▹ p) ; |o| ≡ uni,  Inv(P)
P : α ↓ E  →  M := { (t = (e, f), e″, h : e → e″, b : cod f → p e″, θ : p h ≡ f ; b) }   over T E × E,   v ↦ (ℓ_t ; v, p v, c)
```
P is a map of whole objects, so Inv(P) is read at a generic parameter W.

> **Theorem 2.** For p : E → X in C, the object of data (α, o, ℓ, c, i : Inv(P)) is contractible if p is a cocartesian fibration in the sense of Gepner–Heine arXiv:2607.18418 Def. 3.2.9 (cocartesian lifts, with cartesian fibrations on homs). It is empty otherwise. At v = − the same holds for cartesian fibrations, by the total dual D (S.3), which keeps W on the left.

*Proof (repaired 2026-12-23 after `reviews/fib-l-form-soundness-check-2026-12-23.md`, PR 3306; the first version had three errors, T-1 to T-3 there).*
1. **Uniqueness, by Yoneda at the parameter T E.**
   - Let K be the (∞,1)-category of maps T E → E, with arrows T E ⊗ I → E, and K′ the same for maps into X.
   - For e in K put Q(e) := K(pr, e) ×_{K′(p pr, p e)} K′(cod, p e).
   - The data (α, o, ℓ, c) are an object α of K and a point y of Q(α). By Yoneda, y is a natural map K(α, –) → Q, and that map is P at t = 1. Inv(P) makes (α, y) a representing pair, and the space of those is empty or contractible.
   - Inv(o) and Inv(P) are properties.
   - *Withdrawn:* my first argument, that (α t, 1) is initial in the coslice. It is false when E has directed 2-cells, already for 1_X.
2. **Data ⇒ cocartesian.**
   - *a.* ℓ_{ηe} lies over an identity and has the property P, so it is invertible.
   - *ρ.* Lemma 1 of `fibrations-from-cells.md` at κ_t gives ℓ_{η pr t} ; α(κ_t) ≡ ℓ_t. So ρ has the components ℓ_t and |o|⁻¹, with an invertible 2-cell.
   - *Inv(α · ρ).* Lemma 1 at ρ_t, together with P at the parameter T E, joins α(ρ_t) to ℓ_{ηαt}, which is invertible.
   - Then `cocart-as-comma-algebras.md` §3 gives the conclusion, for (α, a, Inv(α · ρ)), with no higher coherence.
   - *Withdrawn:* the citation of GH Thm 4.5.6, which is not about algebras, and the claim about higher coherences.
3. **Cocartesian ⇒ data, at every parameter.**
   - *At ⊤.* α is the transport, ℓ := (a⁻¹ ▹ pr) ; (α ▹ κ), and Inv(P) at ⊤ is GH Def. 3.2.2 (1).
   - *At a parameter W.* Use the cotensor **W\E**, with W on the left: T(W\E) ≅ W\(T E) by (L\T)/R ≅ L\(T/R), and W\– carries cells. So W\p is cocartesian with lift W\ℓ, and P at W is P for W\p at ⊤.
   - *Withdrawn:* E/W, and the reason "both are limits". Two lax cotensors on the same side do not commute, so the reason is that W and I stand on different sides.
   - W on the left goes with [I, X] = X/I in T E.

*Tests* (in the review, §4): 1_X with a directed 2-cell; {0} → I; a non-fibration where α fails (the hom clause); a non-fibration over I where every datum except Inv(P) exists, so Inv(P) is needed; ΣM → ⊤. ∎

*What this needs from the write-up of "Decide whether the kernel needs marks":*
- the same P, from α ↓ E to M, with θ of type ≡;
- Inv(P) read at a generic parameter, as a map of objects over T E × E.

If either is read at ⊤ only, step 1 fails, and the over-⊤ counterexample returns.
