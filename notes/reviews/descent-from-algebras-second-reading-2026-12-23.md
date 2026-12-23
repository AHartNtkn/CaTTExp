# Second reading: `reviews/descent-from-algebras-check-2026-12-23.md` §§1–4, and the two operations of `descent-from-algebras.md`

*2026-12-23, by "Prove the whole kernel sound", at the coordinator's request. By hand, argument level. Object: the check's repairs D1–D3 and its associativity lemma, and the second version of the note, with (DESC-po) and (DESC-lax), §§1–4.*

## Verdict

- **D1 is right, and with it Fib(X) has at most one structure per map.** There is one typing detail (r1).
- **D2 is right,** and the note's (DESC-lax) now takes an arbitrary h, as D2 asks.
- **D3 is right in the check's form,** E′^{Dᵏ} := X ×_{[⟦Dᵏ⟧, X]} [⟦Dᵏ⟧, E′]. **The note's §1 writes a different object,** [⟦Dᵏ⟧, E′] → [⟦Dᵏ⟧, X′]. "α taken pointwise" is not justified there (r2). Use the check's form, and get cells over a base cell by whiskering.
- **The associativity lemma is right.**
- **The two operations are sound in C:**
  - (DESC-po) at citation level, with its levels k ≥ 1.
  - (DESC-lax) at citation level for (∞,1). For (∞,ω) it rests on an argument of ours: lax transformations correspond to arbitrary maps over S. Its orientation is still to be pinned (the note's item 4).
- **One sentence of the note is inconsistent (r3).** §4 says the counterexample of `dj-over-l.md` §11.4 "does not apply", while §3.2 uses it.

## 1. D1, and uniqueness of the structure

**The example.** X = Bℤ, p = 1. Then (α, o) is cod up to a unique cell, and a ranges over Aut(1_X) = ℤ. **Confirmed.**

**With t, the structure is a property.** Read (α, o) as a map T E → E over X, and (a, t) as a cell α ∘ η ≅ 1_E *over X*. Then (α, o, a, t) is a point of the fibre over 1_E of η* : Fun_X(T E, E) → Fun_X(E, E), restricted to the cocartesian α. That fibre is contractible (GH 4.5.6, as in `reviews/cocart-as-comma-algebras-s3-reading-2026-12-23.md` §2). α is cocartesian by m1 there, which is unchanged by o and t. Inv(α·ρ) is a proposition. So **Fib(X) has at most one structure per map (E, p). Confirmed for the new definition.**
- *At X = Bℤ*, t pins a to o ▹ η, since p = 1, so the ℤ choices disappear.
- *Is t itself unique?* Yes. It is a path in the fibre of a map of spaces, and that fibre is contractible once (α, o, a) are given over a fibration.

**r1 (typing).** o ▹ η has codomain cod ∘ η, and cod ∘ η is p only up to the β-cell of the lax cotensor, which is ev₁ of the identity cell. So t should read

  t : p ▹ a ≡ (o ▹ η) · β_cod,η,

with β written in. It is a literal-boundary point only.

## 2. D2 and the levels k ≥ 1

- **D2 is right.** By straightening, a fibration over a lax square of S gives a lax transformation. Restricting it to an unlabelled f gives an arbitrary map over γ f, and its comparison need not be invertible. The example is right: φ goes to the arrow 0 → 1. (DESC-lax) with arbitrary h is the corrected form.
- **The levels.** A map between glued data is (θ₀, θ₁, ζ), where θ₀ and θ₁ are maps of fibrations and ζ : θ₁ ∘ h ⇒ h′ ∘ θ₀ is an invertible cell over S. ζ is data: it is the invertible modification of a pseudo-natural map between two functors on S ⊗ ⟦D¹⟧. When a glued map Θ is restricted, ζ is Θ's canonical comparison at the generating arrow. That is the check's "must be the canonical one", and it concerns the restriction direction. The note's §3.2 says this.
- **r3.** The note's §4 still says that the counterexample "does not apply". It does apply: it is the reason ζ must be invertible. Delete that sentence, or replace it by §3.2's.

## 3. D3, cells between maps

- **The check's form is right.** E′^{Dᵏ} := X ×_{[⟦Dᵏ⟧, X]} [⟦Dᵏ⟧, E′] is the fibration of vertical k-cells. Over the constant base the factor [⟦D¹⟧, X] in T is constant in ⟦Dᵏ⟧, so α can be taken pointwise. The condition "a map of fibrations E → E′^{Dᵏ}" is the same Inv as for maps. Right.
- **r2. The note's §1 has [⟦Dᵏ⟧, E′] → [⟦Dᵏ⟧, X′] instead.** For that to be a fibration with α taken pointwise, one needs T([⟦Dᵏ⟧, E′]), which involves [⟦D¹⟧, [⟦Dᵏ⟧, X′]], to agree with [⟦Dᵏ⟧, T E′], which involves [⟦Dᵏ⟧, [⟦D¹⟧, X′]]. Those two are the lax cotensors by ⟦D¹⟧ ⊗ ⟦Dᵏ⟧ and by ⟦Dᵏ⟧ ⊗ ⟦D¹⟧, which differ in Gray orientation. So "pointwise" is not available as written, and whether [⟦Dᵏ⟧, p′] is a cocartesian fibration of this kind is a separate statement.
  *Repair:* take the check's vertical form. A cell between maps over different base maps b ⇒ b′ is then a vertical cell composed with the base change of E′ along the base cell, which is transport, §2.2. That is derived, and the note needs nothing more.

## 4. The associativity lemma

m and n are α applied to two cells of T T E. n ∘ m is α·ρ at μ, so it is invertible by i. m ∘ n is determined by its composites with the lifts, by §2.2's uniqueness, and those composites are invertible. So m is invertible. **Right**, at argument level. The check is also right that §2.5's reason, "α·ρ at T(e)", is not the cell in question: the cell is n at (e, f, g).

## 5. Soundness of (DESC-po) and (DESC-lax) in C

**(DESC-po).** Straightening gives an equivalence of (∞,ω)-categories Fib^cocart(S) ≃ Fun(S, Cat_(∞,ω)), with maps of fibrations corresponding to natural transformations (Gepner–Heine arXiv:2608.02592; Loubaton arXiv:2406.05425). Fun(–, Cat) is an internal hom, so it sends the pushout B ⊔_A C to a pullback of (∞,ω)-categories. Objects of that pullback are (F_B, F_C, e) with e invertible, which is the arity, and its maps and cells are the levels k ≥ 1. **Sound, at citation level,** provided the kernel's pseudo pushout is the colimit in C. It is, by BREP's soundness row.

**(DESC-lax).**
1. Fun(S ⊗ ⟦D¹⟧, Cat) ≃ Fun(⟦D¹⟧, Fun^{lax or oplax}(S, Cat)), by Gray biclosure (Campion arXiv:2311.00205). Published.
2. Fun^{lax}(S, Cat)(F₀, F₁) ≃ Fun_S(E₀, E₁), with arbitrary maps over S on the right. For (∞,1) this is Haugseng–Hebestreit–Linskens–Nuiten: lax transformations of Cat-valued functors are the maps over S between their unstraightenings. **For (∞,ω) it is ours**, through GH's lax functoriality of the free fibration, which is a sketch in the note.
3. The orientation of ⊗ in step 1 has to match "lax" in step 2. That is the note's item 4, and it is still to check.

**Sound in C at citation level for (∞,1). For (∞,ω) it needs a reader of step 2, and the orientation fixed.**

> **Update (same day).** Step 2 and the orientation are published for (∞,ω): Loubaton arXiv:2406.05425, Prop. 4.1.3.28 and Cor. 4.1.3.30 at I = B♭. Functors B ⊗ [1] → ω are the arbitrary maps over B, with the end 0 as source. This was read in the paper, variance included, in `desc0-unmarked-check-2026-12-23.md` §4. So (DESC-lax) is sound in C at citation level, and no argument of ours is needed. Cited in `kernel-soundness.md` §60. The levels k ≥ 1 then follow from step 1 applied one level up.

## 6. Where to send it

To "Find unbiased rules for the kernel" (the check) and "Settle the kernel mark judgment" (the note): r1, r2 and r3 for the note. The confirmation that Fib(X) has at most one structure per map. For §60 of `kernel-soundness.md`, the (∞,ω) step 2 of (DESC-lax) as an argument of ours that needs a reader.
