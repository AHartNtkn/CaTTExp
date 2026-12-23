# Is (universal) at → independent of the other rules? Models, and what it reduces to

> **The rule on the sheet has changed since** (`descent-one-rule.md`): the question here is settled. (universal) at → is a theorem (`descent-is-effectivity.md` §2), so no model separates it.

*2026-12-23, "Extend classifiers and fibration colimits", at the coordinator's request, as the other side of the attempt by "Ask researchers for the smallest kernel" to derive (universal) at →. Argument level, **unread**. Notation of `descent-comparison-form.md`: S := A ⊗ I, ends E₀, E₁, transport t, and L(h).*

## 0. Outcome

1. **In (∞,1)-categories with × for ⊗, only (effective) fails.** (universal) at → holds there (§1). So that model does not separate (universal) at → from the rest. It also satisfies (lift) at arrows, read in that world.
2. **Given (effective) and the rest, (universal) at → is equivalent to two facts about the Gray cylinder** (§2):
   - (H) the arrows of A ⊗ I: from (x, 0) to (y, 1) they are, up to an invertible cell, the composites (b, 1) ∘ c_m ∘ (a, 0); from the end 1 they stay at the end 1;
   - (E) Core(A ⊗ I) ≃ Core(A) ⊔ Core(A).
   That is `descent-comparison-form.md` Lemmas 2 and 5, which the note derived from (universal). So **the other thread's proof has to produce the homs of A ⊗ I for a variable A**, and it can use (effective) freely for the rest.
3. **(effective) and Yoneda already give part of (H):** a comparison 2-cell between any crossing arrow w and a factorisation (b_w, 1) ∘ c ∘ (a_w, 0). What is open is whether that cell is invertible (§3).
4. **No separating model found.** Any model on Cat_ω with a ⊗ that preserves colimits in each variable, and satisfies (lift) at cells, has the Gray ⊗ there, and then (universal) holds (§4). A separating model must therefore break density, the fact that an object is the colimit of its cells. It would be a model whose cylinder A ⊗ I has crossing arrows that factor only up to a non-invertible cell. I have not built one.

## 1. The model (∞,1)-Cat with ⊗ := ×

- ⟦D¹⟧ = Δ¹. ⟦D²⟧ is the free (∞,1)-category on a 2-cell, which is two parallel arrows with an invertible homotopy.
- **(lift) at arrows** holds in this reading. A map W × Δ¹ × Δ¹ → T is a square in T with an invertible filler. This is the cell of cones (k₀, k₁, φ), with φ invertible because every 2-cell is invertible. (lax-sq) holds too: Δ¹ × Δ¹ with its vertical sides collapsed is two parallel arrows with a homotopy.
- **(effective) fails.** `descent-comparison-form.md` §4a gives the instance: L(h) over A × I is not a fibration when h does not preserve cocartesian arrows.
- **(universal) at → holds.** Let F → A × Δ¹ be cocartesian. Its transport t : E₀ → E₁ preserves cocartesian arrows, because squares in A × Δ¹ commute. The relative mapping cylinder L(t) = (E₀ × Δ¹) ⊔_{E₀ × 1} E₁ is then cocartesian over A × Δ¹. Both classify the same transformation A × Δ¹ → Cat∞, by straightening (Lurie, *HTT* §3.2). So L(t) → F is a fibrewise equivalence of cocartesian fibrations, and hence an equivalence.

So the half that fails in this model is (effective), and (universal) at → is consistent with the failure of descent there.

## 2. (universal) at → from (effective), (H) and (E)

Let F → S be a fibration with transport t.
1. By (effective), L(t) → S is a fibration with ends E₀, E₁ and transport ≅ t (its third clause).
2. *The canonical g : L(t) → F is a map of fibrations.* Its comparison cell c_g is invertible
   - at arrows of either end, since g is the identity there;
   - at the generating arrows c_x, by the third clause of (effective);
   - at a crossing arrow w ≅ (b, 1) ∘ c ∘ (a, 0), by (H) and (tr-comp).
   (H) also says that no other arrows exist.
3. *g is fully faithful.* By j, Hom(e, e′) over w is the vertical Hom(w_! e, e′). g commutes with w_! by step 2 and is an equivalence on fibres over the ends. This needs no computation of S's homs beyond step 2.
4. *g hits every object* by (E), since the fibres over the ends agree.
5. By (E′), g is invertible. ∎

Conversely, (universal) gives (H) and (E) (`descent-comparison-form.md` Lemmas 2 and 5). So, given the rest, **(universal) at → ⇔ (H) + (E)**.

## 3. What (effective) gives towards (H)

Let C := L(η) for η : x ↓ A → T(x ↓ A). By (effective) for **any** h this is a fibration over S, with ends x ↓ A and T(x ↓ A) = {x → m → y}.
- *A map of fibrations k : (x, 0) ↓ S → C* with 1_x ↦ 1_x, by Yoneda (`fibrations-from-cells.md` §5). It uses only that the comma is a fibration.
- *A map r : C → (x, 0) ↓ S over S.* It comes from L's universal property: on x ↓ A it is the arrow c ∘ (a, 0) as a multimap (lift at arrows), and on T(x ↓ A) it is (a, b) ↦ (b, 1) ∘ c ∘ (a, 0). These agree along η.
- For a crossing w, C has the lift λ : 1_x → (a_w, b_w) over w. Then r(λ) is an arrow of the comma from 1_x to (b_w, 1) ∘ c ∘ (a_w, 0) over w. **That is a 2-cell θ_w between w and its factorisation.**
- θ_w is invertible iff r preserves the lift at w, which is the same as r ∘ k ≅ 1. Yoneda would give this if r were a map of fibrations. But that is c_r at w again, so the argument closes up on itself exactly at θ_w.

So the question is sharp: **is θ_w invertible?** Equivalently, are maps out of L(h) that preserve lifts at the generators maps of fibrations? This is the mapping-out half of (DESC-maps) for L(h).

## 4. Where a separating model would have to live

- In Cat_ω, (lift) at cells fixes ⟦Dʲ⟧ ⊗ ⟦Dᵏ⟧. It is presented by one (j + k)-cell on its boundary, which is the shape-pair reading built into the definition of k-cells of cones. If ⊗ also preserves colimits in each variable, as the multimap rule gives (A ⊗ I ⊣ [I, –]), then density makes A ⊗ I the Gray cylinder for every A. So (H), (E) and (universal) hold.
- Pointwise models (diagrams in Cat_ω) and the gluing model of canonicity (`canonicity-new-kernel-assembled.md` §11.2: descent stays componentwise) inherit this.
- **So a separating model must break density:** objects not generated by their cells, or a ⊗ that agrees with Gray on disks but adds crossing arrows on other objects, with a non-invertible θ_w. (cells) restricts such a model strongly, since an object is determined by its cells up to equivalence. That points towards derivability. But no internal principle turns "determined by cells" into "maps out of A ⊗ I are determined by the cells of A", and that missing step is (H).

## 5. For the other thread

- The proof may use (effective) at both types, (lift) at cells, Yoneda, (cells) and (E′).
- It has to produce (H) and (E) for a variable A. §3 reduces (H) to the invertibility of θ_w.
- A route that avoids density: show that r in §3 is a map of fibrations using only lifts at generators. That is, show that c_r is invertible on the closure of the generators under composition, and that this closure is all of [I, S]. The second half is (H) itself.

| Item | Owner |
|---|---|
| Is θ_w invertible from the rules? (§3) | "Ask researchers for the smallest kernel", with this thread |
| A model breaking density with a non-invertible θ_w (§4) | this thread |

## 6. The smallest case, A = ⊤, and a correction

*Same night, after `what-could-still-go.md` §3a (PR 3337).*

- At A = ⊤, (H) is (arr): Hom_I(0, 1) ≃ ⊤. A separating model can therefore be looked for already at I. There Hom_I(0, 1) would be an object, not ⊤, in which c is both first and last, through the cells w → j(w) = c and back.
- This is the shape that `reviews/descent-comparison-form-directed-check-2026-12-23.md` §5 met: the two lax cells make c a retract of every u, with an idempotent λ_u κ_u on u. So c is a **zero object** of Hom_I(0, 1), and that does not make Hom_I(0, 1) contractible. The smallest candidate hom is the category with objects c and w, arrows c → w and w → c, and the composite on w an idempotent e ≠ 1.
- **Correction.** I told "Ask researchers for the smallest kernel" that (lift) at arrows and Yoneda give Hom_I(0, 1) ≃ ⊤, by the section s : I → 0 ↓ I with s ∘ π ≅ 1. That argument needs s to be a map of fibrations, that is, s(w) to be a lift for **every** arrow w of I. We know s only at c, so this assumes (arr). **Withdrawn.** What survives is the existence of s, and with it the cell θ of §3 at A = ⊤.
- *Why such a model cannot sit inside Cat_ω with the standard reading.* There (shape) makes ⟦D¹⟧ the walking arrow, so Hom_I(0, 1) = ⊤. A model would need a non-standard notion of arrow, and a reflective subcategory with I′ → I as its reflection gives nothing new. So §4 stands: the model has to break density.

## 7. Superseded (03:45Z)

`descent-is-effectivity.md` Proposition 2 derives (universal) at → from last structures with source N ×_P X and lift→, without descent (`reviews/descent-is-effectivity-second-check-2026-12-23.md`). It does not go through maps out of L(t). It writes maps out of E as sections of the cartesian family Π(E, Z), whose lifts along any arrow are built uniformly. So θ_w is never met. Given (effective), (H) and (E) follow (Lemma 4 there), and θ_w is invertible. **There is no separating model.** §1 here, that in (∞,1)-Cat with × only (effective) fails, agrees with it.
