# Universality from the two gluing operations, and the circle

*2026-12-23, thread "Check kernel derivations and research answers", at the coordinator's request ("what's the cleanest statement of descent over a colimit … test it on the circle: does it give ΩS¹ ≃ ℤ?"). Argument level, **unchecked**. It uses the kernel form of `descent-from-algebras.md`: Fib(X) = (E, p, α, o, a, t, i), maps (h, s, j), cells as maps into E′^{Dᵏ} (§1 there), the derived transport and directed path induction (§2 there), and the two operations (DESC-po) and (DESC-lax) (§3.2 there). The second reading of that note is `reviews/descent-from-algebras-second-check-2026-12-23.md`.*

## 0. Answer

1. **The cleanest statement.** Descent is "Fib(–) sends colimits to the matching limits", where the entry at each cell of the index is read at that cell's type. At a labelled (invertible) cell, the entry is an equivalence of fibrations. At an unlabelled cell, it is an **arbitrary** map of total spaces over the base. This is Loubaton's Theorem 4.1.4.2 in its marked form (arXiv:2406.05425: Hom⊖(I, ω) ≃ LCart^c(I), natural in the marked I, with transformations lax exactly at the unmarked cells). In the kernel it is the two operations of `descent-from-algebras.md` §3.2:
   - (DESC-po), the labelled case, at a pseudo pushout;
   - (DESC-lax), the unlabelled case, at a Gray cylinder S ⊗ ⟦D¹⟧, from an arbitrary h.

   (DESC-lax) is the same rule as (DESC-po) read at an arrow instead of an invertible cell. Its arity has one map where (DESC-po) has one map with an Inv. The orientation is checked in the second reading, §3.2.
2. **Universality is a lemma** (§1). For a pseudo pushout S = B ⊔_A C and a fibration E over S, E is the pseudo pushout of its restrictions. The proof uses (DESC-lax) with h a map E → S × Z, which is not a map of fibrations. So the arbitrary h is needed for universality, not only for the homs of suspensions. This is N1 of `universality-carry-over.md`, and no separate universality rule is needed.
3. **ΩS¹ ≃ ℤ holds** (§2), from (DESC-po) at levels 0, 1 and 2 over S¹ := ⊤ ⊔_{⊤⊔⊤} ⊤, the free fibration b ↓ S¹, and INIT for ℤ. It is encode–decode, with the universe replaced by gluing. It needs neither universality nor (DESC-lax). §3 gives the second route, through universality, as a cross-check.
4. **Not reached:** the total space of (DESC-lax) as a collage, which is what (coll) needs (§4).

## 1. Universality for a pseudo pushout

Let S := B ⊔_A C be the pseudo pushout of j : A → B and k : A → C, with legs ι_B, ι_C and the invertible cell ι_B j ≅ ι_C k. Let (E, p, …) : Fib(S). Put E_B := ι_B*E, E_C := ι_C*E and E_A := j*E_B. Transport along the invertible cell gives an Inv map of fibrations e : E_A → k*E_C over A (§2.2 there, with (tr-ps)).

**Lemma U.** The comparison c : E_B ⊔_{E_A} E_C → E, from the cocone of the projections E_B → E, E_C → E and the cell from e, is invertible.

*Proof.* Fix an object Z.

1. *Maps out of E are maps over S.* Maps E → Z are maps E → S × Z over S. The projection S × Z → S is a fibration: it is the base change of Z → ⊤ (§2.3 there). A map E → S × Z over S is in general **not** a map of fibrations, since it need not send lifts of E to the trivial lifts of S × Z.
2. *(DESC-lax) at S.* Fibrations over S ⊗ ⟦D¹⟧ with end restrictions identified with E and S × Z correspond to arbitrary maps E → S × Z over S. Level 0 gives a fibration from each map. Level 1, read at fixed ends, gives the uniqueness: two such fibrations are joined exactly when their transports are joined. So Map(E, Z) is the fibre of Fib(S ⊗ ⟦D¹⟧) over (E, S × Z).
3. *The cylinder of a pushout is a pushout.* – ⊗ ⟦D¹⟧ has a right adjoint (the closures of `kernel-summary.md` §8 are from BREP), so S ⊗ ⟦D¹⟧ ≅ (B ⊗ ⟦D¹⟧) ⊔_{A ⊗ ⟦D¹⟧} (C ⊗ ⟦D¹⟧), a pseudo pushout.
4. *(DESC-po) on the cylinder.* So a fibration over S ⊗ ⟦D¹⟧ with the given ends is a fibration over B ⊗ ⟦D¹⟧, one over C ⊗ ⟦D¹⟧, and an Inv map of fibrations between their restrictions over A ⊗ ⟦D¹⟧. All three have their ends fixed.
5. *(DESC-lax) on the pieces.* At B: an arbitrary map E_B → B × Z over B, which is a map g_B : E_B → Z. At C: g_C : E_C → Z. Over A ⊗ ⟦D¹⟧, the Inv map is, by level 1 of (DESC-lax) at A, a pair of maps at the ends and an invertible cell σ between the two transports (second reading, §3.3). The ends are fixed: they are e and the identity of A × Z. So what is left is σ : g_B|_{E_A} ≅ g_C ∘ e.
6. *So* Map(E, Z) ≃ {g_B, g_C, σ}, which is Map(E_B ⊔_{E_A} E_C, Z). Precomposition with c is this equivalence, because the restrictions of the fibration that (DESC-lax) builds from g : E → Z are g ∘ (E_B → E), g ∘ (E_C → E), and the cell from e.
7. *In the kernel's terms.* Take Z := E_B ⊔_{E_A} E_C and the cocone of its legs. Step 5 read backwards, then step 2, gives r : E → Z with r c ≅ 1, as both restrict to the legs. Then c r and 1_E restrict to the same data in step 5 at Z := E, so c r ≅ 1 by the uniqueness of step 2. Every step is a level of one of the two operations, so it is invertible by the witness `lift`. ∎

*Remarks.*
- **What it replaces.** This is (DESC-univ) for pseudo pushouts, the carry-over note's K §1 identification (1) and "total space of a pushout is the pushout of the totals". With the attaching induction (second reading §3.4) it gives (DESC-univ) at μ = all.
- **Where the arbitrary h is used:** step 1 and step 5. If (DESC-lax) took only maps of fibrations, step 1 would fail for every E with a non-trivial transport.
- **What it does not give.** At an unlabelled cell the same argument computes maps out of the total space over S ⊗ ⟦D¹⟧ in terms of fibrations over S ⊗ ⟦D¹⟧ ⊗ ⟦D¹⟧. That is a restatement and not a computation. The total space there is the cartesian collage (E₀ × ⟦D¹⟧) ⊔_{E₀ × {1}} E₁, not the Gray one (`dj-over-l.md` §11.4). See §4.

## 2. ΩS¹ ≃ ℤ

### 2.1 The data

- **S¹** := ⊤ ⊔_{⊤⊔⊤} ⊤, the pseudo pushout of the fold map with itself. Its point is b := ι_B. The pushout cell has two components c₁, c₂ : ι_B ≅ ι_C, at the two points of ⊤ ⊔ ⊤. The loop is l := c₁⁻¹ ∘ c₂ : b ≅ b. (In Cat_ω this is the homotopy pushout, because the inclusion of ∞-groupoids has a right adjoint and so preserves colimits. In Set with discrete homs it is the point, which is why descent is needed: `descent-vs-init.md` §2–3.)
- **ℤ** := the initial model of (Y : ⋆, z : ⊤ → Y, s : Y → Y, Inv(s)), by INIT. It has 0 and succ, with pred the inverse of succ. INIT gives the recursor rec(Y, y₀, s′) for every model, and cells between model morphisms out of ℤ, with their compatibility with the comparison at s.
- **Ω** := Hom_{S¹}(b, b), the fibre over b of the free fibration b ↓ S¹ = T(⊤) → S¹ (`descent-from-algebras.md` §2.1). P := Hom_{S¹}(b, ι_C), its fibre over ι_C.

### 2.2 The universal cover (level 0)

Apply (DESC-po) to F_B := ℤ, F_C := ℤ (fibrations over ⊤), and e : the map of fibrations over ⊤ ⊔ ⊤ that is 1_ℤ at the first point and succ at the second. e is Inv, since succ is. Over ⊤ every map is a map of fibrations: T is the identity there and ρ is an identity cell, so j holds.

The result is G : Fib(S¹) with Inv maps r_B : b*G ≃ ℤ, r_C : ι_C*G ≃ ℤ, and cells identifying the transports along c₁ and c₂ with r_C⁻¹ ∘ 1 ∘ r_B and r_C⁻¹ ∘ succ ∘ r_B. So the transport along l is
```
tr_l = tr_{c₁}⁻¹ ∘ tr_{c₂} ≅ r_B⁻¹ ∘ succ ∘ r_B,
```
using the transport of a composite and of an inverse (§2.2 there, with the associativity lemma of the second reading §1).

### 2.3 Encode

Let 0̂ := r_B⁻¹(0), a point of G over b. By DJ-sec_L (§2.5 there), enc := α_G ∘ T(0̂) : b ↓ S¹ → G is a map of fibrations over S¹ with enc ∘ η ≅ 0̂. On the fibre over b, under r_B, it is

```
enc_b : Ω → ℤ,    q ↦ r_B(tr_q(0̂)).
```

So enc_b(1_b) ≅ 0, by the unit cell a, and enc_b(l ∘ q) ≅ succ(enc_b(q)), by the transport of a composite and §2.2.

### 2.4 Decode (level 1)

(DESC-po) at level 1 glues maps between two glued fibrations from maps of fibrations between their pieces that commute with the two e's up to invertible cells. The pieces of b ↓ S¹ are Ω over B and P over C, and its e′ over ⊤ ⊔ ⊤ is c₁ ∘ – and c₂ ∘ – : Ω → P.

- d_B := rec(Ω, 1_b, l ∘ –) : ℤ → Ω. This is a model, because l ∘ – is invertible. So d_B(0) ≅ 1_b and d_B ∘ succ ≅ (l ∘ –) ∘ d_B.
- d_C := (c₁ ∘ –) ∘ d_B : ℤ → P.
- At the first point: d_C ∘ 1 = (c₁ ∘ –) ∘ d_B, an identity cell.
- At the second point: d_C ∘ succ = c₁ ∘ d_B ∘ succ ≅ c₁ ∘ l ∘ d_B = c₁ ∘ c₁⁻¹ ∘ c₂ ∘ d_B ≅ c₂ ∘ d_B.

Over ⊤ these are maps of fibrations. The level-1 lift gives dec : G → b ↓ S¹, a map of fibrations over S¹ whose restriction at b is d_B up to r_B.

### 2.5 The two cancellations (level 2, and DJ-uni_L)

- **dec ∘ enc ≅ 1 on b ↓ S¹.** Both are maps of fibrations out of the free fibration T(⊤). By DJ-uni_L (§2.5 there) such a map is determined, up to a unique cell, by its value at η(b) = (b, 1_b). dec(enc(η b)) ≅ dec(0̂) ≅ d_B(0) ≅ 1_b. The cell at the point is invertible, so the cell DJ-uni_L builds from it, α ∘ T of it, is invertible.
- **enc ∘ dec ≅ 1 on G.** Both are maps of fibrations G → G. Level 2 of (DESC-po) glues cells between them from cells between their restrictions, compatible at the two points of ⊤ ⊔ ⊤.
  - *At B:* enc_b ∘ d_B : ℤ → ℤ preserves 0, by §2.3 and §2.4. It commutes with succ: enc_b(d_B(succ n)) ≅ enc_b(l ∘ d_B n) ≅ succ(enc_b(d_B n)). So it is a morphism of models, and so is 1_ℤ. INIT gives an invertible cell ξ_B : enc_b ∘ d_B ≅ 1, **as a cell of models**, with its compatibility with the comparisons at s.
  - *At C:* ξ_C := ξ_B moved along r_C ∘ tr_{c₁} ∘ r_B⁻¹. The compatibility at the first point is then an identity.
  - *At the second point:* the compatibility compares ξ_C ∘ succ with succ ∘ ξ_B, through the comparison cells of the two morphisms at s. This is exactly the compatibility that comes with ξ_B as a cell of models.
  - The datum is invertible, so its lift is invertible.

So enc is an equivalence of fibrations b ↓ S¹ ≃ G over S¹. On the fibre over b:

```
Ω = Hom_{S¹}(b, b)  ≃  b*G  ≃  ℤ,     lⁿ ↦ n.
```

### 2.6 What was used

| Step | Uses |
|---|---|
| S¹, ℤ | a pseudo pushout; INIT for (Y, z, s, Inv s) |
| G | (DESC-po) at level 0 |
| transport along l | §2.2 of the note; the associativity lemma (second reading §1) |
| enc | the free fibration (§2.1 there), DJ-sec_L |
| dec | (DESC-po) at level 1; INIT's recursor |
| dec ∘ enc ≅ 1 | DJ-uni_L, which is the free–forgetful adjunction in one cell |
| enc ∘ dec ≅ 1 | (DESC-po) at level 2; INIT's uniqueness for cells of models |

Not used: universality, (DESC-lax), a test at points, any universe, and "ℤ is a set". The last is a corollary: Ω is equivalent to the initial model ℤ.

*The directed circle, by the same steps.* For L := ⟦(x, l : x → x)⟧ with l unlabelled, glue (ℕ, succ) by (DESC-lax) at S = ⊤ and (DESC-po) at its two ends (second reading §3.4). The steps above give Hom_L(x, x) ≃ ℕ, with ℕ the initial (Y, z, s) and no Inv. This does not test arbitrariness of h, since over ⊤ every map is a map of fibrations. Lemma U does.

## 3. Cross-check through universality

By Lemma U, the total space of G is ℤ ⊔_{ℤ⊔ℤ} ℤ along (1, 1) and (1, succ). That is the coequaliser of 1 and succ, the "line": ℤ points with an invertible arrow from n to n + 1. The line is contractible: a contraction to 0 is a cell from the identity to the constant map, and by the universal property of the pushout it is a family of invertible arrows n → 0 compatible with the arrows n → n + 1. INIT's induction on ℤ gives it, for the family n ↦ Hom(n, 0) with the equivalence "compose with the arrow n → n + 1". The recursor of §2.4 is not enough here, because the family depends on n. b ↓ S¹ is contractible too, by the connection cell from the constant map at (b, 1_b) to the identity, invertible because S¹ is a groupoid. So enc is a map of fibrations between contractible total spaces. Its total map is invertible, and base change along b keeps that, so enc_b is invertible. This route uses (DESC-lax) through Lemma U and a groupoid fact for S¹, where §2 uses neither. Both give the same map lⁿ ↦ n.

## 4. Open

| Item | Owner |
|---|---|
| A reading of §§1–3 | requested from the coordinator |
| The total space of (DESC-lax) as the cartesian collage, which would give (coll) as a lemma | "Extend classifiers and fibration colimits" (it owns (coll) and N2) |
| Lemma U at a general colimit, by the attaching induction | "Settle the kernel mark judgment", with the induction of `descent-from-algebras.md` §3.2 |
| A kernel proof that the α-lift is cocartesian at every level (N3) | "Extend classifiers and fibration colimits" |
