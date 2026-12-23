# Universality in the new kernel: one derivation from (DESC-po) and (DESC-lax)

*2026-12-23, "Extend classifiers and fibration colimits". Argument level, unchecked as a whole; the parts reused are checked (below). §1 is also in `descent-and-what-it-gives.md` §5, together with the other consequences of descent; §§2–4 are only here.*

**Sources.**
- K = `conjectures/answered/universality-from-descent-kernel-2026-12-23.md`, checked in `reviews/universality-from-descent-kernel-check-2026-12-23.md` (§§1, 3, 4, 6, 7 hold, with F3–F6).
- Fibrations as (E, p, α, a, Inv(α·ρ)) (`reviews/cocart-as-comma-algebras-check-2026-12-23.md` §3).
- (DESC-po) and (DESC-lax), including their levels k ≥ 1 (`descent-from-algebras.md` §3.2).
- N3 = `alpha-lift-cocartesian.md`; N2 = `collage-equivalence-new-kernel.md`.
- (gen), (img) (`core-and-points-operations.md` §2A, `full-by-image.md`).

No FULL, (G-abs), Dist, test at points, or all-map descent is used anywhere.

## 0. Statements

- **(U1) Pseudo universality.** For a fibration E → S and a pseudo pushout S = S₁ ⊔_{S₀} S₂, the map E|_{S₁} ⊔_{E|_{S₀}} E|_{S₂} → E is invertible. The same holds for finite coproducts, including the empty one.
- **(C2) The relative cylinder.** For a fibration p : E → B, the map c : E ⊗ I → P := (B ⊗ I) ×_B E is the localisation that inverts the family of naturality squares N_θ(d) at vertical arrows. In particular c is epi.
- **(U) The general comparison.** For a finite index context Γ at full marking, colim_Γ[E] → G is invertible, where G is the glued fibration.

## 1. (U1), K §1

1. *Maps are cylinders.* Map_{/S}(X, Y) is the fibre of Fib(S ⊗ I) → Fib(S)² over (X, Y). This is K's (1).
   - (DESC-lax) glues the fibration, and its levels k ≥ 1 glue maps and cells.
   - Uniqueness comes from gluing the identity (§3.2: "uniqueness is derived").
   - In K this was the step that needed descent over an unlabelled arrow with an arbitrary transition. (DESC-lax) is exactly that statement (the check's §1).
2. *Cores over a pushout.* (DESC-po) with its levels shows that Fib(S)'s core is the pullback of the three cores. The same holds for Fib(S ⊗ I), since (S₁ ⊔_{S₀} S₂) ⊗ I = (S₁ ⊗ I) ⊔_{S₀⊗I} (S₂ ⊗ I) by cocontinuity of – ⊗ I.
3. *Maps out of E.* Take X = E and Y = S × Z. By steps 1–2, maps E → Z are pairs of maps out of E|_{S₁} and E|_{S₂} that agree over E|_{S₀} by an invertible cell. So the comparison map is invertible: take Z to be the pushout, and use the two uniquenesses. ∎
4. *Transport facts used.* (tr-nat) holds because α is a map over X and pullback commutes with the comma. Nothing else is used.

## 2. (C2), K §§2–4

1. *The ends of B ⊗ I are B and B.* This is K §2, via T_X, the right adjoint to evaluation at 1, glued by (DESC-lax) at the cartesian variance.
   - Directed Yoneda: p ↓ X is the free algebra, so pseudo-morphisms out of it are maps over X.
   - (tr-lift): N3.
2. *The collage presentation.* (COLL′) holds, K(H_T) ≃ T for every T → I (N2). The bifibration half H ≃ H_{K(H)} is K §2, and its gluing is (DESC-lax).
3. *Crossings of the cylinder.* K's (3): H_{B⊗I} ≃ [I, B] ×_{t,B,s} [I, B]. The check confirms this, given step 2.
4. *Splitting a crossing in P.* K §3, (4)–(6).
   - The lifting fact (5) is the Lemma of N3, applied in 𝒦(W, –).
   - Closure of distinguished cells under composites (the check's F3) is N3 §3.
5. *The universal property.* K §4.
   - Lemma N (F5) is replaced: N_λ(z) is α applied to the naturality cell of (e, u) in p ↓ X, built from N_u(z). α preserves invertible cells, so no certificate and no test at points is needed.
   - (tr-cc) is N3 §3. (INV-fac) is a cell rule.
   - The map out of P uses step 2. The pushout M and the collapse test use only path induction.
   - Result: c is the localisation at N_θ(d), and it is epi. ∎

K §5, the fibrewise form of C2 with the test at generic points, is **not** carried over. (U) does not need it (K's dependency check, confirmed by the check).

## 3. (U), K §§6–7

1. *Epis propagate* (K §6).
   - The composite E ⊗ K ⊗ I → P_K ⊗ I → P_{K⊗I} is c_{K⊗I}.
   - Its second map is (C2) at the base-changed fibration. The pullback of an algebra is an algebra.
   - Epis are closed under – ⊗ I, composites and pushouts. Pushouts of the P_K are handled by (U1).
   - The presentation Dⁿ⁺¹ = (Dⁿ ⊗ I) ⊔_{Dⁿ⊗∂I} ∂I is the defining pushout (F6). So c_v is epi at every Dᵈ⁻¹ and ∂Dᵈ⁻¹.
2. *The comparison* (K §7).
   - Present S by attaching the variables of Γ one at a time, each attachment a pushout along the fold (descent-from-algebras §3.2, "the general row").
   - At each step, (U1) gives the new datum of a map G → Z: a path on P_v between r_x pr_E and r_y E_v, relative to the boundary. For colim_Γ[E] the datum is the same path precomposed with c_v.
   - By step 1, restriction along c_v is an equivalence on those path spaces.
   - Transport along an invertible cocone cell is an equivalence: by the invertible cell α·ρ and the unit a ((tr-comp) with inverse).
   - So the comparison is invertible. ∎

The cartesian statement is the total dual, and it needs both variances of (DESC-po) and (DESC-lax).

## 4. What it gives in `wanted-results.md` §3

| Row | Through | Status |
|---|---|---|
| **Coproducts are stable under pullback** | (U1) over 2 = ⊤ ⊔ ⊤. Any map X → 2 is a fibration, with α = 1, because [I, 2] ≃ 2 (2 is a set: disjointness and trivial endo-homs, by (coll) as a lemma). For X → A ⊔ B, compose with A ⊔ B → 2. Then (U1) gives X ≃ X₀ ⊔ X₁, and X₀ = X ×_{A⊔B} A by (U1) for A ⊔ B → 2 itself | **yes** |
| **A family over a colimit is given piece by piece, with its total space** | Gluing is (DESC-po) itself. That the total space is the colimit of the pieces is (U1) for pushouts, and (U) for coequalisers and cell attachments | **yes for the total space** (the gluing needs no universality) |
| **ΩS¹ ≃ ℤ** | Encode–decode with the cover glued by (DESC-po) over S¹ = coeq(1, 1), fibre ℤ, transport +1. Its total space is the coequaliser of ℤ ⇇ ℤ along 1 and +1 by (U) at index dimension 1, and that coequaliser is contractible (a helix). The rest is transport | **yes**, for the contractibility of the total space |
| **(J2), joins** | A ∗ B = A ⊔_{A×B} B is a pseudo pushout. Encode–decode needs the total space of the code family over the join to be the pushout of the totals, which is (U1). The connectivity estimate then runs on pushouts of totals | **yes** |
| **Quotients of sets are effective** | *Corrected 2026-12-23* (`yoneda-kan-and-quotients.md` §1): (U) gives the total space over the untruncated coequaliser only. For decidable relations, `descent-and-what-it-gives.md` §3.9, with no descent. In general it needs (DESC-trunc) | **decidable: yes; general: no** |
| Disjoint coproducts, 0 ≠ 1, ℕ/ℤ/Bool sets | (coll) as a lemma (N2); no universality | not through (U) |
| Finite sets and BAut(F) classify | gluing and univalence; (U1) only in the step "a map into BAut(F) is a family", for total spaces over the cells of a presentation | partly |
| Yoneda; left Kan extension is the Kan extension | `yoneda-kan-and-quotients.md` §§2–3: Yoneda from the data alone; Kan from (U1)⁻ and a localisation | **yes** (Kan modulo one unwinding) |

**What serves what.**
- Every "yes" above uses (U1), or (U) at index dimension ≤ 1. (U1) needs only §1: (DESC-po), (DESC-lax), and α as a map.
- **(C2) and §3 at index dimension ≥ 2 serve no row of the list.** The only candidates are the Kan-extension and Yoneda rows, and their need is not established.
- So the expensive part (C2, with N2, N3, (gen) and (img)) is needed only if a wanted result glues over a lax colimit of index dimension ≥ 2. None is on the list now. I stop there, as asked.
- The cheap part, §1, is needed by four rows: stability of coproducts, total spaces of glued families, ΩS¹ and (J2).
