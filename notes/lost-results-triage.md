# The results lost with the fibration types, sorted

*2026-12-23, "Settle the kernel mark judgment", at the coordinator's request. Read in `reviews/descent-finite-colimits-check-2026-12-23.md`; its fixes F8, F10–F12 are applied. The 48 entries that `derived-rules.toml` lost when the fibration types left (PR 2848; the old file is `git show 6976c663^:notes/derived-rules.toml`), each marked as one of:*
- **derived**, with its proof, and whether that proof has been read;
- **wanted, open**, with an owner;
- **not wanted**: no wanted result uses it. The first version tested against ΩS¹ ≃ ℤ, coproducts, quotients, the Yoneda lemma and Kan extensions only. §4 is now tested against `wanted-results.md`, and five entries changed (`reviews/lost-results-triage-check-2026-12-23.md`).

*Descent is the one rule (DESC) of the sheet §7. A result is moved back to the sheet's §11 only once its proof has been read.*

## 1. Derived again, proof read: moved back to the sheet's §11

| Old entry | Now | Proof | Read |
|---|---|---|---|
| transport | (tr) | `descent-from-algebras.md` §2.2 | two readings |
| tr-cc | (tr-cc) | same, §2.2 | two readings |
| base-change certificate | (base-change) | same, §2.3 | two readings |
| DJ-cocart_L | (DJ-cocart_L), the free fibration | same, §2.1 | two readings |
| DJ-sec | (DJ-sec_L) | same, §2.5 | two readings |
| DJ-uni | (DJ-uni_L) | same, §2.5 | two readings |

## 2. Derived again, proof not yet read

| Old entry | Now | Proof | Status |
|---|---|---|---|
| tr-ps (transport along an invertible cell is invertible) | from (tr-comp) at c and c⁻¹, and tr at an identity, which is a | this note, §5 | read (`reviews/lost-results-triage-check-first-half-2026-12-23.md`) |
| tr-comp (transport along a composite) | α ∘ Tα ≡ α ∘ μ, the associativity lemma | `reviews/descent-from-algebras-second-check-2026-12-23.md` §1; this note, §5 | read, with P1 |
| tr-nat (naturality of transport in the base) | α is a map, so whiskering | this note, §5 | read (`reviews/lost-results-triage-check-first-half-2026-12-23.md`) |
| tr-map (maps of fibrations commute with transport) | the comparison j of a map of fibrations | this note, §5 | read (`reviews/lost-results-triage-check-first-half-2026-12-23.md`) |
| homs of a suspension | the encode–decode lemma | `descent-and-what-it-gives.md` §4.4; `archive/homs-of-glued-objects.md` | read, with P6 (the invertible map is named) |
| coproducts are universal (U-⊔) | coproducts stable under pullback | `descent-and-what-it-gives.md` §4.11 | read; the step for X → A ⊔ B (P5) is added there |
| T-init: initial models of operations K × ∏[A_j, X] are `trunc n` when the K are (lists, trees, ℕ, Bool); ℤ separately | recursion into the locus of trivial spheres | `descent-and-what-it-gives.md` §4.7, with P7 (ℤ) and the Proposition of P8 | read (P8 read by this thread, with three precisions there). An operation labelled `inv` other than ℤ's, and parameters that are not groupoids, are not covered. T-coprod, and lists and finite trees over n-categories that are not groupoids: `lost-results-still-wanted.md` §3, unread |
| O-pd | derived again | `descent-and-what-it-gives.md` §4.5 | checked there (F11) |
| O-init-g, O-colim at k = 1 | proved by recursion into the core; used by ΩS¹ ≃ ℤ (step 6), "ℕ is a set" and quotients | `descent-and-what-it-gives.md` §§4.1, 4.7, 4.10; as a lemma with its conditions, `lost-results-still-wanted.md` §1 | **read**, right (triage check §1) |
| (DESC-univ), three proposals | Lemma U, iterated, when every index cell is labelled, in every dimension. With unlabelled cells the comparison is a localisation, (U-lax) | `descent-and-what-it-gives.md` §5; `universality-new-kernel.md` §§1, 5 | **read**, right with every cell labelled (triage check §1). (U-lax): statement checked (`reviews/u-lax-check-2026-12-23.md`); (C2) and the collage lemma wait on a reading ("Extend classifiers and fibration colimits"). Used at the cartesian variance by the Kan extension argument (F12) |
| DESC-tr | Theorem 4 of `wanted-rows-second-batch.md` §5.1, from the classifiers | there | read there. The archived derivation is not needed |
| T-hom-pt | an object is an n-category if its homs over the core are (n−1)-categories | `wanted-rows-derivations.md` §4 | **read**, right after a repair |
| EQ-pt and INV-pt, over the core | from (gen) | `wanted-results.md` §2, Propositions 1 and 2 | **read** |
| O-colim, O-init-g above k = 1 | an initial model of (∞,k)-categories is one | `lost-results-still-wanted.md` §1 | unread |
| LOC-fib, pushouts in Fib(C) | colimits and localisations of families are computed fibre by fibre | `lost-results-still-wanted.md` §2 | unread |

§5 and the first half of §2 are read (`reviews/lost-results-triage-check-first-half-2026-12-23.md`, P1–P8, applied). The rest is read in `reviews/lost-results-triage-check-2026-12-23.md`, except where a row says unread. The transport lines are short, and are given in §5 below.

**Also derived again, read:** Lemma A1 at every position and the source clause with the groupoid on the right (`groupoid-on-the-right.md`, without tests at points). They were in §4 before.

## 3. Absorbed into the rule

| Old entry | Where it is now |
|---|---|
| descent for all maps | (DESC) at T = →, where e is any map |
| DESC-cc (the comparison cells of descent) | the cell ζ in the type of (DESC), and σ in its levels |

## 4. Not wanted

| Old entries | Why |
|---|---|
| EQ-pt and INV-pt at a generic point, GLB, Lemma GM, cells over a groupoid, Theorem C and C° | tests at a generic point ⊤ → W. Their forms over the core return (§2). No wanted result needs the generic-point forms. The model of `without-fibration-types.md` §3 shows they do not follow from the rules without descent; whether (DESC) gives them back is not asked, since nothing needs them |
| CORE-tail (last gap), CORE-grpd, CORE-tail, k-cores T_k, Lemma V | Core(Y) is a groupoid and the k-cores are derived again over the full image (sheet §8, §11 "The groupoid core and the k-cores"). These entries were the old proofs |
| k-core-inputs Lemma 1, Lemmas 3–5; closure of dist and cc; certificate for groupoidal bases | certificates for the removed fibration types. Their content, base change and limits of fibrations, is (base-change) and limit terms |
| (CONN) from (GLB) on the right | a proposal to remove (CONN) using (GLB), which is gone |
| Lemmas D⁺, D⁻ | a test over Core(W), which no wanted result uses (F11) |
| use_k (every gap), target | invertibility at inner gaps, proved through tests at points. The sheet keeps the last-gap forms. Whether the inner forms are wanted is S108 (d), owned by "Check the strict inner interchange proof" and "Verify the repaired inner interchange proof" |

## 5. The transport lines (for §2)

Let F : Fib(X), with tr_c := α ∘ ⟨pr_E, ĉ ∘ pr_B⟩ (sheet §11).

- **tr at an identity.** For c = 1_{c₀}, ĉ ≡ η ∘ c₀ by a cell of type ≡, so tr_1 ≡ α ∘ η ∘ pr_E, which a joins to the identity. It lies over B by t (F10).
- **tr-comp.** For c : c₀ ⇒ c₁ and c′ : c₁ ⇒ c₂, the transpose of c ; c′ is μ ∘ ⟨ĉ, ĉ′⟩. So tr_{c;c′} = α ∘ μ applied to (e, ĉ, ĉ′), and tr_{c′} ∘ tr_c = α ∘ Tα applied to the same. The associativity lemma α ∘ Tα ≡ α ∘ μ (second check §1, from i) joins them. The cell lies over B: the associativity cell m = α · (μ · Tρ) has the family of 1-cells (ℓ_f, 1, 1), whose component in X is an identity, so p · m is the comparison from o, and pairing with pr_B gives a cell over B (P1).
- **tr-ps.** If c is invertible, with inverse c⁻¹, tr-comp and tr at an identity give tr_{c⁻¹} ∘ tr_c ≅ tr_{1} ≅ 1, and the other way round. So tr_c is invertible. This uses that tr respects cells of type ≡ between cells c ≡ c′, which holds since tr is a term in ĉ (F10).
- **tr-nat.** For g : B′ → B, tr_{c ∘ g} = tr_c ∘ g*: the transpose of c ∘ g is ĉ ∘ g, and the composite α ∘ ⟨pr_E, ĉ ∘ g ∘ pr_{B′}⟩ is tr_c whiskered by g. So tr_{c∘g} ≅ g*(tr_c) by a cell of type ≡ built from the β-cells of the pullbacks, not an equation (F10). *Change of base (P3):* for E over X′, φ : X → X′ and c : c₀ ⇒ c₁ between maps B → X, tr_c(φ*E) ≅ tr_{φ·c}(E), because α_{φ*E} = ⟨cod, α ∘ T_φ⟩ and T_φ sends (e, ĉ) to (e, [⟦D¹⟧, φ] ∘ ĉ), the transpose of φ · c; the β-cells of the pullback do the rest.
- **tr-map.** For a map of fibrations h over b, with its comparison j : Inv(α′ ∘ T_b h ⇒ h ∘ α), j at ⟨pr_E, ĉ ∘ pr_B⟩ is an invertible cell tr′_{b c} ∘ h ≅ h ∘ tr_c. *Cells (P4):* a k-cell θ between maps of fibrations over b is a map of fibrations θ̂ : E → V_k(E′). The transport of V_k(E′) is that of E′ pointwise, and V_k commutes with pullback, so the statement for θ̂ gives an invertible cell between tr′_{bc} · c₀*θ and c₁*θ · tr_c, restricting on the boundary of θ to the cells for the boundary. The entry σ at level k of (DESC) is typed with this.
- **Cells between cells (P2).** For φ : c ⇛ c′ between cells c, c′ : c₀ ⇒ c₁, (1, 1, φ) is a 1-cell from (e, ĉ) to (e, ĉ′) of T E, and α of it is tr_φ : tr_c ⇒ tr_{c′} over B; higher cells go the same way by the collapse Dᵏ ⊗ D¹ → D^{k+1}. An invertible φ gives an invertible tr_φ. So tr is a map from cells c₀ ⇒ c₁ to maps c₀*E → c₁*E over B, at every dimension.
- **Cartesian variance.** Every line holds for cartesian fibrations, by the duality that reverses cells of every dimension, which turns p ↓ X into X ↓ p.
