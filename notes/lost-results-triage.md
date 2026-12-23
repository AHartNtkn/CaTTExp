# The results lost with the fibration types, sorted

*2026-12-23, "Settle the kernel mark judgment", at the coordinator's request. Read in `reviews/descent-finite-colimits-check-2026-12-23.md`; its fixes F8, F10–F12 are applied. The 48 entries that `derived-rules.toml` lost when the fibration types left (PR 2848; the old file is `git show 6976c663^:notes/derived-rules.toml`), each marked as one of:*
- **derived**, with its proof, and whether that proof has been read;
- **wanted, open**, with an owner;
- **not wanted**: no wanted result uses it. Wanted results are ΩS¹ ≃ ℤ, coproducts, quotients, the Yoneda lemma and Kan extensions, and the ones they use. It can be reopened if one turns out to need it.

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
| tr-ps (transport along an invertible cell is invertible) | from (tr-comp) at c and c⁻¹, and tr at an identity, which is a | this note, §5 | unread |
| tr-comp (transport along a composite) | α ∘ Tα ≡ α ∘ μ, the associativity lemma | `reviews/descent-from-algebras-second-check-2026-12-23.md` §1; this note, §5 | the lemma is read, the step is not |
| tr-nat (naturality of transport in the base) | α is a map, so whiskering | this note, §5 | unread |
| tr-map (maps of fibrations commute with transport) | the comparison j of a map of fibrations | this note, §5 | unread |
| homs of a suspension | the encode–decode lemma | `descent-and-what-it-gives.md` §4.4; `homs-of-glued-objects.md` | the homs note is read (correct, with H1 and H2); the restatement is not |
| coproducts are universal (U-⊔) | coproducts stable under pullback | `descent-and-what-it-gives.md` §4.11 | unread |
| T-init (ℕ, ℤ and Bool are sets) | encode–decode | `descent-and-what-it-gives.md` §4.7 | unread |
| O-pd | derived again | `descent-and-what-it-gives.md` §4.5 | checked there (F11) |
| O-init-g, O-colim at k = 1 | proved inline by recursion into the core; used by ΩS¹ ≃ ℤ (step 6), "ℕ is a set" and quotients | `descent-and-what-it-gives.md` §§4.1, 4.7, 4.10 | unread as separate lemmas (F11) |
| (DESC-univ), three proposals | Lemma U at indices whose cells are labelled and of dimension ≤ 1 | `descent-universality-and-circle.md` §1, `descent-finite-colimits.md` §3 | unread. At any marking it is (U-lax) of `universality-new-kernel.md` §5: the lax colimit with the mixed cells inverted (statement checked; (C2) and the collage lemma wait on a reading, "Extend classifiers and fibration colimits"). A wanted result uses it at the cartesian variance: the Kan extension argument, step 3 of `yoneda-kan-and-quotients.md` §3, proves its instance through (U1)⁻ (F12) |
| DESC-tr | from finite descent and INIT | `truncation-descent-derivation.md`, checked under the old rules | it uses only descent at finite indices, now `descent-finite-colimits.md`. Not needed by a wanted result, since quotients by any equivalence relation are effective without it (`descent-and-what-it-gives.md` §4.10). Reread only if something needs it |

§2's proofs other than §5 are unread; readers requested from the coordinator. §5 is read (F10). The transport lines are short, and are given in §5 below.

## 3. Absorbed into the rule

| Old entry | Where it is now |
|---|---|
| descent for all maps | (DESC) at T = →, where e is any map |
| DESC-cc (the comparison cells of descent) | the cell ζ in the type of (DESC), and σ in its levels |

## 4. Not wanted

| Old entries | Why |
|---|---|
| EQ-pt, INV-pt, GLB, Lemma GM, cells over a groupoid, Theorem C and C° | tests at a generic point ⊤ → W. Their forms over the core return (EQ-pt over the core is (E′), sheet §6). No wanted result needs the generic-point forms. The model of `without-fibration-types.md` §3 shows they do not follow from the rules without descent; whether (DESC) gives them back is not asked, since nothing needs them |
| CORE-tail (last gap), CORE-grpd, CORE-tail, k-cores T_k, Lemma V | Core(Y) is a groupoid and the k-cores are derived again over the full image (sheet §6, §11 "The groupoid core and the k-cores"). These entries were the old proofs |
| k-core-inputs Lemma 1, Lemmas 3–5; closure of dist and cc; certificate for groupoidal bases | certificates for the removed fibration types. Their content, base change and limits of fibrations, is (base-change) and limit terms |
| (CONN) from (GLB) on the right | a proposal to remove (CONN) using (GLB), which is gone |
| LOC-fib, pushouts in Fib(C) | the Kan extension argument (`yoneda-kan-and-quotients.md` §3) uses universality at the cartesian variance and localisation as a finite pushout, not (LOC-fib), and its step 3 proves the instance it needs through (U1)⁻ (F12). Nothing else wanted uses it |
| T-hom-pt; O-colim and O-init-g above k = 1 | h-level closure facts. The wanted ones (ℕ, ℤ, Bool, paths in a graph are sets) are proved directly by encode–decode (`descent-and-what-it-gives.md` §§4.7–4.8) |
| Lemmas D⁺, D⁻ | a test over Core(W), which no wanted result uses (F11) |
| Lemma A1, use_k (every gap), source (groupoid on the left), target | invertibility at inner gaps, proved through tests at points. The sheet keeps the last-gap forms. Whether the inner forms are wanted is S108 (d), owned by "Check the strict inner interchange proof" and "Verify the repaired inner interchange proof" |

## 5. The transport lines (for §2)

Let F : Fib(X), with tr_c := α ∘ ⟨pr_E, ĉ ∘ pr_B⟩ (sheet §11).

- **tr at an identity.** For c = 1_{c₀}, ĉ ≡ η ∘ c₀ by a cell of type ≡, so tr_1 ≡ α ∘ η ∘ pr_E, which a joins to the identity. It lies over B by t (F10).
- **tr-comp.** For c : c₀ ⇒ c₁ and c′ : c₁ ⇒ c₂, the transpose of c ; c′ is μ ∘ ⟨ĉ, ĉ′⟩. So tr_{c;c′} = α ∘ μ applied to (e, ĉ, ĉ′), and tr_{c′} ∘ tr_c = α ∘ Tα applied to the same. The associativity lemma α ∘ Tα ≡ α ∘ μ (second check §1, from i) joins them.
- **tr-ps.** If c is invertible, with inverse c⁻¹, tr-comp and tr at an identity give tr_{c⁻¹} ∘ tr_c ≅ tr_{1} ≅ 1, and the other way round. So tr_c is invertible. This uses that tr respects cells of type ≡ between cells c ≡ c′, which holds since tr is a term in ĉ (F10).
- **tr-nat.** For g : B′ → B, tr_{c ∘ g} = tr_c ∘ g*: the transpose of c ∘ g is ĉ ∘ g, and the composite α ∘ ⟨pr_E, ĉ ∘ g ∘ pr_{B′}⟩ is tr_c whiskered by g. So tr_{c∘g} ≅ g*(tr_c) by a cell of type ≡ built from the β-cells of the pullbacks, not an equation (F10).
- **tr-map.** For a map of fibrations h over b, with its comparison j : Inv(α′ ∘ T_b h ⇒ h ∘ α), j at ⟨pr_E, ĉ ∘ pr_B⟩ is an invertible cell tr′_{b c} ∘ h ≅ h ∘ tr_c.
