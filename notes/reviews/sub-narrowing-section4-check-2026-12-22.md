# Independent check of §4 of the SUB-narrowing review: `linv_p` from FULL, SUB cut to the k-cores

*2026-12-22, ledger S64(c⁗)(ix). By "Check kernel derivations and research answers". Subject: `reviews/sub-narrowing-plan-check-2026-12-22.md` §4 (PR 2232). By hand, argument level, against spec §§3.2, 3.9, 6.8, 6.9, 9.1, 9.3 and `truncation-of-initial-models.md`.*

## Verdict

**§4's rules are right: the definition, intro, reader, entailments, the INIT entries and the transfer in Proposition B.1 all work. But the claim "no use of a finite-level profile of SUB is left" is false. There is one use, in the proof of (T-init) for a free sort marked `linv_p`. It does not transfer to V_d. So the spec change should not be made as proposed until that case has another proof (G1). Everything else can go in.**

| Question | Answer |
|---|---|
| The definition by V_d(C) | **Right.** It is the d-dimensional form of Inv(Y), already a spec instance (§6.8). |
| Intro and reader | **Right.** The reader is derived through (FULL-mark) at points and (S-conj), like (OBJ-k). |
| Entailments | **Right.** |
| INIT carrier: source, target clause, base parts | **Right**, with one precision (P1): V_d preserves pseudo limits, not lax ones. The same holds for today's Sub(–; π_d), so this is not a regression. |
| Transfer in Proposition B.1 | **Right**, and simpler: (FULL-lift) needs no premise |
| Every current use of the dropped profiles covered | **No: one gap, G1** (T-init, free `linv_p` sort). The others are covered, including the truncation and descent lemmas. |
| Rule count | As claimed: SUB-mark and the level premises go, nothing is added except one `lim` clause, which replaces one. |

## 1. Definition, intro and reader

- *The definition.* V_d(C) = Full([⟦Dᵈ⟧, C]; θ. (λ ∘ θ) inv) is a legal FULL. Its body is a cell term in the point θ alone, as for Inv(Y) := Full([⟦D¹⟧, Y]; x. (λ ∘ x) inv), which is the case d = 1.
  - SUB's level marks are read at domain ⊤ (SUB-mark, and the term hook's "α's domain is ⊤"). FULL reads at points. Points of the lax cotensor are exactly the d-cells of 𝒦(⊤, C). So the two definitions read the same cells.
  - Over a base, the points of [⟦Dᵈ⟧, X] ×_{[⟦Dᵈ⟧, B]} V_d(B) are a d-cell u of X, an inv d-cell v of B, and an inv comparison from q(u) to v (pseudo pullback). This is the same as "u ▹ p_X inv", by (S-conj). So the meaning of spec §9.3 is kept.
- *Intro.* FULL-uni's premise is a mark judgment at a generic point, and it may be met by evidence (§6.8). This is (LINV-intro-rel)'s premise.
- *Reader.* I checked each step.
  1. q ∘ û names q(u) up to the cotensor's β. So FULL-uni at ⊤ gives the point v of V_d(B), with its premise by (S-conj).
  2. The pullback gives w.
  3. s_d ∘ w ; ι matches (FULL-mark)'s pattern "u ; v with v = ι". So λ ∘ ι s_d w is inv.
  4. ε_d ▹ w is an inv 1-cell of [⟦Dᵈ⟧, X] from ι s_d w to û. Whiskered by λ, it is an inv cylinder between the named cells. So u is inv by (S-conj).

  This is exactly the shape of the admissibility proof of (OBJ-k) (spec §3.3), with (FULL-mark) in place of (SUB-tail). So `groupoid-core.md` §1.26's remark that "(OBJ-low) is not admissible from the datum" applies to the SUB datum without SUB-mark, not to this one.
- *Entailments.* grpd_1 ⇒ linv_p: FULL-uni at 1, with premise λ ∘ w inv by (OBJ-1), since it is a cell of level ≥ 1 into C. linv_p ⇒ linv_{p′}: forget entries. Right.

## 2. INIT entries and Proposition B.1

- *Source.* A finite limit of a lax cotensor of X by a fixed shape and of fixed objects. So it is `lim`, hence `acc`. Right.
- *Target.* V_d(X) needs a `lim` clause for this one FULL. It replaces the clause for Sub(F; π) at finite profiles, and Sub(F; k-core) stays.
  - *Covariance:* V_d(f) := ⟨[Dᵈ, f] ∘ ι⟩, with FULL-uni's ε as the naturality cell that fills the boundary slot in Δ^→. This is the analogue of SUB-uni's ε_{h∘ι} (spec §9.3's parenthesis).
  - *Accessibility:* as claimed. It is at the same level as the existing sketch for Sub, `grpd-datum.md` §7.1.
- **P1. "Preserves limits" holds for pseudo limits only.**
  - Take d = 1 and the lax cotensor [⟦D¹⟧, A], which the `lim` grammar allows.
  - The points of V_1([⟦D¹⟧, A]) are the *invertible* lax squares (u, v, θ): u, v and θ all inv, between any arrows.
  - The points of [⟦D¹⟧, V_1(A)] are the lax squares with arbitrary θ between *invertible* arrows.
  - These are different objects.
  - The same computation applies to today's Sub(–; π_d), whose (d + 1)-level mixed cells are unrestricted. So this is a correction to both wordings, not an objection to §4: spec §9.3's parenthesis "Sub(–; π) … preserves limits" should say pseudo (conical) limits. Whoever makes the change should check that BREP's soundness argument uses only those. I believe it does: limits of models are formed sortwise.
- *Base parts.* π₂, and the pullback's own cell for ε_d. Same as now. Right.
- *Proposition B.1.* In Lemma D, strength of rec_σ at s_d compares two maps into V_d(A) whose ι-images are joined by an inv cell, built from the ε's and β. (FULL-lift) lifts it with no premise, and the lift is inv by (LIFT-inv). Strength at ε_d is β on a cell body, as now. Right, and simpler than (SUB-cons), which needs e inv as a premise.
- *Generic model.* Spec §9.3's paragraph "Generic model" goes through with FULL-uni at ⟨π₁⟩ in place of SUB-uni. Its premise is the same mark judgment at the generic point.
- *Scope.* The note on (INIT-lax) stays. Right.

## 3. Uses of the dropped profiles

What I searched: the spec, and the notes outside `archive/` and `conjectures/`, for `Sub(`, `[inv]`, `π_d`, "p-low core" and `linv`. This list repeats §1 of the review for the k-core uses.

| Use | Profile | Covered? |
|---|---|---|
| `grpd_k` datum, (OBJ-k), (GRPD-intro), (SUB-tail), gap-mark targets | k-cores | kept |
| (T-hom-pt) (`rule-replacements.md` Part B) | (n+1)-core | kept |
| (DESC-tr) (`archive/truncation-descent-derivation.md`) | core | kept |
| (O-colim), (O-init-g) | k-cores | kept |
| Truncation (`trunc n` ⇒ `grpd_{n+1}`, ⋆^{≤n}) | k-cores | kept |
| `linv_p` datum, use rule, entailments, generic model | p-low core / π_d | by V_d (§§1–2) |
| `truncation-of-initial-models.md` §5, the 𝒫′ examples ("SUB-uni makes it `linv_2`") | p-low core | by FULL-uni, the same premise |
| Chapter 8 gap-mark target, L-× | marks only | unaffected |
| `truncation-from-homs.md` §9.3, "the core of W is Sub(W; {1}, 2)" | finite profile | a semantic remark, not a rule use |
| Sub(L; [inv]; ∅), the locally full sub-object on equivalences | finite profile | an instance with no use found |
| **(T-init) for a free sort marked `linv_p`** (`truncation-of-initial-models.md` §2(d)) | **p-low core as a model** | **No: G1** |

**G1. The retract argument in (T-init) needs the p-low core as an object.**
- *What the proof does.* Δ° is Δ with the marks on free sorts dropped. To show μΔ° is a model of Δ, (d) makes the p-low core Sub(μΔ°; lp) a Δ°-model. It applies SUB-uni on each summand A_j × (Sub X)^{k_j} and uses SUB-mark for its cells at ⊤. Initiality then gives μΔ° → Sub(μΔ°; lp), and so the `linv_p` datum.
- *Why it does not transfer.* The argument needs *an object Q that carries `linv_p` and is a model*. V_d(μΔ°) is a full sub-object of the cotensor [⟦Dᵈ⟧, μΔ°]. It is closed under the pointwise operations, but initiality then only gives μΔ° → V_d(μΔ°), which sends points to degenerate d-cells. That says nothing about the d-cells of μΔ° itself. No other object with the low cells inverted is available: the core would need the parameters' arrows inv, and they are only `linv_p`.
- *Effect.* Without a new proof, (T-init)'s clause "if X_i carries … `linv_p`, so does every parameter …" loses its proof for p ≥ 2.
- *Candidate repair, to attempt.*
  - Use the explicit form of μΔ° from §3 of that note: sums of products of parameters and the groupoids F_k, and nested μ.
  - Give the V_d datum closure clauses for those formers, as data:
    - for finite products, V_d preserves pseudo products;
    - for coproducts, a d-cell at ⊤ of A ⊔ B lies in one summand, which is DESC's disjointness and universality applied to the connected Dᵈ;
    - for nested μ, recursion.
  - These are the sharper `linv_p` clauses that spec §3.2 calls "sound on paper but not part of the decision procedure". They would be lemmas, not rules. Whether all three can be derived is open. Each needs a proof.

## 4. Recommendation

- Make the change except for SUB's restriction, or make all of it with (T-init)'s `linv_p` clause marked "proof pending (G1)".
  - Per standard 1, G1 is a reason to attempt the repair, not to drop §4.
  - The repair is the owner's next step. If it fails, the fallback is to keep the profiles π_d alongside the k-cores: SUB-mark stays, but V_d still defines the mark.
- With the change, also:
  - fix P1's wording in spec §9.3 for both Sub and V_d;
  - narrow `Binder/Sub` in Agda, or note that it encodes a superset (standard 9).

## 5. Items and owners

- G1, P1 and the spec change: "Get the groupoid core by comprehension".
- The Agda mirror: the same thread, through the Agda work it already owns.
