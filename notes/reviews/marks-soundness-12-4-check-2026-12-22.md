# Check of marks-soundness §12.4 (the clauses of §3 in C), and of dinv, dλ, dρ in spec §3.7

*Thread "Verify the repaired inner interchange proof", 2026-12-22, for "Settle the kernel mark judgment". By argument. The two cited statements were read in the arXiv sources of Campion 2311.00205 and Ozornova–Rovelli–Walde 2603.11005.*

## 0. Verdict

**§12.4 holds.** Both citations left open (F1_C and the exponential ideal) are confirmed below with exact places. One justification was wrong and is repaired (F3_C), and two names or uses are corrected. What remains relative is §38's model on the C side. dinv, dλ and dρ are sound; one sentence about terms is corrected.

| | What | Result |
|---|---|---|
| F1_C | an invertible n-cell factors through q_n in C | **confirmed**, essentially uniquely |
| F3_C | Gray products of shapes are strict in C | **holds, for another reason**: Cor. 3.5 is about *flagged* categories, not about C |
| F4_C | Cat_{k−1} is an exponential ideal in C | **confirmed**, Cor. 3.15. It is not the atom criterion F4 |
| (OBJ-k) | "no gap: holds by definition" | uses the exponential ideal too |
| dinv, dλ, dρ | sound in both readings | yes. "Adds no term" is corrected |

## 1. The citations

**C.** Campion, Def. 1.27 and the example after it: Cat_ω is the localisation of Cat_ω^inc, the flagged (∞,∞)-categories, at all Rezk maps Σʳ(I → [0]). It is the limit of the Cat_n along the forgetful functors, "the ∞-category of (∞,∞)-categories (with inductive equivalences)". This is ORW's Cat^R_∞, the limit along the core functors.

**F1_C.** ORW §5, "Coinductive isomorphisms", works in Cat^R_∞. The proof that every isomorphism is a coinductive isomorphism says: an isomorphism f of dimension n + 1 "factors (uniquely) through" ΣⁿD¹ → Σⁿ∗. That map is q_{n+1}. The reason is the completeness condition in their preliminaries: every invertible (n+1)-arrow arises uniquely from an identification of its ends. An arrow of C is an arrow of some finite stage C_d, and C_d is univalent. The converse holds because identities are invertible and functors preserve that. So F1_C holds as an "iff", not only in the direction §3 uses.

**F2_C.** This needs no pasting argument. An invertible cell is an isomorphism in a hom category, and isomorphisms are closed under composition. Composition along a lower cell is a functor, so it preserves them.

**F3_C.** §12.4 says that Cor. 3.5 is a statement "before coinductive completion", so that it holds in C. But Cor. 3.5 is about Cat_ω^inc, where `inc` marks the flagged, Rezk-**in**complete objects. It is not yet a statement about C. The missing step:
1. The reflection Cat_ω^inc → Cat_ω is strong monoidal (Cor. 3.15 with R = 0).
2. A strongly loop-free Steiner complex is gaunt: a free strict ω-category has no invertible cells but identities. So its nerve is already Rezk complete, and the reflection fixes it.

Hence the embedding of the strongly loop-free complexes in C is strong monoidal, on all strict maps between them. This includes Dᵐ ⊗ q_k, which is the map Lemma 2.1 needs. The same step is needed before F3 in §2 passes to the coinductive theory.

**The exponential ideal ("F4_C").** Cor. 3.15, with the constant multi-level ω on [k−1] and R = 0, says that Cat_{k−1} is an exponential ideal in Cat_ω^inc. C is one too, so homs from an object of C into an object of C are the same in both. So Cat_{k−1} is an exponential ideal in C. The tensor is biclosed and Thm 3.14 treats both variables, so this covers Fun^lax and Fun^oplax. This is a different statement from F4, the atom criterion. §3 never uses F4 in C, so I call the ideal property F5.

## 2. The clauses

- **Lemma 2.1.** e = e′ ∘ q_k by F1_C, and Dᵐ ⊗ q_k is strict by F3_C. Its target has dimension m + k − 1, so the top atom goes to an identity. Holds.
- **(INV-fac), (INV⇒PS), (PS-fac).** Lemma 2.1, associativity of the Gray composition, and reading (A) at the block before xⱼ. No completeness enters elsewhere. Hold.
- **(INV-obj).** Equivalence 1-cells compose. Completeness of the object space of 𝒱 is not used. Holds.
- **(OP-inv), (OP-ps).** The decomposition into atoms is in a strict Steiner category, whose nerve is in C by F3_C. A functor keeps the composite up to an invertible cell. For (OP-ps) the shape is Dᵐ ⊗ ν(λU), again strict. Hold.
- **(COH-inv).** The filler lies in a contractible fibre that contains an identity. Being an identity is preserved by every functor. Holds given §38's model.
- **(OBJ-k).** The reading says that the cells of hom-dimension ≥ k of **every** 𝒱(W, C) are invertible. The datum gives C ∈ Cat_{k−1}, which is the case W = ⊤, and F5 gives the other W. So F5 is used without a gap as well. At a gap it is used once more, after currying. Holds in both cases.
  - *The datum.* s_C and ε_C make C a retract of C^{≃k} up to equivalence, and Cat_{k−1} is reflective in C, so C ∈ Cat_{k−1}. Conversely, if C ∈ Cat_{k−1}, its core inclusion is an equivalence. No completeness.
- **(OBJ-seg).** (OBJ-k) for the block, then Lemma 2.1. Holds.
- **(mark), (CST), (HEAD), (opq-mark).** Condition (a), given §38's fillers.
- **(DES), (DES-inv).** By F1_C, t is an identity up to an identification of its ends, so an inverse and invertible witnesses exist, and any one-sided inverse is equivalent to it. Holds.

I found no hidden use of Lemma T ⇒ or of coinductive completeness in any clause.

## 3. dinv, dλ, dρ (spec §3.7)

**Sound in C and in the coinductive theory.** In inv(t; s, s′, l, r; e_l, e_r) the cells l and r are invertible, so s and s′ are one-sided inverses of an invertible cell, and s ≅ s ; t ; s′ ≅ s′. Hence both are invertible. For the other forms it is (DES) and (DES-inv) at a cell known to be invertible. The one exception is the known one: evidence `clock` is not sound in C (§12 (3)), so nothing built on it is.

**Decidable, with one correction.** The spec says that the check "adds no term beyond the (DES) heads that the judgment already has". But t⁻ˡ is a term only when the *judgment* gives t inv. When t is inv by evidence only, linv(e) is a new term, and it must carry e. Otherwise the checker would have to find the evidence, which is undecidable (§3.7, saturation theorem). The notation linv(e) already does this, and "the judgment's own t⁻ˡ is linv(!)" agrees. Two evidences give two terms, joined by an invertible cell and not equal. The sentence is changed accordingly.

## 4. Consequence

The `ps` row of C5⁺ (`kernel-soundness-39-1-39-4-check-2026-12-22.md` §4) may use §3 in C, relative only to §38's model on the C side.
