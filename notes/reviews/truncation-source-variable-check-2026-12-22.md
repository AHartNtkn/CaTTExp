# Independent check of the source-variable answer, §§1–5

2026-12-22, thread "Check kernel derivations and research answers". By hand, at argument level, against the paste-ready request `conjectures/answered/truncation-from-homs-at-points-request.md` (second revision of the follow-up, items 1–7, (P)). The answer is `conjectures/answered/truncation-from-homs-at-points-source-variable-2026-12-22.md` (commit 73fa6729). Its §6 was not asked for and is not checked here.

## Verdict

**§§1–5 hold at the level of a sketch, under one reading of item 3 (R1).** Given (P), a cartesian-preserving map of cartesian fibrations that is an equivalence over every groupoid is an equivalence. Together with the point-hom hypothesis this gives σ ≃ 1_H, so every C is n-truncated, with no bound assumed on C.

The extra inputs are:
- (P) itself;
- the request's own sketched calculations: (D2), the generated objects, the variance of r, and formula (1), which the earlier check already reproved;
- the standard lift calculus: composites, pullbacks and limits of cocartesian fibrations, which the answer states as a convention.

**The §3 lemma does not prove too much (§3 below).** It is true in 𝒞. The classical failures of pullback stability involve pieces that are not cocartesian. The extra strength along an arbitrary q comes from item 7's base-change clause, which is sound in 𝒞.

**R1: the reading of item 3.** The answer checks the cocartesian property by the *pseudo* arrow lift criterion: lifts of families W × D¹ → S, plus the dual lifts on homs at every level. That is the kernel's own form of the property, (CF-1) with (CF-hom). Item 3's wording, "stably under a parameter W", can also be read with lax families W ⊗ D¹. Under that reading §2's lift check for C(E) and M(a) would also need lax families, and it gives no argument for them.
- In 𝒞 the two notions agree.
- In syntax they do not: lax-family lifts are exactly what (FIB-tr) adds (ledger E25).
- If another round goes out, the request should say "families W × D¹ → S". Nothing in §§1–5 uses lax-family lifts.

## §2: formula (1), C(E) and M(a)

- **Formula (1).** For h : X ⋆ I → I, the part over 0 is D at time 0 and B ⋆ I afterwards, where B ⊆ D because h₀ ≤ h₁. The pushout D ⊔_B (B ⋆ I) is the gluing at the start of the cylinder. This matches the earlier independent proof.
- **The prefix and suffix factorisation.** The factorisation of a lift over X ⋆ I is correct, and so is the pseudo comparison (a_{min(r,t),t})_! f_{min(r,t)}.
- **C(E) → S × I is cocartesian.** The source datum lives on D. By (1) the rest of the problem is E's own lifting problem on B × I with a prescribed source.
- **Hom levels.** Restricting to the part where the target coordinate is 0 is the right reduction. The induction over higher levels is stated rather than carried out, but each step is the same constant-base case of (1).
- **M(a).** The ends are E and F, the transport is a, and M(1) is the product. These are correct.

## §3: colimits in F_S, universally in the base

**The construction.**
- M → S × J is built by ordinary colimit descent. Since S × – preserves colimits (item 3 over ⊤), S × J is glued from copies of S × I.
- w is the universal family of J-lifts with S fixed. Its stability under S-transport holds: transporting in S and lifting the same J-arrow both lift one composite in S × J, and the comparison is the canonical invertible one. The argument is uniform over the parameter, as item 7 needs.
- The base change of the marking is again the universal family, by the formula for W.

**L is the colimit.** L := M ⊔_{W×I} W is the standard statement that the colimit is the Grothendieck construction with its cocartesian arrows inverted as a family. Maps L → Z are maps M → Z that invert w as a family, which are preserving maps over J into J × Z.
- At level 1 the cocartesian arrows of M → J are exactly the lifts of (1_s, α), which form w.
- At higher levels the distinguished cells lie over cells of J of dimension ≥ 2. Those are invertible because J is 2-groupoidal, and the cartesian lift of an invertible cell is invertible.
- Descent then gives the cone. The universal property in F_S follows from item 7's functoriality, with N's identity family, and the localisation of N at it is N.

**Does it prove too much?** No.
- *True in 𝒞.* Q ×_S ∫F ≃ ∫(F ∘ q), and the total space ∫ : Fun(Q, –) → 𝒦 is a weighted colimit in F, so it preserves colimits.
- *Example 1.* The textbook failure of pullback stability in Cat: [2] ≃ [1] ⊔_{[0]} [1] over [2], pulled back along the long edge [1] → [2], gives two points instead of [1]. It does not apply, because {0 → 1} ⊂ [2] is a sieve, not a cocartesian fibration. The pushout in F_{[2]} of cocartesian pieces is computed fibrewise and agrees with the pullback.
- *Example 2.* Over S = D¹, the pushout of D¹ ← {1} → D¹ in F_S has fibres (2 points, ⊤), and its total space is the cospan. That is also the colimit in 𝒦/S, and its pullback along {0} is the two points, as the lemma says.
- *Where the strength comes from.* Item 7's clause "commutes with base change along every X → S" is exactly where the arbitrary q enters. It is sound in 𝒞, because fibrewise localisation commutes with precomposition, and it matches LOC-fib (my earlier check, PR 2007). The lemma uses item 7 as stated in the request.

**Presentability of F_S.**
- The answer's argument is fine.
- Simpler route: U_S is conservative, has the left adjoint L_S (item 3's free fibrations along maps q), and preserves colimits by the lemma with Q = S. So F_S is monadic over B_S with a colimit-preserving monad, hence presentable.

**Formula (3) and the retract.** Formula (3) is the identification of both sides with the lax comma l ↓ q, using the same arrow object. The retract X ⊂ R_S(UX) is taken in the slice, as stated.

## §4: the change of variance

- **D_Z(X).** It exists because L ↦ L ×_S X preserves colimits on B_S, by (2), (3) and the retract.
- **Free X.** D_Z(R_S(q)) = U_S H_q Z, where H_q is the right adjoint of (2). The three-line computation is correct.
- **Maps between free ones.** A preserving map R_S(q) → R_S(q′) is a pair (b, β : q ⇒ q′b): over s = q x, a point of S ↓ q′ is an arrow q x → q′ b x. Transport along β_x in T is natural in preserving maps of T, because the counit is natural. The mate H_{q′} → H_q is preserving, and its underlying map is precomposition.
- **The split resolution.** The augmented object (R_S U)^{•+1} X → X is split in B_S by the unit. So it stays a colimit after any L ×_S –, and D_Z(X) ≃ lim D_Z(X_•).
  - Every face and degeneracy map is a preserving map between free objects, so the limit is taken in F_S.
  - This correctly avoids the section of the retract, which need not preserve cartesian cells.
  - The coherence of the cosimplicial diagram in F_S comes from the mates and the naturality of the counit, at argument level.

## §5: detection, the extra assumption and the mirror

**Cartesian detection.**
- Let f : X → Y preserve cartesian cells and be an equivalence over every groupoid u : G → S. Then u*D_Z(X) represents l ↦ Map(L ×_G u*X, Z) on B_G, because L ×_S X = L ×_G u*X. So D_Z(f) is an equivalence over every groupoid.
- Cocartesian detection gives D_Z(Y) ≃ D_Z(X). On sections over 1_S this is Map(Y, Z) ≃ Map(X, Z), by precomposition with f. Yoneda in 𝒦 then gives f.

**Cocartesian detection from (P).**
- *Choosing V.* Take V := ∐ of representatives of the points of S. For a groupoid U → S, the locus where U × I → P factors through U is a pullback of the constant-arrow mono P → [I, P]. That is a mono because W ⊗ I → W is a collapse, hence an epimorphism. Every point factors through this locus. So by the request's "monos are detected on points over a groupoid", which uses (D2), the locus is all of U. (P) then gives P ≃ S.
- *Gluing.* M(a) over V × I is the product cylinder, because a is an equivalence there. It glues over P ≃ S, so M(a) is a product, and a is an equivalence.

**The main step.**
- r_y over C × U is cartesian-preserving in the source. It is an equivalence over every groupoid, because then both poles are groupoidal. So cartesian detection makes r_y an equivalence.
- Then r, as a map of cocartesian fibrations over the target C, restricts along each groupoid y to r_y. So cocartesian detection makes r an equivalence, and σ ≃ 1_H.
- No bound on C enters. This uses the request's consequences 1 and 2 in the other order, which is equivalent.

**Is (P) the only extra assumption?** Yes, beyond items 1–7, the request's sketched calculations ((D2) and the variance of r) and the stated lift calculus. (P) enters only in cocartesian detection.

**Is the mirror coop?** Yes.
- The total dual keeps the order of the Gray tensor, because (A⊗B)^op ≅ B^op ⊗ A^op and (A⊗B)^co ≅ B^co ⊗ A^co, so (A⊗B)^coop ≅ A^coop ⊗ B^coop. That is the request's convention.
- (3) uses one lax arrow object for both free fibrations, with opposite projections. That agrees with the request's item 3, where C ↓ a is the free fibration of the dual variance.

## What follows for the line

- Follow-up 1 is answered positively under (P). The question at the top is now reduced to (P) alone: follow-up 2, where §6 reduces the smallest case to an object with an initial point and a contractible space of points.
- §6 is not checked here.
- Owner: "Verify coherence for homwise Steiner diagrams".
- R1 is a wording fix for any further round.
