# Colimits of groupoids are groupoids, without the core and without descent at →

*2026-12-23, "Find what was smuggled into the kernel", ledger S122. Argument level. **§§1 to 4 are read by "Get the groupoid core by comprehension" (2026-12-23): all four claims hold, with no hidden use of the core or of descent at →.** The inputs that the reading asked to name are in §4a. Rules as on `spec/kernel-summary.md` §§6, 7, 11.*

**Why.** Since S122, "Core(Y) is a groupoid" is a theorem that uses (effective) at →. The notes prove "S is a groupoid" by recursion from S into Core(S). So ΩS¹, "ℕ is a set", effective quotients, BAut(F) and Freudenthal seemed to rest on descent at → too. They don't. The proofs below use (effective) at ≡ only.

**Outcome.**
1. A pseudo pushout of groupoids is a groupoid (§2), for any overlap.
2. ℕ is a groupoid (§3).
3. An object built from groupoids in stages by pushouts, with its sequential colimit, is a groupoid (§4). This covers effective quotients and BAut(F).
4. The recount of the wanted results is in §5: 14 rows use descent at → themselves, 7 more only because (gen) and (img) speak of cores, and 31 don't use it.

## 1. The points where all arrows out are invertible

Let S be an object, I := ⟦D¹⟧, N := [I, S] with src, tgt : N → S and the universal arrow ev : src → tgt. S is a **groupoid** if it has the datum c : src ≡ tgt with |c| ≡ ev. The map src : N → S is a (cartesian) fibration, the free one.
```
Q(S) := ∀( W;   i : W → S;   c : src ≡ tgt  on  N ×_S W;   r : |c| ≡ ev  on  N ×_S W )
```
Each entry starts from W or from the extension W.N, and the targets are S. So this is a last signature, and it does not mention Core. In words: a map T → Q(S) is a map i : T → S such that every arrow of S out of a value of i is an equality, with the datum.

- **i : Q(S) → S is monic.** By (eqv), the pairs (c, r) are the inverse data of ev on N ×_S W, and inverse data are a property.
- **If i has a section, S is a groupoid.** Restrict c and r along S → Q(S). Then N ×_S S is N.

So it is enough to map S to Q(S) over S, by the universal property of S.

## 2. Pushouts

> **Theorem 1.** Let S := B ⊔_A C be the pseudo pushout of j : A → B and k : A → C, with B and C groupoids and A any object. Then S is a groupoid.

*Proof.* Write β : B → S and γ : C → S for the legs.

1. *A family over S.* Take E_B := B ×_S B → B and E_C := B ×_S C → C, the second projections, with pullbacks up to a cell of type ≡. Every map to a groupoid is a fibration (`fibrations-by-lifts.md` §4), so both are fibrations. Over A both restrict to the object of (b, a, β b ≡ β j a), up to the gluing cell of S. That is an equivalence h over A. By (effective) at ≡ there is a fibration q : G → S with G := G_≡(h), the pushout of E_B and E_C.
2. *A map back.* The first projections E_B → B and E_C → B agree over h. So they give ρ : G → B, with a cell ρ ; β ≡ q made of the cells of the two pullbacks.
3. *A map in.* σ : B → G, b ↦ (b, b, refl) in E_B. It has σ ; ρ ≡ 1 and σ ; q ≡ β.
4. *Arrows out of β are equalities.* Let V := N ×_S B, with projection b : V → B, and let a : b ; β → y be the universal arrow. q is a fibration, so a has a lift out of b ; σ: an arrow ℓ of G, between maps V → G, with q ▹ ℓ equal to a up to the cells of type ≡ at its ends. Then ρ ▹ ℓ is an arrow between maps V → B. B is a groupoid, so it is |e| for some e of type ≡. So β ▹ (ρ ▹ ℓ) is |β ▹ e|, and it is q ▹ ℓ up to cells of type ≡ at its ends, by step 2. Hence a ≡ |c| for a cell c. This is a map B → Q(S) over β.
5. *The rest.* The same with C in place of B gives C → Q(S) over γ. Over A the two agree, since Q(S) → S is monic. So there is a map S → Q(S), and it is a section of i by the uniqueness of maps out of S. By §1, S is a groupoid. ∎

*Cases.* Coproducts (A = ∅), coequalisers of groupoids (a pushout along a coproduct), S¹, suspensions ΣX for any X, and wedges of circles. This replaces the first sentence of the proof of Lemma G′ (`wanted-results.md` §3.2a) and Lemma 6a (`wanted-rows-second-batch.md` §5.3).

*Why it can't be extended to →.* For the lax pushout step 4 fails at h: the glue map of (effective) at → goes one way only, and G → B does not exist. This is as it should be, since I is a lax pushout of points.

## 3. ℕ

> **Theorem 2.** ℕ is a groupoid.

*Proof.* ℕ ≃ ⊤ ⊔ ℕ by recursion. By (effective) at ≡ with A = ∅, a family over ⊤ ⊔ ℕ is a pair of families.
1. *0 lies in Q(ℕ).* The pair (⊤, ∅) glues to the fibration ⊤ ⊔ ∅ ≃ ⊤ → ℕ at 0. An arrow a : 0 → y, with any parameter, has a lift in ⊤. Arrows of ⊤ are equalities, so a is one.
2. *Q(ℕ) is closed under successor.* The pair (∅, 1_ℕ) glues to the fibration suc : ℕ → ℕ. Let i : Q(ℕ) → ℕ, and let a : i ; suc → y be the universal arrow out of i ; suc. It has a lift ℓ : i → y′ in ℕ. This is an arrow out of i, so it is |c|, and a is |suc ▹ c| up to cells of type ≡. So i ; suc has the datum, which gives Q(ℕ) → Q(ℕ) over suc.
3. By recursion there is a map ℕ → Q(ℕ), and it is a section of i by uniqueness. ∎

ℤ is ℕ ⊔ ⊤ ⊔ ℕ (`descent-and-what-it-gives.md` §4.7), so it is a groupoid by Theorem 1.

*For the sheet.* The type of (cells) uses that D → ℕ is a fibration, which was proved with Core(ℕ). By Theorem 2 it needs (effective) at ≡ only. So (cells) can be stated before descent at →, and only (img) has to come after it.

## 4. Stages

> **Theorem 3.** Let X → ℕ be a family with X₀ a groupoid and X_{n+1} ≃ X_n ⊔_{T_n} P_n over ℕ, for groupoids P_n and any T_n. Then the total object X, each X_n, and the sequential colimit of the X_n are groupoids.

*Proof.* The locus of the n at which X_n is a groupoid is the last structure with the entries W → ℕ and the datum on N ×_ℕ W, where N is the object of arrows of X over ℕ. Every map to ℕ is a fibration by Theorem 2, so this source is allowed. It is monic over ℕ. A monic into a groupoid has a groupoid as source (`what-could-still-go.md` §1.4), so over the locus G the total object X|_G is a groupoid: an arrow of it lies over an equality of G, and moved along it, it is an arrow in a member. The stage after it is the pushout of total objects over G, so it is a groupoid by Theorem 1. So the locus contains 0 and is closed under successor, and it is ℕ. The sequential colimit is the coequaliser of 1 and the stage map on X, a pushout of groupoids. ∎

**Effective quotients** (`descent-and-what-it-gives.md` §4.10). X₀ is A, and X_{n+1} is glued from X_n and A along T_n. T_n is monic over A × X_n, so it is a groupoid. Q is the sequential colimit. "By recursion into their cores" is not needed. The locus of the claim there is over ℕ.

**BAut(F)** (`wanted-rows-derivations.md` §5). X₀ is ⊤, and X_{n+1} is X_n with a new point, glued along T_n. T and E are glued from groupoids along equivalences, so their total objects are pushouts of groupoids.

**Truncations.** ‖X‖ₙ is a first structure with a sort that carries the `grpd_1` datum, so it is a groupoid by its definition.

**Functions into a groupoid.** `wanted-rows-second-batch.md` §5.1a takes the core of the family of the Fun(E′_t, E″_t). That is not needed:

> **Lemma 4.** Let E and S be groupoids. Then Fun(E, S) is a groupoid.

*Proof.* An arrow of Fun(E, S) with parameter V is a map E × (V ⊗ I) → S. E is a groupoid, so this is a map E ⊗ (V ⊗ I) → S, by Theorem C′ of `groupoid-on-the-left.md`, that is an arrow between maps E ⊗ V → S. S is a groupoid, so it is |c|. Read back, c is a cell of type ≡ between the two maps V → Fun(E, S). ∎ In a family over a groupoid the same holds, with sources N ×_P W. **This needs (C1′):** that note proves K ⊗ W ≃ K × W with it, and only at disks without it, and here W is V ⊗ I with any V. The row on Freudenthal lists (C1′) for this reason.

## 4a. Inputs named by the reading

- *Every map to a groupoid is a fibration.* Proved in `fibrations-by-lifts.md` §4, by the lift of an invertible cell. No descent and no core.
- *∅ → ℕ is a fibration* (§3, the pairs with ∅). It needs a map T∅ → ∅ over ℕ, where T∅ = [I, ℕ] ×_ℕ ∅. The reading takes this from "∅ is strictly initial, by (C1′)". It also follows without (C1′): src : [I, ℕ] → ℕ is a fibration, so maps [I, ℕ] ×_ℕ ∅ → Z are maps ∅ → ∀(W → ℕ, [I, ℕ] ×_ℕ W → Z) over ℕ, and there is one, uniquely. So [I, ℕ] ×_ℕ ∅ ≃ ∅. This is the argument for X × ∅ ≃ ∅ in `wanted-results.md` §3.3. The same holds with any fibration in place of src, so all data of the fibration ∅ → ℕ are maps out of ∅. (This way is new and not part of the reading.)
- *Lemma 4 uses (C1′)* at V ⊗ I.

## 5. The recount

The 53 rows of `wanted-results.md` §3 are the following.

| Class | Rows |
|---|---|
| **Descent at → in the proof itself** (14, two of them in part) | Core(Y); the (∞,k)-core; colimits of (∞,k)-categories, for k ≥ 1; pasting diagrams; families over a colimit; homs of glued objects; localisation of families at a general family; total objects as lax colimits; localisations and fractions; the category of the fibres; monads; BM; the opposite category; families over a truncation |
| **Only because (gen) or (img) speaks of cores** (7) | fully faithful and essentially surjective; pseudo-natural transformations; an adjoint from universal arrows; lists, trees and coproducts of n-categories; n-categories by their homs; limits, colimits and Kan extensions in an object; full subcategories |
| **(cells) itself** (1) | the type of the rule needs that ℕ is a groupoid, so descent at ≡ |
| **Not at all** (31) | the others, among them ΩS¹ ≃ ℤ, "ℕ, ℤ, Bool are sets", van Kampen for groupoids, effective quotients, BAut(F), coverings, Freudenthal and πₙ(Sⁿ) |

**(tensor).** src : N → S is the free fibration, and that it is one uses one square (`fibrations-by-lifts.md` §4). So the rows that need "S is a groupoid" for a colimit S use (tensor) through §1.

*What this means for the design.* No row is lost or gained. In the second class the use of descent at → is real for the core as it is now defined: in (∞,1)-categories with × for ⊗, Core(Y) is Y (`what-could-still-go.md` §3a, M4).

## 6. Status

§§1 to 4 are read. §5 is a count from the table of `wanted-results.md` and the proofs cited there.
