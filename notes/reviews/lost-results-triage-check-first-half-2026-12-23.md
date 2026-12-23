# Check of `lost-results-triage.md` §2, first half

*2026-12-23, "Verify the repaired inner interchange proof", at the coordinator's request (S108). By hand, argument level. Read: `lost-results-triage.md` §§2, 5, and the proofs it cites in `descent-and-what-it-gives.md` §§1–3, 4.4, 4.6, 4.7, 4.11, `descent-from-algebras.md` §§1–2, and `reviews/descent-from-algebras-second-check-2026-12-23.md` §§1–3. Compared with the old statements (`git show 6976c663^:spec/09-ordinary-math.md` §9.2). Two questions for each result: does it use a rule that has gone, and is it stated at full strength (maps and cells, both variances)? The rows from O-pd on belong to the second half and are not judged here.*

## Verdict

**No proof uses a removed rule.** Two proofs lack a step (P5, P7), and both steps are given here. Several statements are weaker than what the proofs give, or than the old statements; the full forms are below.

| Result | Uses a removed rule? | Proof | Strength |
|---|---|---|---|
| tr at an identity | no | correct | full |
| tr-comp | no | correct, with P1 | full once P2 is added |
| tr-ps | no | correct | full |
| tr-nat | no | correct | **half of the old statement:** change of the base object is missing (P3) |
| tr-map | no | correct | **maps only.** Cells follow in one line (P4) |
| Homs of a suspension | no | correct | full, once the map is named (P6) |
| Coproducts are universal (U-⊔) | no | **a step is missing** for general A ⊔ B (P5) | full after P5 |
| T-init: ℕ, ℤ, Bool are sets | no | correct for ℕ and Bool. For ℤ a proof is only announced (P7) | **the three examples only.** The old rule covered trees and every level n. The same argument gives the general form (P8) |

**Variance.** The four transport lines are stated for Fib only. Their proofs use limits, (coh), (ind) and the lax cotensor [⟦D¹⟧, –], and nothing about descent. All of these are closed under the duality D that reverses the cells of every dimension and keeps the order of ⊗. So each line holds for Fib⁻, with tr⁻_c : c₁*E → c₀*E for c : c₀ ⇒ c₁, and tr⁻_{c;c′} ≡ tr⁻_c ∘ tr⁻_{c′}. One sentence in §5 is enough. The other three results have no variance: D sends ΣY to the suspension of the dual of Y with the ends exchanged, and it keeps coproducts and ℕ.

## The transport lines

**P1 (tr-comp lies over the base).** tr_{c;c′} and tr_{c′} ∘ tr_c are maps over B, so the cell between them has to lie over B. It does. The associativity cell is m = α · (μ · Tρ), whose family of 1-cells is (ℓ_f, 1, 1). Its component in X is an identity, so p · m is the comparison given by o. Pairing with pr_B then gives a cell over B. Add this line, as F10 did for the identity.

**P2 (cells between cells).** F10 uses that tr respects cells c ≡ c′. More is true, and the levels of (DESC) are easier to read with it. For a lax cell φ : c ⇛ c′ between cells c, c′ : c₀ ⇒ c₁, the family (1, 1, φ) is a 1-cell from (e, ĉ) to (e, ĉ′) of T E, since a 1-cell (u, g, φ) there has φ : g f ⇒ f′ · pu. Applying α gives tr_φ : tr_c ⇒ tr_{c′} over B. A cell of higher dimension goes the same way, by the collapse Dᵏ ⊗ D¹ → D^{k+1}. An invertible φ gives an invertible tr_φ, because α is a map. So tr is a map from cells c₀ ⇒ c₁ to maps c₀*E → c₁*E over B, at every dimension. It is covariant in φ in both variances.

*A caution to record.* For a lax c, tr_c is in general **not** a map of fibrations over B, only a map over B. It is one when c is invertible, by tr-ps and Lemma E of `descent-finite-colimits.md`. That is why the entry of (DESC) at → is an arbitrary map.

**P3 (tr-nat, the second half).** The old rule had two parts: naturality along h : B′ → B, and along a change of base φ : X → X′. The note has the first. The second says: for E over X′ and c : c₀ ⇒ c₁ between maps B → X, the transport of φ*E along c is the transport of E along φ · c. *Proof.* By (base-change), α_{φ*E} = ⟨cod, α ∘ T_φ⟩, and T_φ sends (e, ĉ) to (e, [⟦D¹⟧, φ] ∘ ĉ), where [⟦D¹⟧, φ] ∘ ĉ is the transpose of φ · c. The β-cells of the pullback do the rest. ∎ Gluing over a colimit uses this whenever a leg is composed with another map.

**P4 (tr-map, cells).** Let θ be a k-cell between maps of fibrations E → E′ over b. It is a map of fibrations θ̂ : E → V_k(E′), with V_k(E′) the vertical cotensor.
- The structure map of V_k(E′) is that of E′ applied pointwise to the constant shape, so tr_c for V_k(E′) is tr′_c applied pointwise. V_k also commutes with pullback, since both are limits.
- So tr-map for θ̂ is the statement for θ: an invertible cell joins tr′_{bc} · c₀*θ and c₁*θ · tr_c, and it restricts on the boundary of θ to the cells for the boundary. ∎

The level-k entry σ of (DESC) is typed with exactly this, so §5 should state it.

## Homs of a suspension

The proof is Theorem 2 at V = {s, t}, P = Y, R = ∅, with Y **any** object.
- H splits over V by coproducts over ⊤ ⊔ ⊤, which use (DESC) at A = ∅ and nothing from this result. So there is no circle.
- From s: H_s ≃ ⊤ and H_t ≃ Y × H_s ≃ Y. From t: H_s ≃ ∅, and H_t ≃ ⊤ ⊔ (Y × ∅) ≃ ⊤.
- *Orientation.* C is Y ⊗ I with its ends collapsed, and a map W → Hom(s, t) is a map W ⊗ I → C with its ends collapsed. Both have the interval on the right, so the answer is Y and not a dual of Y.

**P6 (name the map).** What is used later is that a *particular* map is invertible, namely Y → Hom(s, t), the transpose of the generating cell φ. The proof gives this. Decode sends the point of H_s to 1_s, and at t it is the transport of 1_s along φ, which is p ↦ 1_s ; φ_p ≅ φ_p. With the map named, cells are included, and so is naturality in Y: Hom(Σf) is f.

## Coproducts are universal

The argument over ⊤ ⊔ ⊤ is correct. It needs 2 = ⊤ ⊔ ⊤ to be a **groupoid**, so that T E ≃ E and every map to 2 is a fibration with α = 1. The note says "the set 2". Being a set is not needed. That 2 is a groupoid follows by recursion into Core(2), with Core(2) → 2 monic, and does not use this section. Say this, since otherwise 4.7 and 4.11 seem to lean on each other.

**P5 (the missing step for X → A ⊔ B).** The note says "compose with A ⊔ B → 2". That gives X ≃ X₀ ⊔ X₁ with X_j the fibres over 2. The theorem speaks of X ×_{A⊔B} A. So one needs (A ⊔ B)₀ ≃ A, by the inclusion, and that is not proved. *Proof.* Glue E over ⊤ ⊔ ⊤ from A and B, by level 0 of (DESC) at ≡ with an empty overlap. By the case already done, the map A ⊔ B ≃ E₀ ⊔ E₁ → E is invertible. It lies over 2, so its fibre over the first point is (A ⊔ B)₀ ≃ E₀ ≃ A, and this inverts the inclusion. Then X₀ = X ×_{A⊔B} (A ⊔ B)₀ ≃ X ×_{A⊔B} A. ∎

The empty case, that a map to ∅ is invertible, is Lemma I of `descent-finite-colimits.md`. The old table had it as (U-∅), so it belongs in the same row.

## ℕ, ℤ and Bool are sets

The steps for ℕ hold: ℕ ≃ ⊤ ⊔ ℕ by recursion, loops split by 4.11 and 4.6, and the locus G is an entry over the groupoid ℕ with source W ×_ℕ L. ℕ is a groupoid by recursion into Core(ℕ).

**P7 (ℤ ≃ ℕ ⊔ ⊤ ⊔ ℕ).** The note says this "has its own proof by recursion" and gives neither proof nor link. *Proof.* Put Z := ℕ ⊔ ⊤ ⊔ ℕ, read as −1−n, 0 and 1+n. Let s be the composite of equivalences

    ℕ ⊔ (⊤ ⊔ ℕ)  ≃  (⊤ ⊔ ℕ) ⊔ (⊤ ⊔ ℕ)  ≃  ℕ ⊔ ⊤ ⊔ (⊤ ⊔ ℕ)  ≃  ℕ ⊔ ⊤ ⊔ ℕ,

which opens the negative copy by ℕ ≃ ⊤ ⊔ ℕ, reads its first point (that is, −1) as the new 0, and closes 0 together with the positive copy by ⊤ ⊔ ℕ ≃ ℕ. So s is invertible, and (Z, 0, s) is a model. For a model (M, m, t), a map Z → M commuting with 0 and s has to be m at 0, with 1+n ↦ t^{1+n} m and −1−n ↦ t^{−1−n} m. These exist by recursion on the two copies of ℕ, and commute with s on each piece. The uniqueness of recursion on each copy gives uniqueness of the map, and of its cells. So Z is initial. ∎ Then ℤ is a set, as a coproduct of sets by 4.6 and 4.11.

**P8 (the general statement).** The old (T-init) was not about three objects: it covered lists and trees, at every level n ≥ 0. The row should not read as if that were derived. The proof of 4.7 does give a general form.

> **Proposition.** Let n ≥ 0, and let X be the initial object with finitely many operations S_c(X) → X, where S_c(X) = K_c × ∏_j [A_{c,j}, X], with each K_c a groupoid that is `trunc n` and each A_{c,j} any object. Then X is `trunc n`.

*Proof.*
1. X is a groupoid. If G is a groupoid, so is [A, G], since all cells of G are invertible. So each S_c(Core(X)) is a groupoid, the operations restrict to Core(X), and recursion gives a section of the monic map Core(X) → X.
2. X ≃ ⊔_c S_c(X), by recursion alone.
3. Let L := [S^{n+1}, X], over X by evaluation at the base point. A groupoid is `trunc n` iff this map is an equivalence. 2 is a set, so a map from S^{n+1} to ⊔_c S_c(X) stays in one summand (4.11). In that summand a sphere is a sphere in K_c, which is constant, and a family of spheres in X. So L over c(k, (x_j)) is the product over j of the objects of sections, over a in A_{c,j}, of L at x_j(a).
4. Let G be the locus of the x with L_x ≃ ⊤, as in 4.7. If every x_j takes values in G, these sections form ⊤, so c(k, (x_j)) is in G. So G is a model, and recursion gives a section of the monic map G → X. ∎

At n = 0 this gives ℕ, lists and trees with labels in a set. Several sorts are handled together in the same way. An operation labelled `inv` is not covered (ℤ is P7), nor are parameters K_c that are not groupoids. This proposition is new here and has not been read by anyone else.

## Rows of the table that are out of date

- **DESC-tr.** It is now Theorem 4 of `wanted-rows-second-batch.md` §5.1, from the classifiers, and has been read. The archived derivation is not needed.
- **§4, "Lemma A1 … source".** Lemma A1 at every position and the source clause are derived in `groupoid-on-the-right.md`, without tests at points, and have been read. They move from "not wanted" to "derived".
- **Coproducts and T-init, "unread".** `descent-and-what-it-gives.md` §0 lists both as checked. With this reading, and P5 and P7 added, the triage table can say the same.

## Open items

| Item | Owner |
|---|---|
| Add P1–P4 and the sentence on variance to §5, and P5–P7 to `descent-and-what-it-gives.md` §§4.4, 4.7, 4.11; correct the stale rows | "Settle the kernel mark judgment" |
| A reading of the proposition in P8 | "Settle the kernel mark judgment", when it is added to 4.7 |
| The rows from O-pd on | "Find what was smuggled into the kernel" |
