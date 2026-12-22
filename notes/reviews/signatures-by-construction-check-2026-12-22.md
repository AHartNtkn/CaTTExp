# Check of signatures by construction (spec §9.3)

*Thread "Verify the repaired inner interchange proof", 2026-12-22, ledger E11. Subject: `signatures-by-construction-2026-12-22.md` (PR 1532) and "Positive contexts (signatures)" in spec §9.3. By argument. Nothing was run.*

## 0. Verdict

**The theorem holds, and I found no entry that is admitted and collapses.** One claim about generality is wrong, one proof step needs a better statement, and the withdrawn escape of (PW) has a counterexample, so withdrawing it was necessary.

| Point | Verdict |
|---|---|
| (M1): `inv` and `ps` on cells, mix | **Holds**, also with L and R. The lemma should say "epimorphism", not "inverts cells" (§1) |
| (OP): s ≅ S(!) ; d♭ | **Holds**, relative to Theorem R (§2) |
| Dependent `lim` bases are operations | **Holds without object marks. False with them** (§3) |
| (PW) for `inv` cells only | **Right.** Counterexample to the wider version in §4 |
| Entries that no clause covers | None found. One mark can be read in two ways (§5) |

## 1. Marks

**The lemma.** What (M1) uses is this: i_S : S′ → S″ is natural in S, and each i_S is an *epimorphism* in 𝒱. Then "factors through i_S" is a property. For M = lim M_a over D^▷ the factorisations at M_a, precomposed with S″(M) → S″(M_a), are compatible because factorisations are unique, so they give one for d_M. No statement about cells is needed. A localisation is an epimorphism.

- **`inv`, `ps`.** Naturality needs that S → S₁ sends the inverted cells to inverted cells. A cell x of S may become degenerate in S₁. Then x ⊗ Dᵏ factors through y ⊗ Dᵏ with dim y < dim x, so its top cell is degenerate, hence invertible. This covers `ps` too, where x must have positive dimension and y may be a point.
- **mix with L and R.** The mark says that the full currying ⊗P ⊗ ⊗Q → L\(Z/R) inverts the mixed cells. By C1′ it factors through ⊗P × ⊗Q. By biclosure this is the same as factoring through ⊗L ⊗ (⊗P × ⊗Q) ⊗ ⊗R. The functor ⊗L ⊗ – ⊗ ⊗R preserves colimits, so it preserves epimorphisms (f is one iff its codiagonal is an equivalence). It is natural in all the inputs. So the last row is right, with the lemma stated for epimorphisms. As a localisation "at a set of cells" it would need an extra argument.
- **Several gap marks on one entry:** each is a property, so they combine.
- **(M2).** Right. A fixed object in S is the constant (A, 1_A), which is good.
- **(M3).** Right, as in my earlier check, §1.

## 2. The operation step

s is a term S → T[t] over Δ, and T[t] is over Γ. Naturality along ! : M → t_Δ gives s_M ≅ S(!) ; s_t = S(!) ; d♭. Mapping spaces over T[t] then give the step. The same holds for cells, with the boundary cells u° and v° conjugated.

*What it rests on.* A term over Δ may contain binders in which a sort occurs contravariantly, so its naturality along strong model morphisms is not formal. It is Theorem R of `kernel-soundness.md`. The same is used for the points x, y in Hom_F(x, y) and for the arrows of a limit diagram. The induction is not circular: the terms in an entry are over the earlier part of Δ. The theorem should cite Theorem R.

## 3. Dependent bases as operations

**Unmarked sorts.** Let B(M) be `lim`. A sort R over B[t] with p : R → B(M) over 1 has the same models as a sort over B(M): the structure map R → B[t] is p ; B(!), up to a contractible choice. For c : S → R the companions c° and r° carry the same information once the cell c ; p ≅ s is given. So the translation is right, also for `inv` entries.

**With an object mark on R it is false.** `grpd_k` on a sort over B(M) is read relative to B(M). After the translation it is read relative to B[t]. For R over X × X with X unbased, B[t] = ⊤, so the mark becomes absolute. Relative says: a cell of R over an invertible cell of X × X is invertible. Absolute says: every cell of R is. They differ unless X carries the mark. *Example.* A family of groupoids R → X × X over a directed X, declared together with X. The relative form was admitted by (BASE) with tame sorts and is sound. It cannot be written now. When X is a groupoid nothing is lost, and the (−1)-truncated case needs no object mark (declare π₁ ≅ π₂ over X × X, as for Im_B).

**A clause that restores it (M3′).** For an (OP) p : S → T with S and T both `lim`:

  `grpd_k` on p, premise: p♭ is relatively `grpd_k`. Reading: a cell u of S of level ≥ k is `inv` as soon as u ▹ p is.

*Sound:* p_M is the limit over D^▷ of the maps p_{M_a} and p♭, and maps right orthogonal to a set of maps are closed under limits of arrows. With T = B(M) and p♭ = 1 the premise holds. It has (M3) as the case of a sort over a fixed base. It needs a mark judgment "p is relatively `grpd_k`" on maps, which the kernel has only for sorts, so I have not put it in the spec. No use is known. The spec now states the limit of the translation.

## 4. (PW)

**Bases.** The argument for a fixed base is right. T is right-strong, so T(A^k) is the pullback [Dᵏ, T(A)] ×_{[Dᵏ, T[t]]} T[t]. The map into it exists because S(A^k) → [Dᵏ, S(A)] → [Dᵏ, S[t]] is constant.

**The escape for `inv` operations fails.** Let K = ⟦D¹⟧ and Δ = (X, d : [K, X] → X `inv`). Write [K, X] for the object with maps W → [K, X] the maps W ⊗ K → X.
- *A model.* Let Q be the colimit of ⊤ → K → K ⊗ K → …, each step adding a factor on the right by an end. Then K ⊗ Q ≃ Q. For any C let A be the object with maps W → A the maps W ⊗ Q → C. Then [K, A] corresponds to W ⊗ K ⊗ Q → C, so the equivalence gives d : [K, A] ≃ A.
- *No pointwise model.* [K, [D¹, A]] corresponds to K ⊗ D¹ ⊗ Q and [D¹, A] to D¹ ⊗ Q. Take C = K ⊗ D¹ ⊗ Q and the point of [K, [D¹, A]] given by the identity. A pointwise d sends it to a map D¹ ⊗ Q → K ⊗ D¹ ⊗ Q. Evaluation at the two ends must be a strong model morphism, which fixes it on ∂D¹ ⊗ Q. Restrict along Q ≃ K ⊗ Q at a point of the last Q, and project the target to K ⊗ D¹. The result is a map D¹ ⊗ K → K ⊗ D¹ that swaps the factors over ∂D¹. The remaining edges are forced, since K ⊗ D¹ has only one 1-cell between the ends in question, so the map would send the generating 2-cell to its reverse. It does not exist.

So the narrowing is needed. The derived directed clause is not shown false here, only its proof through the pointwise model.

**The escape for `inv` cells.** Not re-proved in general. I tested the most suspicious case, r : ev₀ ≅ ev₁ : [K, X] → X. The missing naturality is against squares with the opposite 2-cell. It follows: the square splits into two commuting squares and a 2-cell with fixed ends, and the components of r are invertible, so the direction of that 2-cell does not matter. This agrees with the second reading.

## 5. Can an uncovered entry be written?

I went through the three entry forms with every mark of chapters 3 and 8.
- *Marks not in the table* (`linv_p`, `ps` on an operation, schemes, mix on a cell, a mark on the structure map p of a sort) are refused by the closing sentence of the rule.
- *Points and arrows that are composites, fixed objects in targets, an empty model category:* covered. With t_Δ a model, Mod(Δ) is never empty.
- *One ambiguity.* Chapter 8 also has `inv` at a **time slot** of a multimap. For d : (⟦D¹⟧ ▸ X) "`inv` on a unary OP" could mean that the map ⟦D¹⟧ → X is an equivalence, or that the arrow it names is invertible. Checking the premise in the second sense and concluding the first would be unsound: with X unbased the arrow d♭ is `inv` in ⊤, but ⟦D¹⟧ → ⊤ is no equivalence. Then every model has X ≃ ⟦D¹⟧, and a point p : ⊤ → X would join the two points of ⟦D¹⟧. The spec now says that the table means the equivalence, and that the time-slot mark has no clause. A clause for it is (M1) with S″ = ⊗L ⊗ Dᵐ⁻¹ ⊗ ⊗R, if a use appears. In the rightmost gap a (CELL) does the same.

**Generality.** The list for `acc` has colimits but not other initial models with a sort as a parameter, such as List(X). So nested inductive types (d : List(X) → X) are not available. The earlier text said "any accessible covariant operation" with a list that did not have them either. I expect the initial model of a signature whose sources depend covariantly on X to be accessible in X, which would make "μΔ′ with X only in the sources of Δ′" an `acc` clause. Not proved here.

## 6. Open items

| Item | Owner |
|---|---|
| State (M1) for epimorphisms, cite Theorem R (§§1–2); decide on (M3′) (§3) | "Check the strict inner interchange proof" |
| `acc` clause for initial models with a sort as parameter, for nested inductive types (§5) | same |
| Agda encoding of the signature form | "Build one integrated Agda kernel" |
