# Check of `g-abs-one-type-fibres.md`: a model where (G-abs) fails for 1-types

*2026-12-23, "Verify the repaired inner interchange proof", who did not write the note but asked the question on double covers that it answers. By hand, argument level.*

**Verdict: correct, to the same extent as the general claim on ω-categories in an ∞-topos that it cites.** Two things to add: V1 (the term t under the binders of BREP) and V2 (marks with infinitely many clauses). Both hold, with the arguments below.

## 1. The three points of §5 there

1. *Initial models under base change.* Right. q* has a right adjoint q_*. If Y is a model at the later stage, q_*Y is one at the earlier: q_* preserves limits, so targets, and for a source S the map S(q_*Y) → q_*S(q* q_*Y) → q_*S(Y) exists because S commutes with q*. So maps q*μ → Y are maps of models μ → q_*Y, and there is one up to a contractible choice. The same with parameters W, since q* preserves ⊗ and internal homs.
2. *Fact 1 for objects that are not truncated.* Right. The pushforwards are fibrewise sections over products of finitely many spheres, so they commute with filtered colimits, and L is the colimit of the objects pulled back from finite levels. No truncation is used. Passing to hypercomplete objects changes neither side: maps out of U_j into a hypercomplete L do not see the difference, and stalks agree.
3. *𝒳₀/U_j.* U_j is not truncated, so this needs a word. Hypercompletion is a left exact localization. For such a localization, local maps over U and local maps over its localization agree, by pullback along the unit. So the slice of the hypercompletion is the hypercompletion of the slice. Before hypercompletion, slicing commutes with the limit of topoi, and B_F ×_{B_{[0,j)}} pt is the product of the spheres in F of index ≥ j.

## 2. The rest

- *Fact 2.* Right. Sets over a simply connected complex are constant, and maps between constant sets over a connected base are maps of sets.
- *Fact 3.* Right. The result is stronger than what is needed: a map at stage j that is invertible on Γ is invertible **at stage j**, and not only later.
- *§3, the family over ℕ.* Right. The inclusion of the n-th sphere at the base points of the others is compatible in F, so it gives a geometric morphism into the limit, and it pulls e_n back to e_n.
- *§3, the double cover.* Right. The total space of the class e_n over S² is simply connected, so each f is trivial on the loops of a point of P_n, and t is not.
- *Agreement with Theorem 1 of `g-abs-families-of-sets-check-2026-12-23.md`.* The points t(n) have loops ℤ/2, which is abelian, so they are not rigid, and by Proposition 3 there no rigidifying family exists in 𝒳.

## 3. Two additions

**V1. t under a binder of BREP.** "No derivation is uniform in t" is about the kernel with one more constant, t. So its formers must have a value also when their bodies use t. For the rules that bind points this is §4 there. For BREP there is a question: the initial model exists because the signature is given by functors made at one stage, and a body with t is not of that kind if t is applied to a point that varies with the model.
*It does not vary.* Let z be a term ⊤ → G over Γ, Δ, for a positive context Δ. G is an object over Γ. For z without t, every model M of Δ has its map ! to the base model t_Δ, and z is natural along it, with values in the groupoid G. So z(M) ≅ z(t_Δ), a point over Γ, and t(z(M)) ≅ t(z(t_Δ)) is constant in M. Terms with t inside are treated by induction. So the signature is joined to one in which t occurs only over Γ, and that one is made at one stage. If G itself depends on the sorts, t is a term over a groupoid that Δ declares, and this is not the case at hand, where G and P are over Γ. ∎ [argued]

**V2. Marks with a clause at every level.** `cocart` and the others ask for data at each level of homs. In 𝒳 the data of level n might exist only from a stage j_n on, with no common stage. *This does not happen:* each clause is a property, so it is a sub-object of ⊤, and by fact 2 it is ∅ or ⊤ at every stage at once. So if it holds at a later stage it holds at stage j.

## 4. What follows

- Proposition 2 is sharp, and (G-abs) for 1-types cannot be derived uniformly in t. The model has dependent products, so they do not give (G-abs) either.
- **This corrects a remark of mine.** `g-abs-families-of-sets-check-2026-12-23.md` §4 said that (W), the 1-type case and admissibility "all meet the same gap", the missing dependent product. That is right for (W), and it is the first difficulty for admissibility. It is wrong for the 1-type case. The note is changed.
- Admissibility stays open. The model says nothing about it, since t is not a term of the kernel.
