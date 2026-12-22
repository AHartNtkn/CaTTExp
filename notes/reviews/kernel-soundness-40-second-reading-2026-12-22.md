# Second reading of kernel-soundness §40 (C5⁺ for the kernel as it stands), after PR 1767

*Thread "Check the DJ over L derivation", 2026-12-22, at the coordinator's request. Argument level. Subjects: the new arguments for rows 41, 42 and 46 (in `reviews/kernel-soundness-40-check-2026-12-22.md` §4); the rows that the first check confirmed by subject only; and the corrected statement of the theorem.*

**Verdict.**
- The arguments for rows 41 (planar case), 42 and 46 are **correct**.
- In the rows I compared with their cited sections, I found no gap in the gluing. Four rows have a stale status or a wrong citation (§2).
- I could not break the corrected theorem with a small closed term. Seven attempts are listed in §3, with what blocks each.

## 1. The new arguments

**Row 41, bare Π, planar case: correct.** I re-derived the claim that the operations of P′ over a tree T, with input levels iₖ and output level j, form a contractible space when every iₖ ≤ j, and an empty one otherwise.
- *j = 0.* No e and no square can occur, since e only goes from level 0 to level 1. Since O_Π is free, the space is a point.
- *j = 1.* A vertex is a set I of level-0 nodes that is closed toward the inputs. A node on a path from a level-1 leaf is forced to level 1, and the forced nodes form a set closed toward the root. So the admissible I are the down-sets of the complement, a distributive lattice. Its least element is ∅: every node at level 1, with the e's on the level-0 leaves. A square s_n moves a node n that is minimal outside I, because its inputs must all come through e from level 0. In a free planar operad, squares at incomparable nodes compose into commuting cubes, and nothing else is identified, since there are no symmetries.

  So the space is the cube complex of the lattice, made of the Boolean intervals [I, I ∪ A] for antichains A of minimal elements outside I. Its realization is the order complex, which is a cone on ∅, so it is contractible.
- *The conclusion.* An algebra of P′ is a map of O_Π-algebras with invertible squares, because O_Π is free. That is Fun(Δ¹, Alg_{O_Π}(Q)). This is what §2.5 needs, and Squier's theorem is not used.

**Row 42: correct.**
- *(A1).* The displayed I is the initial triple with a point, the free triple (D⁰, ⟦D⁰⟧, e) of A §1. Its displayed part D⁰ → ⊤ is an isomorphism, so the mark is met with the syntactic `inv` that the rule gives.
- *(a′).* The displayed residual and limit are the rows of A §2 at S. Both comparisons are equivalences in C, and joint detection gives the claim.
- *(C1′).* This is cited (`gray-cartesian-locality-classes` Theorem 1.1), with §39.4's factorisation.

**Row 46: correct.** The five sources of a relative `grpd_k` on a map are matched: the declared case (F3), the structure map of a sort (F2), equivalences, maps with a `grpd_k` source, and composites. k-conservative maps, those right orthogonal to σ_m for m ≥ k, contain the equivalences and the maps with `grpd_k` source, and they compose. In the gluing, invertibility is detected jointly, so the glued map is k-conservative when both of its parts are. The clauses that compute a datum are terms, and the mark on μΔ is §39.2 F4.

## 2. The rows confirmed by subject only

I compared each row except 21–27, 33, 34, 36 and 37 (already compared) with its cited section and with the current rule.
- **Rows 1–5, 7–9, 12–14, 16, 19, 28, 29, 31, 32, 40 and 43–45:** every cited section exists and treats the current form of the rule. The descent sections are §§32.4, 38.3 and 38.10, and the mark rows are those of §39.4. The derived rules of row 45 are glued as their derivations. In these rows I compared subject and current form only. I did not redo the arguments.
- **Row 15: stale status.** G1–G4 of the §9.6 check were applied in PR 1755. Row 15 still says "being applied (PR 1741)", and §40.4 keeps E19 open. Both can now say "applied". E19 closes once the Agda shadow (PR 1761, honesty review in PR 1769) is merged or explicitly left out.
- **Row 18:** its fixes J1–J4 have been applied (PR 1758's check). This is consistent with (G-d), since Theorem P uses FULL with `trunc` as an object atom, and the note now says so.
- **Row 39: wrong citation.** "§33.1" is the route (B) write-up of span translation. The C5⁺ gluing of (LOC-fib), componentwise with the comparison into G(Loc), whose `inv` mark is the rule's own clause, is **§31**. A §5.3 covers the transitions ("for localization …"). Cite §31.
- **Rows 41 and 44: authoring PRs named as checks.** Row 41's "bare Π: yes (PR 1599)" names the PR that wrote the (HR) clause. Name its review instead. Row 44 lists PR 1683, the PR that wrote Lemma Tr, among its checks. Its checks are PRs 1725, 1738 and 1741.
- **Rows 1 and 28, and (G-c):** PR 1595 is the in-house working-out of the steps of an external answer. That counts as an independent reading of that answer, and the row could say so.

## 3. Trying to break the corrected statement

The statement excludes opaque definitions, and a corollary covers them after unfolding. I tried closed terms of the kind that broke the last version, where the opaque point of ⟦D¹⟧ did:
1. *Points of ⟦D¹⟧ through recursors.* Examples are rec into the models (⟦D¹⟧, y, y, 1_y), or ⊤ → I → ⟦D¹⟧ through the inverse of (A1). β and (A1)'s displayed inverse join each to e x or e y.
2. *A closed point of a full sub-object with a constant test*, such as Full(⊤; p. f) with f the generator of ⟦D¹⟧. (FULL-mark) would make f `inv`. But ⟨–⟩ needs the premise, and no other former has Full as a target with a closed point, so there is no such point.
3. *Fillers from `trunc 1` on ⟦D¹⟧* (Theorem P). They are cells of level ≥ 2. They are `inv` by `grpd_2` and parallel to coherences of F(D¹), which are contractible above dimension 1.
4. *A 1-cell e y → e x.* Non-degeneracy (item 8) rules it out, and the theorem's claim that there is none agrees with F(D¹).
5. *Projections of proof-relevant schemes at closed evidence.* For (S-intro) evidence the projection is the given cell. For (S-conj) evidence it is the lid of §9.6. Both are terms glued by rows 14 and 15.
6. *Derived rules and tactics.* These are glued as their derivations (row 45), and so are not opaque.
7. *Endo-1-cells of e x.* They are glued over the contractible hom of F(D¹).

Each of these is excluded by a row of the table, or lies over a term of F(Θ). The one way the earlier counterexample worked was a symbol with no glued value, and only opaque definitions are that. So the exclusion is exactly right.

## 4. Fixes

| Row | Fix | Owner |
|---|---|---|
| 15, §40.4 | status: G1–G4 applied (PR 1755); E19 as above | owner of §40 ("Prove the whole kernel sound") |
| 39 | cite §31 for the C5⁺ gluing | same |
| 41, 44 | name the reviews, not the authoring PRs 1599 and 1683 | same |
| 1, 28, (G-c) | optional: say PR 1595 is the reading of an external answer | same |
