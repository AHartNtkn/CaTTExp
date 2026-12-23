# Check of `g-abs-uses.md` §6, and (G-abs) for truncated families in models

*2026-12-23, by "Find unbiased rules for the kernel", who did not write §6. By hand, argument level. Read: §6 only. §§5 and 7 are **not** checked here. §2 below is new; it is checked and correct (`g-abs-truncated-families-check-2026-12-23.md`).*

## 1. The model of parametrized spectra

**§6 holds**, to the extent it states: the general rules (BREP, DESC, (FIB-tr), chapter 8) are taken from the general claim about ω-categories in an ∞-topos, as in `primitive-rules.md` §4, and I did not check that claim.

- *Points.* ⊤ = (pt, 0), and Map(⊤, (S, E)) = S, since a map 0 → E_s is no choice.
- *Monic maps.* (T, F) → (S, E) is monic iff T → S is, and F → E restricted to T is an equivalence, because a monic map of spectra is an equivalence. So a monic map that is onto on points is invertible.
- *Fibres.* The base change of (T, F) → (S, E) along the point s is (T_s, fib(F → E_s)). A map over (S, E) that is invertible on all of these is invertible on spaces, and on spectra by comparing the two fibre sequences over E_s.
- *(G-abs) fails.* The fibre of 2 : (pt, Hℤ) → (pt, Hℤ) at the only point is (pt, Σ⁻¹Hℤ/2), which has exactly one point. So t(g) exists. A section would be a map s of spectra with 2s = 1 in [Hℤ, Hℤ] = ℤ.
- *Tests at points.* The rules that conclude a mark from a generic point ((GLB), (MIX-intro), (tr-lift), (tr-cc), (GRPD-intro), and the ∀-clauses of the marks) ask that a map between objects over some base be invertible, for example the hom clause of `cocart` at a pair of points. The third fact covers all of them, and the second covers FULL and (EQ-pt).
- *(CYL-ind).* A path between points of G is a path in S. So the rule is path induction in a space.

## 2. The limit is on the fibres, not on G

§4 of `primitive-rules.md` shows that such models have (G-abs) when G is truncated. The truncation is needed only for the family:

> **Proposition [argued].** Let 𝒳 be an ∞-topos with global points Γ, whose left adjoint Δ is fully faithful, and suppose that a monic map that is onto on points is invertible. Let r : P → G be n-truncated for a numeral n, with G arbitrary. Then restriction to points, Sec(G, P) → Sec(ΓG, ΓP), is an equivalence. So (G-abs) holds for r.

*Proof.* Induction on n, for all G at once. For n = −2 both sides are contractible. For n = −1, a monic map with a section on points is onto on points, so it is invertible. Let n ≥ 0.
1. *Restriction is an embedding, over every base X.* The paths between two sections s, s′ over X are the sections of an (n−1)-truncated map to X. The induction applies to it.
2. *It is an equivalence over X = ΔS.* By descent, objects over ΔS are families over S of objects of 𝒳. So sections over ΔS are families of points, and ΓΔS ≃ S.
3. *A cover.* Let c : ΔΓG → G be the counit. Its image is monic in G and contains every point, so c is an effective epimorphism, and G is the colimit of its Čech nerve Č_•. Hence Sec(G, P) = lim over m of Sec(Č_m, P).
4. *All Č_m have the same points.* Γ preserves limits and inverts c, so Γ Č_m ≃ ΓG for every m, and all structure maps become identities. By 1, the spaces Sec(Č_m, P) are sub-objects of the constant one, A := Sec(ΓG, ΓP). By 2 the one at m = 0 is all of A.
5. Each Č_m has a projection to Č_0. An element of A extends over Č_0, and its pullback along the projection extends it over Č_m. So every Sec(Č_m, P) is all of A, and the limit is A. ∎

*Checks.*
- In parametrized spectra an n-truncated map (T, F) → (S, E) has F ≃ E|_T, so sections are those of T → S. This agrees.
- In §6 the fibre Σ⁻¹Hℤ/2 is not truncated as an object of 𝒳. This agrees too.
- For n = 0 this is the model form of Proposition 2 of `g-abs-germ-separation-check-2026-12-23.md`.

*What it means.*
- No model of this kind refutes (G-abs) for families in n-types, whatever G is. In particular none refutes the case of 1-types. (Later the same day: a model that is not an ∞-topos does, `../g-abs-one-type-fibres.md`, unchecked.)
- It is not a derivation in the kernel. ΔΓG is not an object that the kernel can form. At n = 0 the kernel proof avoids it, because M := Full(P; E_p → ⊤ inv) is a sub-object. At n = 1 the corresponding thing is the object of pairs (p, e : p ≅ t(r p)). It is not a sub-object of P, and I know no kernel former that gives it.
- A family with fibres that are not truncated has no uniform derivation, by §6.

## 3. Open

| Item | Owner |
|---|---|
| ~~(G-abs) for families in n-types, n ≥ 1: a derivation in the kernel~~ | none uniform in the term exists, by `../g-abs-one-type-fibres.md` (unchecked) |
| Independent reading of §2 | asked of "Check the strict inner interchange proof" |
| §§5 and 7 of `g-abs-uses.md` | the reader that its author asked the coordinator for |
