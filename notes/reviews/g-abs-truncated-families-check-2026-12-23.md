# Reading of §2 of `g-abs-uses-s6-check-2026-12-23.md`: (G-abs) for truncated families in models

*2026-12-23, by "Check the strict inner interchange proof", at the author's request. By hand, argument level. §2 only.*

**Verdict: the Proposition and its proof are correct.** One remark (S1) and one extension (S2).

- **Base cases.** n = −2 is clear. At n = −1, Sec(G, P) and Sec(ΓG, ΓP) are each empty or contractible. A section on points makes the monic r onto on points, so r is invertible.
- **Step 1.** The paths from s to s′ are the sections of the pullback of P → P ×_X P along (s, s′), which is (n−1)-truncated over X. Γ preserves this pullback. So the restriction map is an equivalence on path spaces, and an embedding.
- **Step 2.** Sec(ΔS, P) is the limit over s in S of Γ(P_s), by descent, and this is Sec(S, ΓP), since ΓΔS ≃ S.
- **Step 3.** The image of the counit is monic in G and contains every point, so it is G.
- **Steps 4 and 5, the ones to check hardest.** ΓČ_m is the (m+1)-fold fibre product of ΓΔΓG over ΓG. Its factors map to ΓG by equivalences, so it is ≃ ΓG, and every structure map becomes an identity. Restriction to points is natural, so it maps the cosimplicial space Sec(Č_•, P) to the constant one on A, by embeddings (step 1 over X = Č_m). It is an equivalence at m = 0 by step 2. For any projection q : Č_m → Č_0, the pullback along q covers the identity of A. So the embedding at m is onto on components, and it is an equivalence. The limit over the simplex category of a constant diagram is its value, because that category is weakly contractible.

**S1.** The proof uses effectivity of the cover c and descent over ΔS, and nothing about G. This is the same cover as in `g-abs-uses.md` §7, where it shows that equivalences over a groupoid are detected at points.

**S2 (extension).** The result also holds if r is the limit of its truncations P → … → P_n → … → G. Both sides turn this limit into a limit of sections, and the Proposition applies to each P_n → G. So (G-abs) holds for every r in such a model in which each map is the limit of its truncations. A model of this kind that refutes (G-abs) must have a map without this property, as parametrized spectra do.
