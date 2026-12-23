# Check of Lemma R: the mirror disks are the disks

*2026-12-23. Thread "Check kernel derivations and decidability". Reads `descent-four-variances.md` §7, V-3a (Lemma R, PR 3735), at the coordinator's request. The question was whether the step "checked on cells" is enough by (cells). Earlier reading: `mirror-cells-img-check-2026-12-23.md` (M-1, M-2).*

## 0. Verdict

**Lemma R is not yet derived.** The statement is true in Cat_ω (§3), and the plan of the proof is right: one recursion out of D into Y with s and t exchanged, then a locus induction. But two steps rest on one fact that no rule gives.

- **G-1 (the construction).** The cell of the structure on Y needs a map Y_n → Hom^◁_{Y_{n+1}}(s_Y, t_Y). The note gets it from "iterated homs in two different gaps commute … by (arrow)". The two inputs I that have to be exchanged are not next to each other. The generic point of Y_n stands between them (§1). (arrow) moves a shape input only past a neighbouring one (sheet §11, *The other side of I*). This is the case that `collage-rule.md` §8.1 calls the limit of Lemma 1.
- **G-2 (κ).** κ is not defined without the same fact, since its transpose is the map of G-1 one level up. Even with κ given, "the cells of both sides are c_{c_x}, c_{s(n)}, c_{t(n)}" lists generators, not cells. (cells) needs Inv(Cell(κ)), that is, an inverse of Core([D, κ]) over ℕ with all parameters. Cell of a suspension contains identities, composites and cells at one pole. Computing it means computing all the homs of the suspension. So a check on generators is not enough. A proof by homs with (gen) works once G-1 is supplied (§2).

So the one missing statement is:

> **Lemma G (homs in the two gaps).** For Z, points a, b and points f, g of the hom from a to b,
> Hom^◁_{Hom^▷_Z(a,b)}(f, g) ≃ Hom^▷_{Hom^◁_Z(a,b)}(g, f), naturally in Z, by a map that is the identity at the points.

Given Lemma G, Lemma R holds by the note's recursion, with the invertibility step done as in §2. Without it, the mirror of (cells), (img), `grpd_k` and `trunc n` (V-3b, V-3c, V-5) is not derived. The reservation goes back on the sheet.

## 1. Where the two gaps are

Write a map V → Q for a generic V. A map V → [I, Z] at ◁ is a multimap (V, I ▸ Z), and at ▷ it is (I, V ▸ Z).

- *What the recursion has.* A map V → Y_n = Hom^▷_{D_{n+1}}(s(n), t(n)) is (I_y, V ▸ D_{n+1}) with the ends of I_y at s(n), t(n). D's own cell is c : (D_{n+1}, I_c ▸ D_{n+2}). Composing them gives **(I_y, V, I_c ▸ D_{n+2})**, with the ends of I_c at the poles of D_{n+2}.
- *What the structure needs.* Y_{n+1} = Hom^▷_{D_{n+2}}(s(n+1), t(n+1)), whose hom direction is I_c, standing before. A map V → Hom^◁_{Y_{n+1}}(c_{t(n)}, c_{s(n)}) is (V, I_y ▸ Y_{n+1}), that is **(I_c, V, I_y ▸ D_{n+2})**.

So I_c must move from the last input to the first, past V. When V = ⊤ the two inputs are neighbours, and (arrow) at the other side of I does it, with the ends exchanged as M-1 says. For a generic V, which is all of Y_n here, no rule reorders the input list. The interchanger of the coherence rule relates cells in different gaps of one list, but it does not change the list. So "by (arrow)" proves the step at points only. The map has to exist on all of Y_n for the recursion to give φ over ℕ.

Lemma G is exactly this step. Its two sides have the V-points (I_ab, V, I_fg ▸ Z) and (I_gf, V, I_ab ▸ Z), where I_ab is the input whose ends are the points a, b.

## 2. The invertibility step, given Lemma G

Put W := D_{n+1} = Σ_R D_n, so Y_{n+1} = Hom^▷_{Σ_R W}(N, S). Instead of a check on cells, compare the objects and homs of Σ_R Y_n and Y_{n+1}, and conclude by (gen) in the form (E′) (`core-and-points-operations.md` §2A, derived from (cells) on the sheet §8).

1. *Objects.* A point of Hom^▷ and a point of Hom^◁ between the same two points are both maps out of I with the same ends. So Core(Y_{n+1}) = Core(Hom^◁_{Σ_R W}(N, S)) ≃ Core(W) by the homs of a suspension (`descent-and-what-it-gives.md` §4.4). Again by §4.4, this is the two poles s(n), t(n). On the left, Core(Σ_R Y_n) is its two poles. κ sends them to c_{t(n)}, c_{s(n)}, with the exchange.
2. *Homs.* By Lemma G and then §4.4 (Hom^◁_{Σ_R W}(N, S) ≃ W, naturally): Hom^◁_{Y_{n+1}}(c_x, c_y) ≃ Hom^▷_W(y, x).
   - (x, y) = (t, s): this gives Hom^▷_W(s, t) = Y_n. That is the hom of Σ_R Y_n between its poles (§4.4). So κ is invertible on this hom. Its map is the identity of Y_n after the two identifications, and this has to be checked against the definition of κ.
   - (x, y) = (s, t): this gives Hom^▷_W(t, s). Its core is Core(Hom^◁_W(t, s)) = ∅ by §4.4. An object with empty core is ∅ by (gen), so it agrees with the hom of Σ_R Y_n from t to s.
   - x = y: this gives Hom^▷_W(s, s). Its core is ⊤ by §4.4, and its homs are, by Lemma G, Hom^▷ of Hom^◁_W(s, s) ≃ ⊤, so ⊤. By (E′), Hom^▷_W(s, s) ≃ ⊤. The same holds at t.
3. So κ is fully faithful on the pairs of objects and bijective on objects. (E″), the form of (E′) over pairs of objects (`wanted-rows-derivations.md` §4, Corollary 2), gives Inv(κ).

This replaces "checked on cells" with a finite computation by homs. It uses Lemma G three times and nothing else new. It is still a sketch: the identification of κ with the identity of Y_n in step 2 has not been written out.

## 3. Lemma G is true in Cat_ω

Let V ↦ V° reverse the cells of every dimension ≥ 1. By the sign in the faces of a Gray cell e ⊗ a (M-1), Σ_L V ≅ Σ_R(V°). So Hom^▷_Q(x, y) ≅ Hom^◁_Q(x, y)°. A hom of Q° is the reversed hom with its ends exchanged: Hom_{Q°}(f, g) ≅ Hom_Q(g, f)°. Hence
Hom^◁_{Hom^▷_Z(a,b)}(f, g) ≅ Hom^◁_{(Hom^◁_Z(a,b))°}(f, g) ≅ Hom^◁_{Hom^◁_Z(a,b)}(g, f)° ≅ Hom^▷_{Hom^◁_Z(a,b)}(g, f),
naturally in Z. So Lemma G is sound, and with it Lemma R and V-3 and V-5 are sound. The question is only whether the rules derive it. (−)° is the mirror at the level of objects. The kernel has the mirror only as a symmetry of its rules, not as an operation on objects. That is why no rule gives Lemma G directly.

## 4. Routes

Standards 1 and 14 apply: unknown is not a reason against, and the definition is the first suspect.

- **(a) Derive Lemma G.** Both sides are limits of the same kind, so a map between them can only come from a rule that relates the input lists (I, V, I′) and (I′, V, I). The first thing to try is the case where V is itself a hom or a suspension. By §4.4 and the recursion of D, that is the only case Lemma R needs, since V is a generic point of Y_n. If Lemma G holds for V among the disks, it can be proved by the same locus induction over ℕ, together with Lemma R. This is the route I would try first.
- **(b) Question the earlier choice.** Lemma R is needed only because (cells) and Img are stated with disks built at ◁. If Cell is defined so that it does not choose a side, the mirror of (cells) is (cells) and Lemma R is not needed. One example is the cells of the hom read at both sides, Core([D, X]) ×_{Core(X)} Core([D^M, X]), or the disks defined from both suspensions at once. (effective) and X.N were made side-free in this way, with one parameter the kernel already has (S125-G). This must still give a wanted result and not only cover the mirror (standard 14). Here it would give the mirrored (cells), (img), `grpd_k` and `trunc n`.

Owner: the author of §7, "Settle the kernel mark judgment". Until one of the two routes is done, the sheet's mirror sentence says that the mirror images of (cells), (img), `grpd_k` and `trunc n` are open at Lemma G.

## 5. Other points (they hold)

- *Base case.* Y_0 = Hom^▷_{D_1}(s(0), t(0)) with D_1 = Σ_R ⊤ = I = Σ_L ⊤, so Y_0 ≃ ⊤ by §4.4 at either side. This holds.
- *s and t exchanged.* At points this agrees with M-1 and with §3: Hom^▷ reverses what Hom^◁ keeps.
- *r : D^M → D.* r_{n+1} = Σ_L(r_n) ; φ_n is a locus induction of the same form, and it holds once Lemma R does.
- *V-3c step 1 and V-5* use only Lemma R.
