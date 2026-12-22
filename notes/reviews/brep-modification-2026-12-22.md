# Independent check: BREP's square law for cells between cylinders

*Thread "Verify the repaired inner interchange proof", 2026-12-22, ledger S66(c). Subject: `brep-square-law-2026-12-22.md` §4 (cells between cylinders) and §3 (apex naturality). Notation as there. x ~ y means "joined by an `inv` term". "Sketch" means the steps are named and checked for consistency, not written out. Nothing here is formalized.*

## 1. Verdict

| Claim | Verdict |
|---|---|
| Whisker statement of §4 step 1 (every whisker around C′_h comes from M) | **true in every dimension**, proved in §2 below [argument level] |
| Rest of §4: T_C ~ T_{C′} for an `inv` modification | **holds** at sketch level, every dimension, for finite globular diagrams. Step 2 is stated more simply in §3 below |
| Apex naturality (§3 of the subject) | **holds** at sketch level, every dimension |
| "Higher forms are plausible by the same method" | **not as written**: from disks of dimension 3, cells between modifications have no directed faces at all (§5). The forms need inverse cells in their statement |

So (F1), (F2) and apex naturality all hold for BREP at sketch level, and with them the square law, for diagrams whose generators have variables as faces.

## 2. The whisker statement, for all k

**Set-up.** Let h be the k-cell of D^k and p = k − 1. The cells of positive dimension of D^k form the disk E = D^p, with cells e_j^± (j < p) and e_p = h. Drop cells with a negative index, and read e_p^± as h. The hom x → y¹ containing M_h has the generators

- Q(e, i) = e · ỹ_i, S(e, i) = x̃_i · e, R(e, i) = the component of the cylinder at e, for i = 0 (C) and i = 1 (C′);
- the same letters with i = M: e · M_y, M_x · e, and M_e.

Take the lax case. Its differential is determined up to the orientation of the cells M_e:

- ∂R(e, i) = S(e, i) − Q(e, i) − R(∂e, i);
- ∂Q(e, M) = Q(∂e, M) + (−1)^{|e|}(Q(e, 1) − Q(e, 0));
- ∂S(e, M) = S(e, 1) − S(e, 0) − S(∂e, M);
- ∂R(e, M) = (−1)^{|e|} S(e, M) − Q(e, M) − R(∂e, M) − (−1)^{|e|}(R(e, 1) − R(e, 0)).

**Orientation.** For the cells M_e with |e| < p this orientation is forced. With the other one, a face of a cell M one dimension up contains a loop. Take |e| = p − 1.
- For p even it is the face with C′_h: Q(h, M) must come before C′_h, C′_h before M at e_{p−1}^−, and that before Q(h, M).
- For p odd it is the face with C_h: C_h must come before M at e_{p−1}^−, that before Q(h, M), and that before C_h.

In both cases the table of M_h also has two source points. The orientation of M_h itself is free, and only swaps its two faces. Choose it so that C′_h is in the target.

**Tables.** For 0 ≤ j ≤ p, the degree-j parts of the source (−) and target (+) of M_h are

| | − | + |
|---|---|---|
| j odd | Q(e_j^−, 1), R(e_{j−1}^+, 1), Q(e_{j−1}^−, M), R(e_{j−2}^+, M) | S(e_j^+, 1), R(e_{j−1}^−, 0), S(e_{j−1}^−, M), R(e_{j−2}^−, M) |
| j even | Q(e_j^−, 0), R(e_{j−1}^+, 0), S(e_{j−1}^+, M), Q(e_{j−1}^−, M), R(e_{j−2}^+, M) | S(e_j^+, 1), R(e_{j−1}^−, 1), R(e_{j−2}^−, M) |

*Proof.* Row p comes from ∂ of the target face, whose factors are listed under "Top level" below. For the other rows, apply ∂ to each entry of row j. The positive and negative parts of the sum are the two entries of row j − 1. The formulas only involve the indices j, j − 1, j − 2, j − 3 and the parity of j, so this is one calculation for each parity. For j even and the sign +:

- ∂S(e_j^+, 1) = S(e_{j−1}^+, 1) − S(e_{j−1}^−, 1);
- ∂R(e_{j−1}^−, 1) = S(e_{j−1}^−, 1) − Q(e_{j−1}^−, 1) − R(e_{j−2}^+, 1) + R(e_{j−2}^−, 1);
- ∂R(e_{j−2}^−, M) = S(e_{j−2}^−, M) − Q(e_{j−2}^−, M) − R(e_{j−3}^+, M) + R(e_{j−3}^−, M) − R(e_{j−2}^−, 1) + R(e_{j−2}^−, 0).

The sum is row j − 1, + minus −. The other three cases are the same kind of sum. ∎

The degree-j parts of C′_h itself are B_j^− = Q(e_j^−, 1), R(e_{j−1}^+, 1) and B_j^+ = S(e_j^+, 1), R(e_{j−1}^−, 1).

**Claim.** In the face of M_h containing C′_h, there is a nest of whiskers around C′_h. At level j its factors are

- j even: M at e_{j−2}^−, composed **after** the block at the cut below;
- j odd: first Q(e_{j−1}^−, M), then M at e_{j−2}^+, composed **before** the block at the cut below.

*Proof.* Go down in j. At each level the cell under consideration has the lower faces of M_h, given by the tables.

1. *Top level.* The face has degree p + 1.
   - For p even its factors are Q(h, M), M at e_{p−1}^+, and C′_h, in this order. C′_h is last, so its target at level p is the + entry of row p. That is B_p^+ together with M at e_{p−2}^−.
   - For p odd its factors are C′_h, then M at e_{p−1}^−. C′_h is first, so its source at level p is the − entry of row p. That is B_p^− together with Q(e_{p−1}^−, M) and M at e_{p−2}^+.
2. *From j odd to j − 1 even.* The factors at level j are Q(e_{j−1}^−, M), M at e_{j−2}^+, and the block. The first turns Q(e_{j−1}^−, 0) into Q(e_{j−1}^−, 1). The second turns R(e_{j−2}^+, 0) and S(e_{j−2}^+, M) into R(e_{j−2}^+, 1). Every partial chain is positive. After both, the chain is B_{j−1}^− plus M at e_{j−3}^−. So the block is last, and what is left around it is M at e_{j−3}^−.
3. *From j even to j − 1 odd.* The factor M at e_{j−2}^− consumes R(e_{j−2}^−, 1), which the block produces. So the block is first. Its source is the − entry of row j − 1, which is B_{j−1}^− plus Q(e_{j−2}^−, M) and M at e_{j−3}^+.

At j = 0 nothing is left. ∎

Each factor in the nest has exactly one cell of its own top degree, and this cell is M_e or e · M_y. So the factor is `inv` by (INV-fac). The subject says the whiskers are "by a cell of M on a face of h". The exact statement is that each whisker is by M_e or by the Gray cell e · M_y, with e = h allowed at the top level when p is even. The conclusion W = nest of `inv` whiskers is unchanged.

**The oplax case.** Reverse the composition along objects and the cells of even degree in the homs. This keeps the Gray kernel, since (X ⊗ Y)^co ≅ Y^co ⊗ X^co. It exchanges the lax and the oplax cylinder and keeps the direction from C to C′. So the oplax case follows.

**Test.** `tools/researcher-checks/brep-modification-2026-12-22/whiskers.py` (under a second):
- the table formulas and the nest for k ≤ 10 in the lax case; the search finds this nest and no other;
- in both lax directions and k ≤ 8: one orientation below the top; both faces of M_h decompose completely into pastings; every whisker around C_h and around C′_h, in every decomposition, has a cell of M on top.

The earlier finding that the whole hom is not loop-free from k = 2 (`archive/reviews/brep-transport-2026-12-22.md` §5) stands. Each face is a pasting, but cells from different faces form loops.

## 3. The contraction

**Step 2, restated.** Let A be the algebra before the pair (C′_h, M_h) is added, and A′ the one after. The inclusion A → A′ is a cofibration.
- *Extension.* Given a map A → X to any algebra, W is essentially surjective on the hom of possible C′_h. So some y has W[y] ~ s, and the map extends. Taking X = A gives a retraction.
- *Uniqueness.* Let (y₁, m₁) and (y₂, m₂) be two extensions. W is essentially bijective on Hom(y₁, y₂), so m₁⁻¹ ; m₂ is W[e] up to ~, and e is `inv` because W reflects invertible cells. The comparison one level up is given by the same surjectivity.

So A → A′ is a deformation retract, hence a weak equivalence. This replaces the detour through a second algebra with y′ and μ. The inverse data of M_h is unique up to coherent `inv` cells, as for any `inv` cell. [sketch]

**Writings of the faces.** The faces of M_h can be written as terms in several ways. This does not matter. Two writings have the same image under r, up to 𝔉-equality over J, so ELid on J joins them and the weak equivalence lifts the comparison. For a writing that contains C′_h, use J with a second copy of the top cell of the cylinder. A second copy of a generator does not affect strong Steinerness.

**Step 3.** r exists: with C′ sent to C and the lower M_e sent to coherences with identity image, the two faces of M_h have the same image, so ELid on the cylinder gives r(M_h), which is `inv`. r ∘ ι = id holds literally.

**Step 4.** Correct. r(T_{C′}) = T_C literally, by substitution. The two sides at h have equal image under r since the lower r(E_e) have identity images. The lift E_h satisfies r(E_h) ~ a coherence, and over J, which has no marks, joined terms have equal images, so the induction hypothesis passes on. E_h is chosen once per disk and renamed, so faces agree when Θ is globular.

**From T to the body changes.** c_C ; π_{θ′} ~ T_C(π_θ) ~ T_{C′}(π_θ) ~ c_{C′} ; π_{θ′}, and P_{θ′} is essentially injective, so c_C ~ c_{C′}. This is (F2).

## 4. Apex naturality

The context is J_n(k) with an m-cell a : c′ ⇒ c.
- *Homs.* The new apex is reached only through a, so the homs out of c′ are D^{m−1} ⊗ (homs out of c). They are strong Steiner, and the faces of the generators are unchanged. So Theorem HSS applies.
- *Images.* T at level n has image id ⊗ T⁰ on Dⁿ ⊗ K. So a · T(q) and T(a · q) both have image id ⊗ id ⊗ T⁰.
- *Which case is used.* For m ≥ 2 and n ≥ 1 the product a · q has shape D^{m−1} ⊗ Dⁿ, which is not a transfor of cones. Only n = 0 or m = 1 is needed: Proposition 3.5 and (F1) whisker the 0-level cone π by cells x. For n = 0, a · q is a cone of level m − 1, and T on it is the term over J_{m−1}(k) with q substituted. The complex D^{m−1} ⊗ K is the same one, so the images agree on the nose.
- *Assembly.* The comparisons are built one disk at a time and one face of a at a time. A comparison already chosen has identity image, so ELid applies at each step.

The substitution a ↦ x for a cell x of the actual context gives x ; T(q) ~ T(x ; q), compatibly with faces.

## 5. Higher forms

Let N be a cell between two modifications M, M′ of the same cylinders. The script tries every orientation of the cells of N, for the forced orientation of M. For disks of dimension ≤ 2 there are choices for which every face is a pasting. **From dimension 3 there is none**, in both lax directions. So the directed formula for such cells does not exist, and step 1 of the subject cannot be extended by listing whiskers. This is not an obstruction to the higher forms: all these cells are `inv`, so inverses may be used.

A form that avoids the directed formula [proposal, not checked]: let the algebra built so far have the retraction r, with r(M′) = r(M) chosen. The boundary spheres of M_h and M′_h then have the same image under r. The weak equivalence lifts this to a comparison of the two spheres by `inv` cells, hence an equivalence tr between the homs of possible M_h and M′_h. Take N_h : M_h ~ tr(M′_h). The pair (M′_h, N_h) is then contractible as in §3, at every level. What is left is to show that the cells between comparisons that arise from (F1), (F2) and (C2′) have this form.

## 6. Open items

| Item | Owner |
|---|---|
| Carry (F2) and apex naturality into `r222-full-kernel.md` §3.5, §4.2 and Proposition 4.3 | "Settle what the surface may identify" (S66(c)) |
| Higher forms, in the form of §5 | same thread |
| Changes of the bound context Δ (sketched in `r222-full-kernel.md` §3.6 while this check ran; not covered here) | same thread, as now |
| Diagrams with compound faces | S52(b2′), as now |
