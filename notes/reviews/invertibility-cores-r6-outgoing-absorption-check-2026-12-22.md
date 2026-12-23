# Check: outgoing commas and one-step absorption (round six, revised answer)

Thread "Extend classifiers and fibration colimits", 2026-12-22. Independent reading of two notes of the researchers' revised round-six answer, as of commit 6f45371b:
- `conjectures/answered/invertibility-cores-exactness-r6-revised-outgoing-2026-12-22.md` ("Outgoing lax commas with a variable source");
- `conjectures/answered/invertibility-cores-exactness-r6-revised-absorption-2026-12-22.md` ("One-step absorption at cut one").

The question is `conjectures/answered/invertibility-cores-exactness-r6-final-prompt-2026-12-22.md`. The other notes of the answer (`-revised`, `-remaining`, `-localisation`) are read by another thread.

**Verdict: HOLDS at argument level, with three wording points (W1–W3).** At cut one, the notes prove the following from items 1–7, using L₁(t) from the question:
- H_X : D(q, 1_T) → D^e(a, t) is an equivalence over X × T;
- X → X ×_Y T is an equivalence;
- c_X and c_{T ×_{Y₀} V} are equivalences.

`-revised-check.py` reran here with the stated counts: 5,832 end-path pairs, 5,184 of them needing correction; 2,304 grade cases; 8,771 factorisation checks. It tests finite toy models of auxiliary steps only. Nothing below rests on it.

## 1. Universal cells for a variable source, and (CF-wh) (outgoing §1)

Correct.
- **Arrows.** The pseudo lift of k out of (p, r, f) is (1_p, k, id), with the counit built from min connections. The converse uses the square test and collapse: an arrow with invertible P-side and invertible filler is a lift. So the universal arrows are exactly those whose P-side and filler are both invertible. For non-groupoidal P the P-side test cannot be dropped, as the note says.
- **Homs.** The hom of D(u, v) is the comma of R(r, r′) → C(up, vr′) ← P(p, p′). Its projection to the first input is cartesian, as it is for any domain projection of a comma. This is the variance (CF-hom) asks for, and iterating gives the characterisation in every degree. I checked the first two levels by hand. The induction is routine, and the note states it in one sentence.
- **(CF-wh).** The only cells that are not invertible by construction are the interchange cells of whiskering. They are invertible because composition on homs is a functor out of the cartesian product. This gives preservation of universal cells along the tower without asking the fixed filler θ′ to be invertible.
- **Pseudo families.** The reduction to groupoidal points for pseudo families is item 6's point test, applied to the vertical side of the pseudo counit. That is legitimate.

## 2. Radial uniqueness (outgoing §2)

Correct. I traced the argument as follows.
- **The radial family.** H : A ⊗ I → A runs from jp to 1. Its P-projection is constant, its C-projection is α, and its square is α ∘ (1 ⊗ min).
- **H's components are universal.**
  - At a point, the component of H is the chosen lift (1_p, f, id).
  - At a j-globe g of A, the mixed cell of H is a cell of the hom fibration of A. Its P-component is degenerate. Its filler is the image of g ⊗ (the 2-atom of I ⊗ I), which min sends to a degenerate cell. Its C-component is θ, which need not be invertible, but it is the base component, which the criterion does not test. So the mixed cell is universal by §1.
- **The filler Θ of rH.** Θ : f ⇒ f′ is read as a cell between maps A → C. Its component at a globe g is exactly the filler of rH's mixed cell at g, the image of the same top atom of g ⊗ I ⊗ I. Since r preserves universal cells, that filler is invertible.
- **Invertibility over the whole parameter.** Read Θ as a cylinder A ⊗ I → [I, C] with fixed ends. Then:
  - the end cells are degenerate and the principal atom is invertible, so the lax detection lemma of the squares note makes the mixed cells invertible in [I, C];
  - item 3 then extends the cylinder through A × I;
  - item 6 collapses it, using invertibility at groupoidal points.

  This needs item 3's assumption for non-groupoidal W, which the question states. So Θ is invertible as a cell between maps, not only pointwise, and the comma pullback turns it into r ≃ 1 over P × C.

## 3. Absorption: the section and the boundary correction (absorption §§1–4)

Correct.
- **§1, q inverts stage cells with invertible image.** Let c be a stage cell whose image in Y is invertible. Compare c with c ∘ (δσ), where σ is the collapse and δ a section of it. They have the same grade, and the same image in Y because the image factors through σ. The kernel constructor gives ic ≃ ic′, so qc ≃ qc′ factors through the collapse. Combined with the stages passing L₁ and closure under finite pseudo colimits over T, this gives L₁(1_T). Internal iteration i^n in the slice over T is a legitimate recursion into Core(X^X) ×_{Core(T^X)} {q}.
- **§2, the section s.** The one-arrow constructor applies to the whole object B_X, since it is an operation out of B_N(X). s preserves the universal cells over the second X:
  - the off-base side is untouched;
  - the new filler is q of a stage cell with invertible image, so it is invertible by §1.
- **§3, the boundary correction.** This is the step to look at hardest, and it is right.
  - The two end paths and their preferred paths lie over the same path in N × Y, so each discrepancy is a loop in a homotopy fibre of Map(W, X) → Map(W, N × Y).
  - The kernel constructor, with the second argument fixed at a point of the fibre, is a homotopy within the shifted fibre from i to a constant. It lies over i applied to the pullback identification, which is trivial in the fibre. So i is zero on π₁ of the fibre at every basepoint.
  - One further shift therefore makes both ends homotopic to the prescribed paths, independently.
  - The index graph of T has two arrows and no composites, so no higher coherence is needed for the edge cell.
- **The gluing of l.** T's index has only pseudo arrows, so item 7 glues any family. The glued l preserves universal cells because, by the third reading of item 7, restriction is an equivalence on cocartesian maps. l lies over the first X, as the radial lemma needs.
- **§4, lh ≃ 1.** lh j ≃ j holds because j(x) lies over qx, where l restricts to s. Then §2 of the outgoing note, with u = q and C = T, gives lh ≃ 1. Together with hl ≃ 1 this proves (1).

**W1.** The proof of hl ≃ 1 over T needs a 2-dimensional compatibility: along the edge i, the edge cell of s, composed with h, must agree with the identity's edge cell, up to a homotopy, against the components h_X s ≃ 1. §3 asserts this in one sentence ("after h it is the comparison of the identity of B"). It is true:
- the kernel path lies over the given identification in Y;
- the end corrections lie in fibres over N × Y;
- so after h only the base data remain, and those are the identity's.

One explicit line would help.

## 4. Reflection in every dimension and the passage to (2) (absorption §5)

Correct.
- **Points.** Every groupoid-parametrised point z of T is equivalent to some qx. Take x from grade 0 of A₀ over tz; at d = 1 the L₁ condition puts no restriction on points. The arrow qx → z given by (1) is invertible by L₁(1_T).
- **Reflection.** Taking the fibre of (1) over (x, z₁) identifies the hom T(qx, z₁) with the restriction of Y(ax, tz₁) to equivalence arrows. That restriction is a full sub-object on points, so it reflects collapse. With σ_j = Σσ_{j−1}, t reflects invertibility of the principal cell of every j-globe, with no condition on lower faces.
- **The passage to (2).** Restrict (1) along the constant arrows Y → V.
  - On the B side this gives X ×_Y T.
  - On the A side an arrow whose image is invertible as a cell between maps has invertible mixed cells, by reflection, so it factors through W × I by item 3.
  - It is invertible at points, so it collapses by item 6.
  - So the A side is X ×_T T ≃ X, and X → X ×_Y T is an equivalence.

**W2.** The first sentence of §5 says "every such arrow is invertible by §1". The reference is to §1 of the absorption note itself (L₁(1_T)), not to the outgoing note. Say so.

## 5. The telescope and the two base changes (absorption §6)

Correct.
- **c_X, source side.** For fixed first grade r:
  - the prefix n ≤ r collapses to its last vertex, by the grid note's row induction with the cutoff r a free coefficient;
  - the tail is reindexed by n = r + k;
  - the section (x, k) ↦ (x, i^k x) and the projection interleave the shifts, using the kernel constructor on the pair (y, i^k x), which have the same grade and Y-image;
  - the split-pair lemma and Q(X × N, 1 × s) ≃ X then give Q(X ×_Y X, 1 × i) ≃ X.

  This part uses only the kernel constructor, so it holds at every cut, as the note says.
- **c_X, target side.** T ×_Y X ≃ X is (2). Both sides project compatibly to X, so c_X holds.
- **c_{T ×_{Y₀} V}.** T ×_Y Z is D^e(t, t), whose target projection is cocartesian by outgoing §1, since t passes L₁. Item 7 then gives the base change. This does not use (1).

**W3.** The revised note's table credits c_X to "one-step absorption and outgoing commas". Only its target side uses them. Its source side is the telescope argument, valid at every cut. A short remark in the note would record this.

## 6. What this leaves open

- **c_{V ×_{Y₁} X}, and with it c_T.** These are the source-variable comparison of `-revised` and `-remaining`, which the other thread is reading. Owner: "Get the groupoid core by comprehension".
- **Cuts d ≥ 2.** Not touched by these notes: the higher constructor needs a whole d-boundary. Same owner.
- **Agda.** None for these arguments. They are at argument level, like the question's own facts.

## 7. Addendum: the point step (2026-12-22, later)

A gap was found today in a cut-one outline. That H_X is an equivalence does not by itself make every arrow of T invertible. It does so only if every point of T is joined to some qx by an invertible arrow. Counterexample: T = D¹, Y = X = ⊤, q = 0.

The absorption note, and this review, do not use that inference. The chain is:
1. **L₁(1_T) comes first, from §1 of the absorption note, not from (1).**
   - The stages pass L₁.
   - q inverts stage cells whose image is invertible, by the kernel constructor and collapse.
   - So q passes L₁.
   - Closure of L₁ under finite pseudo colimits over T is a fact of the question, proved by induction on the cut with any base. Applied to the pseudo presentation of T = Q(X, i), it gives L₁(1_T).
   - The counterexample is not of this form: D¹ is not the pseudo coequaliser of ⊤ along q.
2. **The proof of (1) does not use points of T at all.** §2 uses L₁(t) for the stability of B, and §1 for preservation. §3 glues over T's pseudo presentation. §4 uses the radial lemma.
3. **The point statement is derived after (1), in §5.**
   - Every groupoid point z of T is equivalent to some qx: take x from A₀ at tz, and lift the identity crossing by (1).
   - The lifted arrow is invertible by L₁(1_T), from step 1.

So the verdict of §§3–5 stands. A cut-one outline that tries to get invertibility of T's arrows from H_X, or from h_{XT}, needs step 1 instead: the closure argument applied to the cocone. That is the missing link, and it is available.
