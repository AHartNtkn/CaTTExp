# Check of kernel-soundness §40: the arguments of §40.2, the theorem, and the table

*Thread "Check the strict inner interchange proof", 2026-12-22, at the coordinator's request. Subject: `kernel-soundness.md` §40 (PR 1745, with the edits of PRs 1741, 1755 and 1757), against `spec/kernel-summary.md` on main. "A" is `homotopy-canonicity-marked-gluing-analysis-2026-12-22.md`, "III" its descent part. By hand, argument level; nothing here is machine-checked. The author of this check wrote the current form of the cone rule (PRs 1713, 1731), so §1 checks the gluing against the rule, not the rule itself.*

## 0. Verdict

**The gluing covers the current rules. The theorem is false as stated, because its kernel includes opaque definitions. Without them it stands, and with them it holds after unfolding (§2).**

| Item | Verdict |
|---|---|
| (a) cone cells u, w | **Holds**, for every choice of u and w. The reason given was not enough; §1 gives the computation |
| (b) DESC-tr | **Holds, with one missing step** (the displayed family's map to G of the syntactic one) and two corrections |
| (c) κ_v at odd d, its mark, (CF-hom) | **Holds.** One reason is replaced |
| (d) dinv, dλ, dρ | **Holds**, with two cases kept apart |
| (e) opaque definitions | **Wrong.** Counterexample in §2 |
| Theorem C5⁺ | **False with opaque definitions**, repaired in §2 |
| Table | One rule family has no row; rows 6, 18 and 41 were marked checked without an independent check of the argument they rest on. §4 supplies the three checks |

## 1. (a) The cone cells u and w

*The rule.* G is the generic model on the carriers ∀Δ.X_i, rec_X : G → X is the leg, κ : rec_G ≅ 1. At Φ not an X_i the rule gives u : Φ(rec_X)·π_G ≅ π_X over Γ, Δ, and w : u[G] ≅ Φ(κ)·π_G. Both are chosen data. So the gluing must give a displayed cell over the *given* u, and one over the *given* w.

*What §40.2 said.* It took w from A §6's sentence on composition and unit laws, "with its path in D, since κ is in D". That gives some displayed unit law. It does not show that the displayed law lies over w. A path in D from another cell to w is what has to be produced.

*The computation.* Write F for Φ, M for the glued generic model, h for rec, and h_G : M → M for its instance at M. Let p′ be the displayed identity chart, over π_G : ∀Δ.Φ → F(M) (A §6: q = Λ(F(h_X)) has inverse π_G). Define the displayed leg at every model σ by

  π′_σ := F(h_σ)′ ∘ p′, moved along u_σ : F(h_σ)·π_G ≅ π_σ.

This is stable under substitution, because u is one term over Γ, Δ.

- *Displayed u.* Its source is F(h_X)′ ∘ π′_G, and π′_G is F(h_G)′ ∘ p′ moved along u[G]. Its target is F(h_X)′ ∘ p′ moved along u. Take F(h_X ▹ κ)′ ∘ p′. It lies over u exactly when F(h_X)·u[G] and F(h_X)·F(κ)·π_G agree. The cell F(h_X) ▹ w says that they do. So **w is already used to glue u**.
- *Displayed w.* Put a := u[G], b := F(κ)·π_G, h := F(h_G). Displayed u at G has the filler (h ▹ w) ; a. Displayed F(κ)·π_G has the filler given by the naturality of κ at a. The two displayed cells F(h_G κ)′p′ and F(κ h_G)′p′ are joined by ν : h_G κ ≅ κ h_G, which is the naturality of κ at κ with κ cancelled. It remains to compare two cells between h·a ; a and (κh)·π_G ; a:
  1. h·a ; w, then the naturality of κ at a;
  2. (h ▹ w) ; a, then ν.

  Compose both with w on the last factor. By the naturality of κ at the cell w, the first becomes h·a ; w, then (h ▹ w) ; b, then the naturality of κ at b. By interchange, the second becomes the same two cells followed by ν. The naturality of κ at b = F(κ)·π_G is ν, by the definition of ν. Composing with w is an equivalence, so the two agree. Hence the displayed cell lies over w.

Nothing here uses which u and w were chosen, or that the pair is unique. All cells used are in D. The space of strong maps M → M is contractible, so ν and its higher versions carry no further choice. The calculation uses only that F is functorial on strong maps, so it holds in the span diagrams of A §5 with F^J, and relative to prescribed ends, where the ends use their own u and w.

*Two corrections of wording.* The primitive cells are **one** instance of the old cone_h, at rec_X, and one unit law, not two instances. For a general h, cone_h is a composite of u_σ⁻ˡ, Φ at the cone cells of the X_i and u_τ, so it is glued as a term.

## 2. Opaque definitions and the theorem

**Counterexample.** Take Θ = (x, y : ⋆, f : x → y), so ⟦Θ⟧ = ⟦D¹⟧. Let o be the opaque definition with empty arity, type ⊤ → ⟦D¹⟧, no marks and body η_x. Then o[] is a closed derivable 0-cell of 𝒦(⊤, ⟦Θ⟧) in "the whole kernel, every rule of §§1–9". The theorem gives a variable v ∈ {x, y} and a cell of D from o[] to η_v. There is none:
- The rules read only the interface of o. So every derivation stays sound when o is interpreted as *any* point of ⟦D¹⟧, and not only as its body.
- If v = x, interpret o as y. If v = y, interpret o as x. Then D gives an equivalence between the two objects of ⟦D¹⟧, which is false.

§40.2 (e) goes wrong at the downstairs part. A glued value of o[σ] must lie over the syntactic term o[σ]. The value of the body lies over b_o[σ], and no cell joins the two (`chosen-cells.md`: "an opaque constant has no cell to its body"). "The gluing never needs a value for o other than this one" is the claim that fails.

This is not a defect of the rule. A closed term of an opaque name is not meant to compute, as with Agda's `opaque`.

**Repair.**
- State Theorem C5⁺ for the kernel without opaque definitions.
- *Corollary (opaque definitions).* Let a : e_Θ w → e_Θ w′ be a closed derivable k-cell that may use opaque definitions, and |a| its unfolding. Then |a| is a closed derivable cell with the same ends, because e_Θ w and e_Θ w′ contain no opaque symbol. So |a| is joined to some e_Θ v by a cell in D.

The corollary uses the conservativity of opaque definitions (spec §1.5). That is Agda-checked given that marks are stable under unfolding, and the stability is argued for the kernel's mark judgment (`opaque-definitions.md` §4.3, S76(a)).

**The rest of the statement is right.** The ends are fixed, D contains evidenced cells, and k = 0 has no ends. Injectivity in the corollary also follows from the theorem one dimension up, applied to a cell of D and its inverse data. (G-a)–(G-d) are the global inputs the rows use.

## 3. (b), (c), (d)

**(b) DESC-tr.** The four steps are right, with these changes.
- *Missing step.* Step 2 obtains the family V over ‖S_Y‖_{n+1} from DESC-tr in C. A glued family also needs a map V → G(H) ×_{G‖Y‖} ‖S_Y‖ over the syntactic glued family H. It exists: G(H) → G‖Y‖ has n-truncated fibres by (e) of §39.4, so its pullback to ‖S_Y‖ is a family of the kind DESC-tr treats. Over S_Y the map is given, by the displayed family and the syntactic comparison. DESC-tr in C includes all maps, so it extends to ‖S_Y‖ uniquely.
- *Lifts of cells.* The hom of triples is the pullback of three homs over a fixed base: cells of [V, V′], cells into G(H′), and syntactic cells. Base change along Y → ‖Y‖ is an equivalence on the first two by DESC-tr in C and on the third by the rule and Part I. So it is an equivalence on the pullback, at every prescribed boundary. "Their sources are cells of complete objects" is not the reason.
- *S_Y is a groupoid* because the premise `Y grpd_1` holds on triples. (e) alone only gives that GY is one.
- *Truncation of the total space.* The base ‖S_Y‖_{n+1} is a groupoid and the fibres are n-truncated, so the total object is `grpd_{max(n+1,1)}`. It is then complete, and its map to GH is right.
- The mark on ‖Y‖_{n+1} is the declared mark of its sort (BREP-mark), so step 1 also holds at n + 1 = −1.

**(c) Descent data.**
- *Odd d.* "The displayed value does not depend on the orientation" is not a reason, since the two composites have different ends. The reason is III's: the hom maps of a cocartesian fibration are fibrations "with the indicated variance", so at odd d the distinguished lift is the one with prescribed target, and III §2's comparison with it is the displayed κ_v. (R1) makes it an equivalence at marked v.
- *The reading of the mark* holds as written.
- *(CF-hom).* The generic pair is one of the pairs x, y : T → E that the earlier form covered, at T = E × E. The other pairs are now terms. So the current rule asks for less than what was glued.

**(d) Evidence.** By spec §3.7 there are two cases.
- *e = inv(t; s, s′, l, r; e_l, e_r).* The four cells are e's own components, and they have their own displayed values. The displayed l and r are equivalences by e_l and e_r. So the displayed t has inverses on both sides, and the displayed s and s′ are equivalences.
- *Every other form.* The four cells are the (DES) operations at t, carrying e. Their displayed values are chosen over those operations, as in A §1's destructor argument, after the displayed t is known to be an equivalence. For cyclic certificates this order matters (A1 of the §39.6 check), and §39.6 keeps it.

## 4. The table

**Missing row: object marks.** The sheet's §4 gives Γ ⊢ D m by one clause per object former, closed under entailments, and its §6 gives the mark on μΔ and the five ways a map gets the relative `grpd_k`. Row 5 covers only the rules that *read* object marks. The cover exists:
- the clauses and entailments that compute a datum are terms, and (O-init-g) with ⊗ sources is the core coreflection (`kernel-soundness-39-1-39-4-check-2026-12-22.md` §2, items 2 and 3);
- the mark on μΔ, for unbased sorts and for a marked base, is §39.2 with F4 (PR 1669);
- for the relative mark on a map: k-conservative maps contain the equivalences and the maps with a `grpd_k` source, and they are closed under composition. The glued map is k-conservative when its two parts are, by joint detection. The declared case and the structure map of a sort are F3 and F2 (PR 1677).

It is now row 46.

**Row 6, (LIFT-inv).** PR 1611 is the PR that wrote `marks-soundness.md` §12, not a check of it. The filed check covers §12.4 only. I read §12 (1) and (2) for this review, and they hold:
- (1) uses a finite evidence term, and a cell with inverses on both sides is invertible in any (∞,ω)-category.
- (2) In (a′) an equivalence of homs reflects invertible cells. In (b′) the sub-object contains the inverse and the witnesses, so the cell is invertible there.

**Row 18, (T-hom-pt).** Its gluing (`t-hom-pt-soundness-and-gluing-check-2026-12-22.md` §2) was written by the owner of §40, as part of a check of the rule. So nobody else had read the gluing. I did, and it holds.
- Every object of the displayed S lies over a closed point, so the premise applies at every pair of objects of S. This is the only place where generic *points* are enough.
- The displayed hom is Hom_S(p, q), because G = E(⊤, –) preserves this limit.
- The filler lies over the syntactic one, since the two are parallel cells of level n + 1 in [S_W, GC], and that is `trunc n`.
- At the apex of a span, the pair of points is a pair of families generated at the apex, as for FULL-uni.

**Row 41, (SLOT-coh) for bare Π.** The review of PR 1599 passed the text and the Agda. The ledger (S40) still lists the planar case of the soundness argument as "to be checked": that the operad presented by the cylinder of Π is the discrete operad P. Here is a proof.
- *Claim.* Let P′ be the planar ∞-operad presented by nodes f₀, f₁, maps e_x : (x, 0) → (x, 1), and one square s_f : f₁ ∘ ⟪e⟫ ⇒ e ∘ f₀ for each node f. Then the space of operations of P′ over a tree T of O_Π, with input levels iₖ and output level j, is contractible if every iₖ ≤ j, and empty otherwise.
- *Proof.* The free planar operad on this cell complex has as operations the trees whose vertices are f₀, f₁, e_x or squares s_f with a coordinate in [0, 1]. A tree with k squares gives a cube Iᵏ. Planar operads have no symmetries, so nothing else is identified. For j = 0 there are no e's or squares and the space is a point. For j = 1, a vertex of the complex is a cut of T: the set of nodes at level 0, closed under passing toward the inputs. A node with an input path from a leaf at level 1 cannot be in it. So the cuts are the down-closed subsets of a finite poset, which form a distributive lattice. A square moves one node across the cut, and the squares of one tree lie at pairwise incomparable nodes. So the complex is the cube complex of that lattice, whose cubes are the intervals [I, I ∪ A] for an antichain A of minimal nodes outside I. It is a cubical subdivision of the lattice's order complex. The lattice has a least element, so it is contractible. ∎
- So P′ ≃ P. Algebras of P′ in Q are pairs of O_Π-algebras with components e_x and an invertible square for each node. Since O_Π is free, that is Fun(Δ¹, Alg_{O_Π}(Q)). This is the statement `slot-coherence.md` §2.5 needs, and it does not use Squier's theorem.

The general rewriting form, and Π with cells, stay open under E20.

**Row 42, (A1) and (a′).** The cited sections do not treat them. Both are immediate:
- *(A1).* I is initial for a point. The displayed initial algebra over I is the free triple on D⁰, which is A §1's (P, ⟦P⟧, e_P) at P = D⁰, and it is the terminal triple up to D.
- *(a′).* The displayed parts of C/⟦Dⁿ⟧ and of lim_{(Dⁿ)°}(const C) are the residual and limit rows of A §2 at S. The displayed κ_n is the pullback of the comparison S/Dⁿ → lim_{(Dⁿ)°}(const S) in C over the same comparison for GC. Both comparisons are equivalences in C, and the syntactic κ_n is in D. Joint detection gives the claim.

**Row 45.** It should also name the instances listed at the end of the sheet's "BREP" part and of its §8 (colimits, ⊗, residuals, pairing, evaluation, (GB-cut), (GB-dcut)). They are derived, so they are glued as their derivations.

**The other rows.** Every remaining rule of the sheet has a row. For rows 21–27, 33, 34, 36 and 37 I compared the cited section with the rule, and it treats the current form. For the others I checked only that the cited PR or review exists and has that subject.

## 5. What was not checked

- Parts I and II, and the inputs (G-a)–(G-d).
- Theorem T, Theorem P and Lemma F beyond their filed reviews.
- (SLOT-coh) over contexts with cells (E20).

No new open item. E17 and E18 close with the fixes, which are applied to §40 in the same PR.
