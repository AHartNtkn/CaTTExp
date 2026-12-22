# Check of `kernel-soundness.md` §§48–49: a fibrant presentation of the gluing, and an injective unit

*2026-12-22, ledger E11. By "Verify the repaired inner interchange proof", at the coordinator's request. Text: PR 2295 (§48) and PR 2304 (§49). By hand, argument level. Read with it: §§23–28, 34, 37–40, 46.3 and 47 of that note, `theorem-r-proof.md` §§0–3, `models-comparison-extensions.md` §§B.2–B.3, and Parts I–II and §1 of the filed marked-gluing answer.*

## Verdict

**The construction is right, and the model-category steps hold after one repair (§1). But the section as written presents the wrong gluing (§2), and it does not give what is needed over the cubes (§3).** Both have short repairs, given here. With them, the assumption (G-pres) is discharged for the gluing that C5⁺ and (CYL-ind) use.

**§49.1 (the injective unit) fails as written, in three places, and its proviso is false. The statement is true after changing the choices in Theorem L (§6). It is not needed.** **§49.2 (the small set) is right in substance:** the closure is small and initial models stay initial, but the count and the list need corrections (§4).

| Asked | Answer |
|---|---|
| Is every object cofibrant? | **Yes.** Cofibrations are the monomorphisms, and localising keeps them |
| Is evaluation P → Y_𝒱 × Y_𝒱 a fibration? | **Yes, but not for the reason given.** It needs that − × N[1] preserves the local equivalences. Lemma A proves it |
| Does the pullback present the pseudo comma? | **Yes** |
| Can the lifts be chosen so that π is strict? | **Yes**, and the projection to Y_𝒱 at the same time |
| Is a second universe needed? | **No.** One universe is enough even for the full 𝒱. The small-set version also works, but the closure has to be stated more carefully (§4) |
| Is it the right Gl? | **No.** It is the unmarked comma of §23. The current argument uses the marked gluing (§2) |
| Do Lemma 2.1 and §26.3 item 3 then apply "verbatim"? | **Not quite.** One needs a Reedy fibration of cube diagrams over the syntax. Lemma B gives it (§3) |

## 1. The four steps

**Cofibrancy.** ∅ → X is a monomorphism. So G is presented by a map G̃ : Y_𝓕 → Y_𝒱 between fibrant objects, unique up to homotopy. G must be a functor of *oriented* categories; `archive/reviews/c5plus-gluing-check-2026-12-22.md` §2 has that. G̃ need not preserve chosen fillers, and nothing uses that it does.

**The arrow object.** §48 uses "the cartesian internal hom of 𝓜_or". The internal hom of presheaves exists. What has to be shown is that it is homotopically right after localisation. That is not automatic, and §48 cites Lemma 2.1 "at the poset Δ¹". Lemma 2.1 rectifies a diagram over □. It says nothing about this internal hom, and Δ¹ is not a shape of □. For ordinary categories J the statement is true:

> **Lemma A.** For an ordinary category J let NJ be the presheaf of sets NJ(θ) := Cat([k], J), for θ a wedge of k suspensions. Then L(X × NJ) ≃ LX ⊠ J, naturally in X, where L is the localisation to oriented categories and ⊠ is that of H2(b). So − × NJ preserves local equivalences.

*Proof.*
1. *J = [n].* Both sides preserve colimits in X, since products with a fixed object do so in simplicial presheaves, and − ⊠ J does by H2(b). So take X = yθ. There θ ⊠ [n] is the product θ × [n] of oriented categories, because the homs of [n] are empty or a point. The nerve is fully faithful and preserves products. So yθ × N[n] = N(θ ⊠ [n]), which is already local.
2. *General J.* θ ↦ [k] is a functor p : Θ^or → Δ, and NJ = p*(nerve of J). So NJ is the homotopy colimit of the N[n] over the simplices of J. Both sides preserve this colimit. ∎ *(For J with isomorphisms, such as 𝔼, this uses that ⊠ preserves colimits of ∞-categories in J too, which is at the same level as H2(b).)*

*Consequence.* Let K ⊂ NJ be a finite union of nerves of faces of J. By gluing along monomorphisms, − × K preserves local equivalences too. So for a trivial cofibration A → B, the map (A × NJ) ∪ (B × K) → B × NJ is a trivial cofibration. Therefore, **for Y → Z a fibration, Y^{NJ} → Y^K ×_{Z^K} Z^{NJ} is a fibration.** At J = [1], K = two points and Z = pt, this is step 3 of §48. I do not claim that 𝓜_or is cartesian closed as a model category. Only ordinary categories J are needed.

*Notation.* Δ¹ in §48 must mean N[1], the walking arrow, which is the representable y(S(∗)). It is not the simplicial interval of 𝓜_or. The power by the interval is the path object, and the comma would become the space of equivalences S ≃ GX. This is the same confusion as in the withdrawn PR 2273.

**The pullback.** It is a pullback of a fibration, with all objects fibrant, so it is a homotopy pullback. The hom between (S, X, s) and (S′, X′, s′) is 𝒱(S, S′) ×_{𝒱(S, GX′)} 𝓕̂(X, X′), with an identification in the middle. That is the pseudo comma, and it is the hom of the filed answer's §1. Y_Gl → Y_𝒱 × Y_𝓕 is a fibration, and Y_𝒱 is fibrant, so π is a fibration.

**Strict lifts.** An algebraic structure is a choice of filler for each generating trivial cofibration A → B and each A → Y. Given A → Y_Gl, take the chosen filler of its image in Y_𝓕 and lift along π. This is possible because A → B is a trivial cofibration. So π preserves the choices, and S_L(π) is strict. Lifting along Y_Gl → Y_𝒱 × Y_𝓕 instead makes both projections strict. The structure on Y_𝓕 is fixed first, so the unit 𝓕 → S_L(Y_𝓕) is not disturbed.

## 2. Which gluing

§48, like §47, glues 𝒱 along G = 𝓕̂(⊤, –), with 𝓕̂ the oriented category presented by the syntax. That is §23's gluing. It was replaced:
- FULL with finite marks fails there, since its test is not invariant under tower-sourced equivalences (§§34–35, 38);
- §40.1 and §46.3 glue in **C**, the inductive categories, over the **marked presentation E_D** (Part I), and keep only the triples with **s right** (Part II).

So C5⁺ and (CYL-ind), which §47 lists as consumers, do not use the category that §48 presents. *Repair:*

1. Replace 𝒱 by C, 𝓕̂ by E_D, and G by E_D(⊤, –). E_D is an object of 𝒪(C), which is what 𝓜_or presents (Part I). Steps 1–5 are unchanged.
2. Let Y_Gl^r ⊂ Y_Gl consist of the simplices all of whose vertices are triples with s right. *The inclusion is a fibration.* "Right" is invariant under equivalence. Given a trivial cofibration A → B and B → Y_Gl with A landing in Y_Gl^r, every object of B is equivalent, after localisation, to one of A. So its image is right, and B lands in Y_Gl^r. The lift is unique.
3. So Y_Gl^r is fibrant, it presents the full subcategory of right triples, and Y_Gl^r → Y_{E_D} is a fibration. ∎

§47 must be read over this gluing too. Its rows then have to be the marked ones, which are those of §40.3, with closure of right maps from Part II. Its limits row, for example, needs that right maps are closed under limits, which Part II §2 gives. I have not reread the rest of §47; "Review the Rocq port" has it.

## 3. Over the cubes

§48 says that Lemma 2.1 applies to Gl, "and so does §26.3 item 3". Lemma 2.1 gives some Reedy fibrant diagram presenting J ↦ Gl^{(J)}. It gives no strict map from it to the diagram for the syntax. But the interpretation has to lie strictly over the syntax at every cube shape: the strict pullback over the syntax is done "first the syntax in cubes with prescribed ends, then the glued values over it" (§28). This needs a Reedy *fibration* over □.

> **Lemma B.** For Y fibrant put Y_J := Y^{NJ}, J ∈ □. This is a strict functor □^op → 𝓜_or with Y_pt = Y. It is Reedy fibrant and presents J ↦ 𝒱^{(J)}. If π : Y → Z is a fibration, then π_• : Y_• → Z_• is a Reedy fibration.

*Proof.* The matching object at J is Y^{∂J}, where ∂J ⊂ NJ is the union of the nerves of the proper end faces; two faces meet in a face or not at all. Apply the consequence of Lemma A at K = ∂J. Y^{NJ} presents 𝒱^{(J)} by Lemma A and adjunction. ∎

- This replaces Lemma 2.1's rectification and fibrant replacement by an explicit diagram.
- Powers preserve pullbacks. So (Y_Gl)_J is literally the comma of (Y_𝒱)_J and (Y_𝓕)_J, which is §47's Gl^J ≃ 𝒱^J ↓ G^J. The same holds for right triples, with every vertex of the diagram right.
- Fillers and packages are then chosen over the syntax's choices by the relative form of Lemma S, using that π_• is a Reedy fibration. Lemma 2.3 is already stated for a fibration q.

*PR 2273 does not come back.* That version marked every arrow of J. Here NJ is unmarked, so N[1] is the walking arrow. The factor 𝔼 is an ordinary category with inverses, and N𝔼 is locally a point, as it should be.

## 4. Size

**One universe is enough, with the full 𝒱.** Let U be the universe of H7 and let 𝒱 (or C) be the category of U-small objects. Its objects form a set, so Y_𝒱 is a presheaf of simplicial sets in the ordinary sense. 𝓜_or, on all simplicial presheaves on the small category Θ^or, is a model category whose objects form a proper class, as model categories usually do. Nothing in §48 or in Theorem R forms a set of all its objects. So H7′ can be dropped. A second universe is only a convenience, for treating 𝓜_or itself as a set.

**The small-set version (§49.2) works too, after corrections.** §49.2 adds one output for each finite tuple of *objects* and each former kind, and bounds the stage by |𝒪_n|^{<ω} · ℵ₀. That is not enough: a pullback depends on its two maps, a signature on its cell parameters, Full on its body. *Is the closure still small? Yes.* Homs of 𝒱 are U-small, and a Full or Sub object of L is a choice of components or cells of L. So each stage adds U-few outputs, the inputs are finite, and the ω-step union is U-small. The remark "the syntax is countable" bounds the number of formers, not their inputs. Also, "the slices 𝒱/GM" must be struck from the list: a slice of 𝒱 is not an object of 𝒱, and it is as large as 𝒱. What is added is the initial algebras found in it. So take 𝒱₀ ⊂ 𝒱 full on a set of objects closed under:
- every former at every tuple of parameters *in 𝒱₀*, not only at the interpreted ones. Each former has finitely many inputs and there are countably many formers, so ω steps suffice, and each step adds a set;
- the vertex values of the formers at **every cube shape J**. An internal hom at a span is a limit over J and not a value at one vertex, so an initial model at a span is not determined by closure at a point;
- the objects G X for X in the syntax, the free shapes, the displayed initial algebras over them, and the middle objects of the (left, right) factorisation;
- the test shapes: globes, their Gray products, and U ⊗ 𝔻_n. Then marks tested on generic cells mean the same in 𝒱₀ as in 𝒱.

*Do initial models stay initial? Yes.* Existence is proved in 𝒱, because 𝒱₀ is not presentable. The solution lies in 𝒱₀ by closure. 𝒱₀ is full at every level, and the sources and targets of a signature take values in 𝒱₀. So for a model σ in 𝒱₀, Map_Mod(μ, σ) is the same space in 𝒱₀ as in 𝒱, and it is contractible. The higher clauses at W ⊗ Dᵏ are the same, since W ⊗ Dᵏ is in 𝒱₀. Since one universe suffices anyway, I recommend the full 𝒱 and dropping both H7′ and this alternative from the main line.

## 5. The injective unit is not on the path

§48 lists "§26.3 item 1 (an injective replacement of 𝓕)" as still open, and §49.1 sets out to prove it. It is not needed. §27 withdrew it and replaced it by the strict pullback M := 𝓕 ×_{S_L(Y_𝓕)} S_L(Y_Gl), which was read twice (§28, item 1). M needs that the unit and S_L(π) are strict, which hold, and no injectivity.

## 6. §49.1: the injective unit

### 6.1 What fails

1. **The proviso is false.** B.3 does not interpret a head h by a lift against a map i_h. It *chooses a cell* R_L(h) of the free algebra F(Sp Γ), by lifting ⟦h⟧ against the trivial fibration ε_Γ, and S_L(Y) interprets h by evaluating that cell. "Adjoining each head once" is about the syntax 𝕋_L, not about these choices. The cell can be any term in the fillers, or no filler at all. For the unary composite of f, the cell f itself is allowed, and then u identifies f with its unary composite. This is already noted in `c5plus-gluing-check` §3.
2. **The maps i_h are not anodyne.** Attaching h freely along its boundary does not give something contractible relative to the boundary. For the unary composite, i_h is the inclusion of the arrow f : x → y into *two parallel arrows* f, h : x → y. That is not an equivalence. Every fibrant object does have lifts against it, so Λ⁺ detects the same fibrant objects, but attaching fresh cells along i_h changes the homotopy type. So Y₀ → Y is not a weak equivalence, and Y does not present 𝓕̂. (Also, ∂h consists of composites, which are not cells of the presheaf Sp Γ, so i_h is only a map of algebras.)
3. **Y₀ = ℜC is not defined in presheaves.** The boundary of a neutral cell may be a composite, as in α : f ; g ⇒ h. There is no cell f ; g to attach α to until fillers have been added. The cells of C and the fillers have to be added in turns.

*The question on fresh cells.* "Equal fresh cells come from the same problem" is right. In a pushout of monomorphisms of presheaves, the complements of the attached pieces are disjoint. The trouble is only which problems are used.

### 6.2 A repair

The idea is to attach the new cell *together with an equivalence to an old one*, and to record h and the arguments in the lifting problem.

- *Generating maps.* Let Cyl_m be a cylinder on D_m relative to ∂D_m, with ends 0 and 1. For each head h of 𝕋_L, with arity Γ and dimension m, add to Λ the map
  j_h := id ⊔ (end 0) : Sp Γ ⊔ D_m → Sp Γ ⊔ Cyl_m,
  one copy for each h. Every j_h is a trivial cofibration. So the fibrant objects are the same, Nikolaus's theory applies to the enlarged family, and Theorem L's proof is unchanged.
- *Choice of R_L.* Let c_h be any cell that B.3 allows for h. Put R_L(h) := end 1 of the chosen filler of the problem (j_h; the generic Sp Γ, c_h) in F(Sp Γ). It has the boundary of c_h. Its strict image is that of c_h, because the target of ε_Γ is discrete. So the invariant ε_Γ ∘ R_L(h) = ⟦h⟧ holds.
- *Y.* Go up by dimension. Given Y^{n−1} with a strict map u from Free_L(C_{<n}), attach D_n along u(∂c) for each c ∈ C_n. Then add fresh fillers for all lifting problems that do not already lie in Y^{n−1}, keeping the old choices on those that do. After all n, take the union and complete once more in the same way. Each attachment of D_n is a homotopy pushout, and the fresh fillers do not change the homotopy type. So Y presents the realisation of Free_L(C), which is 𝓕̂.
- *Injectivity.* u(h[γ]) is end 1 of the chosen filler of (j_h; u(γ), c_h[u(γ)]).
  - A generator is attached as a generator, and u(h[γ]) is attached as part of a filler and is not in the old part. So they differ.
  - If u(h[γ]) = u(h′[γ′]), the problems are equal. So h = h′ by the label, and u(γ) = u(γ′) because Sp Γ is part of the problem. Then γ = γ′ by induction on terms. ∎

Recording Sp Γ in the problem matters. With D_m alone one gets only c_h[u(γ)] = c_h[u(γ′)], and for an operation this need not determine γ.

*What the repair costs.* It fixes a particular family of generators and a particular R_L. The later results for S_L (unit condition r4–r5) have to be read for that choice. They should hold for every choice, but I have not checked this. The repair is argued here and unchecked. It is about the unmarked 𝓕̂. For the marked presentation E_D (§2) nothing has been shown.

### 6.3 It is not needed

§27's strict pullback M := 𝓕 ×_{S_L(Y_𝓕)} S_L(Y_Gl) carries the syntactic inputs as data. So nothing has to be recovered from the image of u. It was read twice, the filed marked-gluing answer uses the same device, and it works for any strict unit, E_D's included. I recommend keeping M in the main line and recording §6.2 as a remark.

## 7. Open items

| Item | Owner |
|---|---|
| Fold in: Lemma A in step 3; the marked gluing with right maps (§2) in §§47–48; Lemma B in place of Lemma 2.1; one universe; in §49.1, M in place of the injective unit; in §49.2, the corrected closure, if it is kept | "Prove the whole kernel sound" |
| §47 read over the marked gluing | "Review the Rocq port", which is checking it |
| A reading of Lemmas A and B, and of §6.2 if it is kept | the coordinator to assign |
