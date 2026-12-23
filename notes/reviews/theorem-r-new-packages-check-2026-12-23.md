# Check of the new packages of Theorem R, and of the lemma that (nat-β) determines (nat)

*2026-12-23, by "Find unbiased rules for the kernel", at the coordinator's request. Argument level. Read: PR 3036, that is, `theorem-r-proof.md` §4.1 (last two items), §4.8 (P8′) and §4.9 (P9); the lemma in `ad-hoc-primitives.md` §2.3, with its longer proof in `rules-from-wanted-results.md` §6.2 and the reading in `first-or-last-structure-check-2026-12-23.md` §7.*

## 0. Verdict

| Item | Verdict |
|---|---|
| P9: the solution space is the fibre of the descent comparison | **Right.** One step of the proof is wrong as written: Fib_J(S) is not the limit over J of the spaces Fib(S_j). With sections in place of the limit, and the comparison taken as an equivalence of categories, it goes through (§1) |
| P8′: Core, Img, (full) | **Right,** with a missing reason why Img is pointwise (§2) |
| The one coherence rule in P1 | **Right for patterns, with another complex. Wrong for the general form,** where the contracted type contains other formers. That needs P10, and P10 covers it (§3) |
| First and last structures in P1 | **Right for constant parameters only.** The last structure is not pointwise in general. The stability that Lemma S needs holds for another reason, given here (§4). (nat) and (nat-β) have no package yet; one is given (§5) |
| (nat-β) determines (nat) | **The proof is circular at the entries h_d, d an operation, as the type of a morphism is now computed.** Last structures are not the difficulty. The repair changes only the program that computes that type: it uses h_d at an entry and pastes at a coherence. Then the lemma holds, for both directions (§6) |

No rule is found unsound.

## 1. P9: descent

**The wrong step.** Item (b) says that Fib_J(S) is "the space of strongly natural sections j ↦ Fib(S_j)", and the conclusion says that R_{S,J} "is the limit over J of the R_{S_j}". A limit of the spaces Fib(S_j) would make the transitions E_j → u*E_{j′} equivalences. In 𝒱^J they are arbitrary maps of fibrations. *Example:* S = ⊤. Then Fib(S_j) = 𝒱 for every j, and its limit over J = Λ is 𝒱, since Λ is weakly contractible. But Fib_J(⊤) = 𝒱^Λ.

**The repair.**
1. Fib(S_j) is a category, with maps of fibrations. A fibration over S in 𝒱^J is a family E_j ∈ Fib(S_j) with maps of fibrations E_j → u*E_{j′} for u : j → j′, coherently. That is a *section* over J of the fibration of categories with fibres Fib(S_j) and pullbacks u*. Transport in 𝒱^J is a map of diagrams, and this is what makes the transitions maps of fibrations. [⟦D¹⟧, S] is pointwise, because ⟦D¹⟧ is constant and ⊗ is pointwise.
2. Desc_T(S_j) is a category in the same way: a morphism is (h_B, h_C, σ) with σ of type ≡. A datum in 𝒱^J is a section of these. At T = → the map e is arbitrary at each j, and its square along u is of type ≡, because naturality along J is strong. This is σ.
3. R_{S_j} is an equivalence of **categories**: level 0 gives the objects, and level 1, for any two fibrations, gives the morphisms. It commutes with u* by (d). So it induces an equivalence on sections, and that is R_{S,J}.
4. Maps in Fib_J(S) are ends of the maps in the Fib(S_j), so levels k ≥ 1 follow as the note says. For a directed k-cell take maps into F′^{Dᵏ}. The cotensor by a constant shape is pointwise, and R commutes with it.

So (c) has to be read as an equivalence of categories, with levels 0 and 1. That is what the cited theorem gives.

**The claim to be checked.** A point of the fibre of R_{S,J} over (F_B, F_C, e) is a fibration E with a path from R(E) to the datum. By completeness a path is an equivalence in Desc: h_B, h_C invertible maps of fibrations, and σ : h_C ∘ tr_c(E) ≡ e ∘ h_B. This is the list of solutions in the package. **So each solution space is the fibre, and it is contractible.** The same holds for maps, relative to their boundary.

**One point about form.** α has the domain p ↓ S, and p is part of the solution. The value of p ↓ S in the kernel is the chosen limit at p, which the package for glue cannot know. Put a comma object C of p into the solution, with α′ : C → E. The space stays contractible. The value of α is then α′ after the canonical equivalence from the chosen p ↓ S to C, which is a P3 value. The same applies to every operation whose result is a telescope.

(DESC-loc) and the two variances are right, with the repair above. The duality acts on the objects of 𝒱 and fixes the arrows of J.

## 2. P8′

- *Core.* Right. P2 is written for a finite diagram D. It has to be read for cones whose entries have linear sources. The argument, that the terminal objects of the category of cones form a contractible space if there is one, is the same, and so is P3's.
- *Img is pointwise.* "This is P4" gives an initial model in 𝒱^J that restricts to end faces. The next item uses more, that Img(g)_j is Img(g_j) for every j, when L, G and g vary with j. This is true: for a vertex j, evaluation at j has a right adjoint, N ↦ Ran_j N, a product over the arrows into j. With the relative form of Lemma 1.2 it sends models to models, because every source of Img is made with cotensors by the constant shape ⟦D¹⟧ and so is pointwise. So evaluation preserves this initial model. The argument fails for signatures with an internal hom out of a varying parameter.
- *(full).* Right. Core, Img, the map h and "monic" are pointwise, a natural map is invertible iff its components are, and Inv is a property.

## 3. The one coherence rule

**Patterns.** Δ contains cells of type ≡, so A ↪ B is not a generator of R_L, whose contexts are ordinary. Use the complex of the package for (SLOT-coh) (§4.11): E_A has the generating cells of the entries, with an 𝔼-cell for each entry of type ≡, and one generic solution for each subterm. The contraction gives E_A ≃ Δ₀. The side condition gives a cell over Δ₀, and R_A adds h **with an identification** with it. Then E_A → R_A is a trivial cofibration. Without the identification the fillers form a torsor under loops, and are not a contractible space (this is the first bullet of that package). As t ≡ u is now a type, read as a path, H6b is not used.

**The general form.** Here Δ contracts to Γ₀, and A[κ] is an instance of a pattern, while A itself may contain any former. *Example:* ind at p : x ≡ y with A(y, p) the type of a map out of an initial model that depends on y. There is no complex as above, since A is not a type over a finite free context. "The package is unchanged" is false for this case.

It is P10. The coordinates of Δ over Γ₀ form an iterated based path space, so P10a gives a path ê from κ to σ, chosen constant at κ. P10b transports the value of the pattern's coherence along it. (coh-β) is comp: at κ the path is constant. H6a is enough, since these cells are paths. So write: *patterns by the package of (SLOT-coh), the general form by P10 with d the coherence of the pattern.*

## 4. First and last structures

**What is claimed.** The structures in 𝒱^J are Fun(J, Struct), so first and last ones are constant diagrams. That is right at parameters constant along J, as in Lemma 4.6. The packages need it at every J-point of Γ, where the parameters vary, and there it is false for last structures. *Example:* Σ = (X, K ⊗ X → A). The last structure is K\A. In 𝒱^J its value at j is an end over j/J, and not K_j\A_j (§4.11 says this for P11).

**What Lemma S needs** is less: existence in 𝒱^J, and stability under faces and projections.

> **Lemma.** Let Σ be a signature of direction *last*. Its last structure exists in 𝒱^J at every J-point of the parameters. Restriction to an end face U and the constant-diagram functor p* preserve it.

*Proof.*
- *Existence.* 𝒱^J is presentable, and linear sources preserve colimits there, since colimits and ⊗ are pointwise. So the colimit argument (`first-or-last-structure-check-2026-12-23.md` §4) applies in 𝒱^J itself.
- *End faces.* U is closed under arrows out of it. So the left adjoint of restriction extends M by ∅ outside U. This is a structure in exactly one way: a linear source is ∅ at ∅, and at u ∈ U the value of T depends only on u/J, which lies in U. So the adjunction lifts to structures, and restriction, now a right adjoint, preserves the last one. In the directions 𝔼, restriction is an equivalence.
- *Projections.* p* has the left adjoint colim along the factor. S(colim M) ≃ colim S(M) → colim T(M) → T(colim M) makes colim M a structure, and p* commutes with T by Lemma 1.3. So p* preserves the last structure. ∎

This is the mirror image of the relative Ran in Lemma 1.2. It uses linear sources, and covariance of T only.

So P4 covers both directions, with this lemma for (S-face) and (S-deg). "It needs only that the last structure exists in 𝒱" should go: it has to exist in 𝒱^J. For models that are not presentable, the tower also has to be taken in 𝒱^J.

## 5. (nat) and (nat-β) need a package

§5 of the proof gives β of BREP. (nat) is a new head, for which no package is written. It is short.

- *Data:* h : σ → τ, the values of c over all shapes, and the values of S(h) and T(h).
- *Comparison of T.* The reading of T at Gr(h) gives a transport T_h = a₊ a₋⁻¹ (§4.7). The kernel's T(h) is built by a program from h_d and (nat) for the terms inside T. By recursion on T the two are identified: at a carrier by ω, at a limit by P3 from the identifications of the legs. The same for S.
- *Solutions:* a cell c[σ] ; T(h) ≡ S(h) ; c[τ] with an identification with the reading of c at Gr(h). *(S-contr):* it is the space of cells with a path from a given one.
- *One level up:* the same at W ⊗ Dᵏ, with the correction T3 of §5 on the boundary.
- *(nat-β)* does not follow from (S-deg) alone, as the review §7 says. Gr(1_σ) is a chosen solution and not a degenerate datum: only the ends are equal. Prescribe Gr(1_σ) := p*σ with the identity identification. Such data are closed under faces and projections, so the relative Lemma S extends this choice. The reading of a constant model is the identity (§4.6). Without the prescription, ι of §4.7 gives the same.

This uses no universal structure, so it holds for every covariant signature, Σ_σ included.

## 6. (nat-β) determines (nat)

**The outline is right.** Two candidates differ by a loop δ over Σ_σ. If m : (A, σ, 1) → (B, τ, h) is a morphism of Σ_σ, then (nat) for δ along m, up to conjugation, gives δ(h) from δ(1_σ), which is trivial. The direction of Σ plays no role, and neither do S and T. In this respect last structures are no harder than first ones, and the answer to N1 stands.

**The gap is the morphism m.** Its component at the entry h_d : σ_d ; T(h) ≡ S(h) ; τ_d of Σ_σ is a cell one level up. The ends of h_d are terms over the earlier entries of Σ_σ, and by the present definition of a morphism they are moved along m **by the cells of (nat)** for them. So the component compares h_d with

    h̃_d  :=  nat_{σ_d ; T(h)}(m)⁻¹ ; ((1_σ)_d ; T(h)) ; nat_{S(h) ; τ_d}(m).

The proof says that both sides are "h_d once, up to a coherence". That uses that nat_{τ_d}(m) is m's own component at τ_d, which is h_d, and that nat of a composite is the pasting. Both are quoted as *consequences* of the lemma ("in particular nat at an entry d is h_d").

The induction over the entries does not remove this. It compares cells over the part of the signature before the entry in question, along the morphism on that part. But here the morphism on the part before the entry h_d already has h_d as its component at τ_d. So the comparison is about cells over the part that includes h_d, along a morphism whose component there is what is being constructed.

*Smallest case:* Σ = (X, s : X → X), and c := s. Is nat_s(h) ≡ h_s? One has the morphism to (B, τ, h, h̃_s) for free, so (nat) gives nat_s(h, h̃_s) ≡ h̃_s. This says it for the cells of the form h̃_s. That every h_s has this form is what is to be shown. I found no way to derive it from the clauses as they are, and no counterexample: in the model all of it holds.

*It matters.* Lemma U and uniqueness of [σ] at the entries use nat_d(h) ≡ h_d.

**The repair.** Change only the program that computes the type of a morphism. To move a term u along h:
- at an entry d, use h_d;
- at a term over the context Γ, use the identity;
- at a coherence or composite, paste the cells of its arguments. This is the action of the coherence on cells of type ≡, itself an instance of the coherence rule with those cells contracted, after the composites at their ends are named by variables;
- at S(h) and T(h), and at every other former and at opaque definitions, use (nat) for u.

No clause is added to the rule, and the recursion still stops.

> **Lemma, with this program.** (nat-β) determines nat_c(h), for every covariant Σ, every c, S, T and h, cells included. In particular nat_d(h) ≡ h_d.

*Proof.* Only m is to be constructed, entry by entry, with m = 1 at h = 1_σ. Let it be given on the part before h_d.
1. *At τ_d* it is h_d, and at h it is 1 ; h ≡ h.
2. *At h_d, d an operation.* σ_d is over the context, so it does not move. τ_d moves by m's component, which is h_d, by the program. There remain the cells that move T(h) and S(h) along m. T(h) is a term over the entries before d, together with h and the h_e for e before d. On that part, call it Σ′_σ, m is already a morphism. The cell of (nat) for T(h) and the functoriality cell T(1) ; T(h) ≡ T(1 ; h) are parallel cells over Σ′_σ that agree at 1_σ, by (nat-β). So they agree at h, by the outline applied to Σ′. The same for S(h). Now both sides are h_d once, and a coherence fills the square.
3. *At h_r, r : u → v or u ≡ v a cell.* As in `rules-from-wanted-results.md` §6.2: the cells that move u and v are over the part before r, where m is given, and the same comparison applies.
4. If the filler at an entry is not trivial at 1_σ, correct it by its value there, as in §6.2. ∎

In step 2 the comparison is along m on Σ′_σ, which does not contain τ_d or h_d. That is what makes it well founded, and it is what the present program does not allow, since it moves S(h) ; τ_d as one term.

**What to change.** The sentence on morphisms in `archive/sheet-section-6-first-or-last.md` ("the terms u over Σ are moved along h by the cell of (nat) for u"), its copies in `ad-hoc-primitives.md` §2.3 ("The type of a morphism is computed by a total program") and in the sheet, and step 2 of the lemma.

## 7. Owners

| Item | Owner |
|---|---|
| §§1–5: write the repairs into `theorem-r-proof.md` | "Review the conservativity reduction proof" |
| §6: the program for morphisms, and the lemma's step 2 | "Make the kernel uniform in CaTT style" for the design, "Rewrite the kernel summary sheet" for the text |
| A second reading of §4's lemma and §6 | requested from the coordinator |
