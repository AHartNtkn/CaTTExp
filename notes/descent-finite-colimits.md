# Descent over every finite colimit, from the one rule

*2026-12-23, "Settle the kernel mark judgment", at the coordinator's request ("reaching every finite colimit is yours … it's what makes two fixed shapes enough"). Argument level. **Read** in `reviews/descent-finite-colimits-check-2026-12-23.md`: the theorem holds, with fixes F1–F12, applied here. Descent is the one rule (DESC) of `descent-and-what-it-gives.md` §1, gluing B and C along one cell c : ι_B ∘ j ⇒ ι_C ∘ k of type T ∈ {→, ≡}, with levels k ≥ 1 for any two fibrations. Fib(X), maps and cells of fibrations are those of `descent-from-algebras.md` §1. This note writes out the induction that the second reading (`reviews/descent-from-algebras-second-check-2026-12-23.md` §3.4) asked for.*

## 0. Outcome

> **Theorem.** Let Γ be a finite labelled index context and γ a diagram of shape Γ, and let S := colim_Γ[γ]. Then Fib(S), with its maps and cells, is the iterated limit of the Fib of the pieces. Concretely, (DESC) applied once or twice per variable of Γ glues a fibration over S from:
> - for each object variable X, a fibration F_X over γX;
> - for each cell variable x of dimension d ≥ 1 whose 0-source is X, a fibration over γX ⊗ ⟦Dᵈ⟧ (unlabelled x) or γX ⊗ ⟦Jᵈ⟧ (labelled x), whose restriction to γX ⊗ ⟦∂Dᵈ⟧ is identified with the data already glued.
>
> The fibrations over γX ⊗ ⟦Dᵈ⟧ and γX ⊗ ⟦Jᵈ⟧ are themselves glued by (DESC), by induction on d, from an arbitrary map (unlabelled) or an equivalence (labelled) at d = 1, and from an arbitrary map over γX ⊗ ⟦D^{d−1}⟧ (resp. ⟦J^{d−1}⟧) at d ≥ 2. The levels k ≥ 1 are carried through, so every fibration over S is the glue of its restrictions, and maps and cells over S are glued from maps and cells of the pieces.

So the one rule, at its two cell types, is enough for every colimit that the kernel forms over a finite index (`kernel-summary.md` §6: colim_Γ[γ] := μ(Cocone(Γ; X)[γ])). No shape beyond one cell between two maps is needed, and in particular no gluing along a cell of dimension ≥ 2 is stated: the higher cells come from the lower ones by Lemma S (§2).

**What is not covered (F9).** Initial models with `grpd_k`, `⋆^{≤n}` or filler entries (‖C‖_n, |W|, the k-cores); the full image Img; infinite indices; and initial models with a recursive sort (ℕ, ℤ, W-types) are not finite colimits. Descent over them would be large elimination, which is independent of the kernel (spec ch. 0, "What this costs"). Results over ℕ that need a family are built another way: the total object as an initial model over ℕ (`archive/truncation-descent-derivation.md`, Idea).

## 1. Notation and three small lemmas

- Dᵈ is the free object ⟦Dᵈ⟧ on one d-cell, ∂Dᵈ its boundary, and Jᵈ the free object on one labelled d-cell (inv). Σ is the suspension of contexts (spec ch. 1 §1.7). Dᵈ = ΣD^{d−1}, ∂Dᵈ = Σ∂D^{d−1}, and Jᵈ = ΣJ^{d−1} for d ≥ 2.
- For a cell variable x, X_x is its 0-source in Γ, the object variable at which its cocone entry is read.

**Lemma P (one variable at a time).** Let Γ = Γ′, x. If x is an object variable, colim_Γ[γ] is the coproduct colim_{Γ′}[γ] ⊔ γx. If x is a d-cell variable, colim_Γ[γ] is the pseudo pushout

  colim_{Γ′}[γ]  ←ᵃ  γX_x ⊗ ⟦∂Dᵈ⟧  →  γX_x ⊗ ⟦Dᵈ⟧   (unlabelled x),   or the same with ⟦Jᵈ⟧ (labelled x),

where a is the boundary of the cocone entry at x, built from the earlier legs and from γx.

*Proof.* A cocone over Γ is a cocone over Γ′ with one more entry (`kernel-summary.md` §6, Cocone(Γ; X) is a telescope). The entry at a d-cell variable x is a cell of 𝒦(γX_x, Z) of hom-dimension d, so a multimap (γX_x, ⟦Dᵈ⟧ ▸ Z) (§8: an input ⟦Dᵈ⟧ on the right is a lax d-cell), with its boundary given by the entries before it, and with Inv when x is labelled, which is a map out of γX_x ⊗ ⟦Jᵈ⟧. So maps out of the two sides are the same telescopes, naturally in Z, and both are initial models of it. Each side carries a model of the other's signature (the legs, read through the multimap form), and INIT's uniqueness, used both ways, gives the invertible comparison. The object-variable case is d = 0, with ∂D⁰ = ∅, so the lemma and §3 are one case for d ≥ 0 (F1). ∎

**Lemma S (suspension as a collapsed cylinder).** For Γ a globe Dⁿ, its boundary ∂Dⁿ, or Jⁿ, and every object A, A ⊗ ⟦ΣΓ⟧ is the lax pushout of the span A ←π A ⊗ ⟦Γ⟧ →π A, that is, (DESC)'s colimit at T = → with B = C = A and j = k = π.

*Proof.* A cocone of that lax pushout into Z is f, g : A → Z and a lax cell f ∘ π ⇒ g ∘ π between maps A ⊗ ⟦Γ⟧ → Z. By the directed universal property of the free object ⟦Γ⟧ (INIT-lax, sheet §11 "Initial models"), with A as a parameter, such a cell is one cell for each variable v of Γ, of hom-dimension dim v + 1, between the constant maps at f and g, with its boundary from the cells at the earlier variables, and invertible where v is labelled. That is the data of a map A ⊗ ⟦ΣΓ⟧ → Z: ΣΓ has the two new objects, sent to f and g, and the variable Σv of dimension dim v + 1 for each v. The identities that pad the boundaries are invertible coherences. The labelled cells are invertible by (INV-fac), and the signature of ⟦Γ⟧ satisfies (PW), so INIT-lax applies. So the two objects represent the same telescope, and they are joined by an invertible comparison, naturally in Γ along the face inclusions, which §2 uses. A can be dropped, since A ⊗ – is a left adjoint. *For general Γ* the collapse gives ΣΓ only up to a sign check on the orientation of each cell (Steiner's sign rule, D¹ on the right), which is not done here; globes, their boundaries and Jⁿ are self-dual, so for them it does not arise (F2). ∎

*2026-12-23.* INIT-lax is a rule of the earlier kernel. In the present one the step is (lift) and (unit) at an arrow into a limit: ⟦Dᵏ⟧ ⊗ I is its boundary with one cell of dimension k + 1 (`reviews/wanted-rows-against-present-rules-2026-12-23.md` §4).

*Check at Γ = D¹.* The lax cell between constants f∘π, g∘π : A ⊗ ⟦D¹⟧ → Z, x → y, is two arrows f ⇒ g (at x and at y) and one cell between them (at the arrow). That is a map A ⊗ ⟦D²⟧ → Z. The naturality square of the lax cell has identities on two sides, since the maps are constant, so the cell has the boundary of D². For Γ = D¹ labelled the cell is invertible, which gives A ⊗ ⟦J²⟧. The orientation of the cell at the arrow does not matter for the statement, since Dᵈ and Jᵈ are invariant under every duality.

**Lemma I (fibrations over the initial object).** Fib(∅) is contractible: every E → ∅ is invertible.

*Proof.* With p : E → ∅, the map (1, p) : E → E × ∅ has the projection as a retraction. E × ∅ is initial, since E × – is a left adjoint (the closure of §8). So E is a retract of an initial object I: i : E → I, r : I → E, r i = 1. Then i r : I → I is joined to 1_I by INIT's uniqueness, so i is invertible. The fibration entries over ∅ are then unique by the same uniqueness. ∎

**Lemma E (an equivalence over the base is a map of fibrations).** *Not used by the theorem; it belongs with the rule, which asks only for Inv(e) at T = ≡ (F5).* If h : E → E′ over X is invertible (Inv), then the comparison α′ ∘ T_X h ⇒ h ∘ α is invertible.

*Proof.* h⁻¹ ∘ α′ ∘ T_X h is a second fibration structure on E, with its entries o, a, t, i transported along h. A map has at most one fibration structure up to a unique invertible cell (`reviews/descent-from-algebras-second-reading-2026-12-23.md`), so it is joined to α by an invertible cell. That this cell is the canonical comparison composed with h⁻¹ holds because both are the mate of η′h ≡ Th · η between the left adjoints (F5). ∎

Lemma E is what lets (DESC) at T = ≡ ask only for Inv(e) and not for a map of fibrations.

## 2. The cells: fibrations over A ⊗ ⟦Dᵈ⟧ and A ⊗ ⟦Jᵈ⟧

Fix A and a fibration over A ⊗ ⟦∂Dᵈ⟧, given as data on its two faces. By induction on d:

- **d = 1, unlabelled.** A ⊗ ⟦D¹⟧ is the lax pushout of A = A = A, by definition of (DESC)'s colimit at T = → (the Gray cylinder case, `descent-and-what-it-gives.md` §1). (DESC) at T = → glues a fibration from F₀, F₁ : Fib(A) and an **arbitrary** map h : E₀ → E₁ over A.
- **d = 1, labelled.** A ⊗ ⟦J¹⟧ is the pseudo pushout of A = A = A. (DESC) at T = ≡ glues from F₀, F₁ and an equivalence e : E₀ → E₁ over A.
- **d ≥ 2.** By Lemma S, A ⊗ ⟦Dᵈ⟧ is the lax pushout of A ← A ⊗ ⟦D^{d−1}⟧ → A, and A ⊗ ⟦Jᵈ⟧ that of A ← A ⊗ ⟦J^{d−1}⟧ → A. (DESC) at T = → glues from F₀, F₁ : Fib(A) and an arbitrary map m : π*E₀ → π*E₁ over A ⊗ ⟦D^{d−1}⟧ (resp. ⟦J^{d−1}⟧). That is level 0 of the rule, so nothing more is needed to glue.
  - *The boundary (F3).* By Lemma S again, A ⊗ ⟦∂Dᵈ⟧ is the lax pushout of A ← A ⊗ ⟦∂D^{d−1}⟧ → A, so the given data on the boundary are F₀, F₁ and a map m_∂ over A ⊗ ⟦∂D^{d−1}⟧. The datum for G is m together with a cell of type ≡ from its restriction to m_∂. No map with a fixed boundary has to be built, so no induction on d is used beyond Lemma S. The identification of G's restriction with the given fibration over A ⊗ ⟦∂Dᵈ⟧ then comes from the levels of (DESC) over A ⊗ ⟦∂Dᵈ⟧, with (tr-nat) and ζ.
  - *Reading (F4).* At A = ⊤, m is a map E₀ × D^{d−1} → E₁, a cell of the **cartesian** hom between maps E₀ → E₁, not a lax cell. That matches straightening (a functor Dᵈ → Cat_ω is two objects and a (d−1)-cell of Fun(E₀, E₁)) and the cartesian domain the old row used at d ≥ 2.
  - *Uniformity (F7).* The unlabelled case d = 1 is Lemma S at D⁰. The labelled case at d is the unlabelled case at d − 1, since Jᵈ ≃ D^{d−1} (the J² check below shows the pattern).

The labelled case at d ≥ 2 never uses T = ≡ again. Its labelled top is already in the base A ⊗ ⟦J^{d−1}⟧. *Check at d = 2:* A ⊗ ⟦J¹⟧ ≃ A, since J¹ is contractible, so m is one map over A. A functor J² → Cat_ω is two objects and an invertible cell between two functors, which is also one functor up to a contractible choice. This is the second reading's "attach an invertible cell, not Dⁿ": Jᵈ is attached, not Dᵈ followed by an inversion.

*Cartesian version.* All of §2 holds for Fib⁻, by the duality that reverses cells of every dimension. It keeps ⊗'s order and fixes Dᵈ and Jᵈ.

## 3. The induction over Γ

By induction on the length of Γ, with Lemma P at each step.

- **Empty Γ.** S = ∅, and Fib(∅) is contractible (Lemma I).
- **Object variable x.** S = S′ ⊔ γx, the pseudo pushout over A = ∅. (DESC) at T = ≡ with A = ∅: the map e : ∅ → ∅ is unique and invertible. So a fibration over S is one over S′ and one over γx.
- **Cell variable x of dimension d.** S is the pseudo pushout of Lemma P. (DESC) at T = ≡ glues a fibration over S from:
  - the fibration F′ over S′ already glued;
  - a fibration G over γX_x ⊗ ⟦Dᵈ⟧ (or ⟦Jᵈ⟧), which §2 glues;
  - an equivalence over γX_x ⊗ ⟦∂Dᵈ⟧ between a*F′ and the restriction of G.

  The third item is where "the compatibility at each attaching map is the restriction of the data already glued" (§3.2 of `descent-from-algebras.md`) is used. It is not an extra condition: G is chosen with its boundary data equal to those of a*F′, and the equivalence over the boundary is then the Inv map that the levels give (F6). Fibrations are moved along the invertible comparisons of Lemmas P and S by (base-change).

- **Levels k ≥ 1.** Each step is one or two instances of (DESC), whose levels hold for any two fibrations over the glued base. So maps F → F′ over S are maps of the restrictions to S′ and to γX_x ⊗ ⟦Dᵈ⟧ that agree over the boundary up to a cell of type ≡, and cells likewise. By induction, maps and cells over S are glued from those of the pieces, and lifting the identity shows that every fibration over S is the glue of its restrictions.

**Corollary (the old row).** The old DESC₀ over colim^μ_Γ[γ] asked for a fibration over each γX, a map between the pullbacks at each unlabelled 1-cell, an equivalence at each labelled one, and higher data at higher cells. §§2–3 give exactly that, with the higher data read as cells of maps of fibrations by §2. The old DESC_{k+1} is the levels. So every former use of DESC₀ and DESC_{k+1} at a finite index goes through the one rule.

**Corollary (universality), corrected twice.** Lemma U (`descent-and-what-it-gives.md` §5: the total space of a fibration over a pseudo pushout is the pushout of the totals) extends by induction to every Γ in which **all cells are labelled, in every dimension**. Then the boundary of each cell is labelled too, so the attaching map factors through γX × (∂Dᵈ)_inv, and the step is the pseudo pushout along γX × (∂Dᵈ)_inv → γX, because the invertible globe is contractible (U-4 of `reviews/u1-and-effective-quotients-check-2026-12-23.md`; `reviews/lost-results-triage-check-2026-12-23.md` §1). When a cell in the boundary is unlabelled, F8 applies: the piece is a lax pushout. The comparison is then not invertible but a localisation, (U-lax) of `universality-new-kernel.md` §5, which uses (COLL′), now derived. Its statement is checked; its inputs (C2) and the collage lemma §5.1 wait on a reading.

## 4. Open

| Item | Owner |
|---|---|
| (DESC-univ) at unlabelled cells | done: it is a localisation, `universality-new-kernel.md` §5, checked |
| Writing Lemma P with the boundary map a as a term | this thread, after the reading |
