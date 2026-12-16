# Lax straightening for lax morphisms of cocartesian fibrations of (∞,ω)-categories, and descent along oriented colimits

**Setting.** Work in the ∞-category Cat_ω of (∞,ω)-categories (complicial sets, or Gepner–Heine's ∞Cat), with the lax Gray tensor product ⊠. For an (∞,ω)-category S, a map p : E → S is a **cocartesian fibration** in the sense of Loubaton (*Categorical theories of (∞,ω)-categories*, Ch. 4) or equivalently Gepner–Heine (*Fibrations in oriented category theory*, arXiv:2607.18418, §1.4): every 1-arrow of S has cocartesian lifts, and the induced maps of mapping (∞,ω)-categories are themselves (co)cartesian fibrations. Straightening (Loubaton Thm 4.1.4.2; Gepner–Heine, *Colimits in oriented category theory*, arXiv:2608.02592, Thm 1.8.2) identifies the ∞-category coCart(S) of cocartesian fibrations over S and **cocartesian** functors over S with Fun(S, Cat_ω).

**Lax morphisms.** For cocartesian fibrations E, E′ → S, the induced maps of mapping (∞,ω)-categories E(x, y) → S(px, py) are themselves (co)cartesian fibrations, and so on at every hom level. Call a functor i : E → E′ over S a **lax morphism** if it preserves the (co)cartesian cells of these hom-level fibrations at every level ≥ 2. It need not preserve cocartesian 1-arrows. Write **Cocart^lax(S)** for the (∞,ω)-category whose objects are cocartesian fibrations over S and whose 1-cells are lax morphisms. Its higher cells are the cells of the internal hom over S: a k-cell is a map E ⊠ Dᵏ⁻¹ → E′ over S, read with the appropriate orientation, where Dᵏ is the k-globe. Write **Fun^lax(S, Cat_ω)** for the (∞,ω)-category of functors S → Cat_ω, lax natural transformations, and their higher lax cells. Its 1-cells F ⇒ G are maps S ⊠ D¹ → Cat_ω restricting to F and G on the two ends, and its higher cells use S ⊠ Dᵏ.

**Known.**
- For S an ∞-category and fibres in Cat_∞ (=(∞,1)): Haugseng–Hebestreit–Linskens–Nuiten (*Lax monoidal adjunctions, two-variable fibrations and the calculus of mates*, arXiv:2011.08808, Theorem E) give equivalences of (∞,2)-categories Cocart^lax(B) ≃ Fun^lax(B, Cat) and Cart^opl(B) ≃ Fun^opl(B^op, Cat), given on objects by straightening.
- For S an (∞,2)-category and values in (∞,2)-categories: Abellán–Gagna–Haugseng (*Straightening for lax transformations and adjunctions of (∞,2)-categories*, arXiv:2404.03971, Thm A) give FUN(B, CAT_(∞,2))^lax ≃ FIB^lax_(0,1)(B). The right side is the locally full sub-(∞,2)-category of CAT_(∞,2)/B on (0,1)-fibrations (cocartesian morphisms, cartesian 2-morphisms) whose morphisms preserve cartesian 2-morphisms, but not necessarily cocartesian morphisms. This is the n = 2 case of the definition of lax morphism above.
- All functors are too many once S has non-invertible 2-cells. Let S = D², the walking 2-cell α : f ⇒ g : 0 → 1. Let E be the locally posetal 2-category with objects s over 0 and t_f, t_g over 1, and with E(s, t_f) = {p_f} over f; E(s, t_g) = {a₀ ≤ a₁} over f and {q} over g, with a₀, a₁ ≤ q over α; E(t_f, t_g) = {A₀ ≤ A₁}; A_i p_f = a_i. Both E and the lax slice 0 ↓ D² are (0,1)-fibrations over D². The functor 0 ↓ D² → E over D² sending (1, α) ↦ A₀ and (f, α) ↦ a₀ preserves cocartesian 1-arrows. It sends the cartesian 2-cell (f, α) ⇒ (g, 1) to a₀ ≤ q, which is not cartesian (the cartesian lift of α at q is a₁ ≤ q). So it corresponds to no lax transformation.
- Gepner–Heine (arXiv:2608.02592, Cor. 1.8.4) identify the morphism ∞-categories between F, G in Fun^⊠(S, ∞Cat) with Fun^{oplax,cocart}_S(∫F, ∫G): cocartesian functors over S, with (op)lax transformations as higher cells.
- Gepner–Heine (arXiv:2608.02592, Def. 3.3.6, Thms 1.8.1–1.8.2) define partially lax (oriented) colimits colim^μ_Γ γ for a diagram γ : Γ → Cat_ω with a marking μ of Γ's arrows. The Gray mapping object out of an oriented colimit is the corresponding oriented limit of the mapping objects out of the pieces, and the Gray tensor of S with an ∞-category is the oriented colimit of the constant diagram.

**Descent statement.** Let γ : Γ → Cat_ω be a finite diagram, μ a marking, and S := colim^μ_Γ γ, with legs ι_x : γ(x) → S. Pullback along the legs gives a restriction functor

  R_μ : Cocart^lax(S) → lim^μ_Γ Cocart^lax(γ(–)),

where the target is the partially lax limit: an object is a cocartesian fibration E_x → γ(x) for each object x of Γ, with a functor over γ(x) to γ(f)^* E_y for each arrow f : x → y of Γ (invertible when f is marked), and higher coherence cells (lax along unmarked cells). Write Cocart(S) for the wide sub-(∞,ω)-category of Cocart^lax(S) on the cocartesian functors.

## Questions

**1 (main).** For every (∞,ω)-category S, is there an equivalence of (∞,ω)-categories Cocart^lax(S) ≃ Fun^lax(S, Cat_ω) that restricts to straightening on objects and on cocartesian functors? Consequently, for every finite diagram γ and every marking μ, is R_μ an equivalence on all cells of dimension ≥ 1, for lax morphisms? That is, for cocartesian fibrations E, E′ over S = colim^μ γ, is the map of (∞,ω)-categories

  Fun^lax_S(E, E′) → lim^μ_Γ Fun^lax_{γ(x)}(ι_x^* E, ι_x^* E′)

an equivalence, where Fun^lax_S denotes the lax morphisms over S together with their higher cells over S? If the definition of lax morphism above is not the right class (too large or too small at some level), identify the class for which both statements hold, or give a counterexample showing that no class between cocartesian functors and lax morphisms works.

**2.** If the equivalence in 1 holds, is it natural in S and compatible with pullback along any map S′ → S? Does it identify the k-cells of Cocart^lax(S) between functors i, i′ (maps E ⊠ Dᵏ⁻¹ → E′ over S) with the k-cells of Fun^lax(S, Cat_ω), with lax as opposed to oplax orientation, at every k?

**3 (fallback, only if 1 is out of reach).** The same for S an (∞,n)-category and values in (∞,n)-categories, n finite, beginning with n = 2 relative to arXiv:2404.03971.
