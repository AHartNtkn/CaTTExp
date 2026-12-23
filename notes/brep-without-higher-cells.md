# Limits and initial models with cones as contexts, and without a rule for higher cells

*2026-12-23, ledger E34. By "Rewrite the kernel summary sheet", for "Rebuild invertible cells in CaTT style". Argument level. §1's statement is checked in `reviews/uniform-kernel-s2-1-2-check-2026-12-23.md`. §§1–2, 4 and 5 were read by "Encode BREP β on cells and telescopes" (2026-12-23): they hold, with three gaps in §2, which are filled below. §6 is checked in `reviews/lemma-n-check-2026-12-23.md`. Continues `uniform-kernel-from-literature.md` §2.1. **In the spec since 2026-12-23:** (S) is the rule (shape), and (higher) is derived. **For the first-or-last rule** (the binder has left the kernel) the derivation of (higher) is `higher-from-lemma-u.md`: Step 0 is Lemma U for first structures, Step 1 is Lemma U for the cone, and §7 item 2 is not needed (for directed cells it is false in four of the six linear forms, where it is not wanted either).*

## 0. Result

BREP can be stated without the rule (higher), without labels on an index, and without filler tables:

    (form)    ∀Δ.Φ : ⋆
    (leg)     σ : Δ[A]                                      ⟹   π_σ : Φ[A, σ](∀Δ.Φ)
    (cone)    h : σ → τ a model morphism, Φ = X_i           ⟹   h ∘ π_σ ≡ π_τ, as model morphisms
    (intro)   Γ, Δ ⊢ c : Φ(W),  W over Γ                    ⟹   Λc : W → ∀Δ.Φ
    (β)       σ : Δ[A]                                      ⟹   π_σ ∘ Λc ≡ c[σ]
    (uniq)    f, g : W → ∀Δ.Φ,  Γ, Δ ⊢ θ : π ∘ f ≡ π ∘ g    ⟹   u(θ) : f ≡ g,   π ∘ u(θ) ≡ θ

π is the leg at the variable model, and the apex W is an object or a list of objects. So a cone gives a map, and two maps with equal cones are equal. This is the universal property of a limit as it is stated in a 1-category, with ≡ for equality.

One statement about shapes carries the directed cells for all formers at once. Let Θ be a finite list of points and cells, of type → or ≡, where the boundary of a cell is a pair of parallel *terms* over the earlier entries: variables, identities, refl, composites. Let a *Θ-diagram* in the multimaps (A, –, B ▸ T) be a multimap for each point and a cell for each cell, with the boundary that these terms take on the earlier values. (Variables alone are not enough: the free object on an n-loop, n ≥ 2, is Sⁿ = (x, c : refl ≡ refl), with refl at level n − 1.)

    (S)       ϑ a Θ-diagram in the multimaps (A, –, B ▸ T)  ⟹   rec ϑ : (A, ⟦Θ⟧, B ▸ T),  whose restriction to Θ is ≡ ϑ
              f : (A, ⟦Θ⟧, B ▸ T)                           ⟹   rec(the restriction of f) ≡ f

(S) is the leg of the free object ⟦Θ⟧, with further inputs A and B standing beside it, and its uniqueness. The sheet already reads (B, ⟦Dᵏ⟧ ▸ C) as the k-cells between maps B → C (§8).

> **Theorem (§2).** From the rules above, (higher) follows, for cells of every dimension, directed ones included.

## 1. Cones as contexts

A **cone context** Φ over Γ, Δ, with a variable apex W, has entries

    e : W → T        r : u → v        r : u ≡ v

- T is `lim` over Δ;
- u, v are parallel cells of maps W → T, built from the earlier entries by composition with terms over Γ, Δ on the side of T, and by coherences. The apex W does not occur in them in any other way.
- With multimaps, e may be (A, W, B ▸ T), with A, B over Γ. It may also be e : A × W → T. The second form replaces the label `mix(A|W)`, by (×-out), and is all that A\ᵐC needs.
- *Over a groupoid.* Let K be an object over Γ with its `grpd_1` datum, and X → K a map over Γ. After an entry k : W → K, an entry e : X ×_K W → T is allowed. A × W is the case K = ⊤. It gives the functions between the members of a family over K.
- *One form for all of these* (`core-and-points-operations.md` §2C, unchecked). An entry e : S(W) → T is allowed for S(W) = μΔ′(W), where W is a parameter of the signature Δ′ and occurs *linearly*: the target of each entry of Δ′ is its sort X, and the source contains W or X exactly once, as an input of a multimap, as the factor of A × –, or as the factor of – ×_K A over a groupoid K. One exception: Δ′ may ask that every k-cell of its sort X comes from a cell of type ≡, by two entries over [⟦Dᵏ⟧, X] with its universal cell f : x → y, namely c : x ≡ y and |c| ≡ f. A map W → K used in S(W) is an earlier entry of the cone. The four sources above are cases, and |W|, the free groupoid on W, is a new one. It gives the core.
- *Boundaries.* With several sources, a boundary u or v may also use maps S(W) → S′(W) that are natural in W, on the side of the apex. *Example:* inverse data for a map m : A → C over a groupoid K (`full-by-image.md` §4) have an entry s : W ×_K C → A, and one of the two cells needs s after W ×_K m : W ×_K A → W ×_K C. The maps needed so far are: S applied to parameters, the projections of ×, and the operations of Δ′, such as η : W → |W|.

*Model.* Φ(–) is represented by a finite limit: start with the product of the T's (with (A \ T) / B, or the exponential, for these forms), and for each r take the pullback of [⟦Dᵏ⟧, T] along (u, v). For r of type ≡ take the object of invertible cells in its place. So no new limits arise. For the entry over K the representing object is the exponential in the slice over K. It exists because every map into a groupoid is exponentiable, so X ×_K – preserves colimits of objects over K.

**The uses in the spec.**

| Limit | Cone context |
|---|---|
| ⊤ | no entries |
| A × B | a : W → A, b : W → B |
| pullback of f, g | a, b, r : a ; f ≡ b ; g |
| equalizer of f, g : A → B | a : W → A, r : a ; f ≡ a ; g |
| comma f ↓ g | a, b, r : a ; f → b ; g |
| hom object Hom_C(x, y) | r : ! ; x → ! ; y, for ! : W → ⊤ |
| lax cotensor [⟦Θ⟧, C] | e : (W, ⟦Θ⟧ ▸ C), or one entry for each cell of Θ |
| lax limit of an arrow f : A → B | a : W → A, b : W → B, r : b → a ; f |
| pseudo limit of the same | r : b ≡ a ; f |
| lax limit over an index Θ | the cone context of chapter 5, with arrows. A labelled variable gives ≡ |
| weighted limit | the same, over the display |
| P_m(C), for h-levels | two parallel (m−1)-cells of maps W → C |
| Core(Y) | the pullback of η and j (sheet §11) |
| A\C, C/A | e : (A, W ▸ C), e : (W, A ▸ C) |
| A\ᵐC, function sets | e : A × W → C |

For a diagram with a composite in a boundary, that boundary is a term, written by the user or the elaborator. The algorithm of chapter 5 becomes a program that writes it. The kernel only checks its type. So (FIL) is not needed for limits and colimits, and an index is compared as a context like any other.

*Colimits* are μ of a signature, so they have this form already: the pushout is μ(X, a : A → X, b : B → X, r : f ; a ≡ g ; b).

*Not covered:* descent data, which still use a filler table.

## 2. The theorem

Fix Δ and Φ, and put L := ∀Δ.Φ. For each apex W let R_W : 𝒦(W, L) → Φ(W) be f ↦ π ∘ f, where Φ(W) is taken over Γ, Δ. A *k-cell of cones* from c to c′ is a cone with apex (W, ⟦Dᵏ⟧) and with the given ends.

> **Theorem.** Assume (S), and (intro), (β), (uniq) for all apexes. Let k ≥ 1, let u, u′ be parallel (k−1)-cells of 𝒦(W, L), and let θ : R u → R u′ be a k-cell of cones, directed or not. Then there is v : u → u′ with R v ≡ θ. If θ has type ≡, so has v. The pair (v, R v ≡ θ) is unique up to ≡.

*Proof.* Write |X| for the space whose points are the objects of X and whose paths are the cells of type ≡.

**Step 0. (S) is an equivalence of spaces**, from the multimaps (A, ⟦Θ⟧, B ▸ T) to the Θ-diagrams. The two maps are operations over Γ, and nothing is bound, so they act on cells of type ≡ between their parameters, and the cells of (S) are natural in them. So they are inverse equivalences.

*Two forms that are used below.*
- *Composites.* rec(ϑ) ; h ≡ rec(ϑ ; h), for h : T → T′. Both sides restrict to ϑ ; h, so this is the second line of (S).
- *Cones.* A cone also has cell entries r : u → v, whose ends are composed with terms over Γ, Δ. A cell of dimension j into K is a multimap with one more input ⟦Dʲ⟧, by (S). So a Θ-diagram of cones is a Θ-diagram for each entry, with ⟦Dʲ⟧ among the inputs A at a cell entry, and by *Composites* its ends are the ones asked for. So (S) holds for cones in place of multimaps.

**Step 1. |R_W| is an equivalence of spaces, for every W.** Step 0's argument does not apply, since Λ binds Δ.
- *Components.* (intro) and (β) give surjectivity, (uniq) gives injectivity.
- *Injectivity on π_n, n ≥ 1.* Let l be an n-loop at f in |𝒦(W, L)| with R l ≡ 1. Let Sⁿ := ⟦x, c : refl ≡ refl⟧ be the free object on an n-loop of type ≡. By (S), l is a map l̂ : (W, Sⁿ ▸ L). Let f̂ be the constant one. By Step 0 for cones, R l̂ ≡ R f̂. By (uniq) at the apex (W, Sⁿ), l̂ ≡ f̂. Restricted to the generators this is a cell p : f ≡ f such that l, moved along p, is ≡ 1. So l ≡ 1.
- *Surjectivity on π_n.* Let m be an n-loop at R f in |Φ(W)|, and m̂ the cone with apex (W, Sⁿ). By (intro) and (β) there is g with R g ≡ m̂. At the base point this is a cell θ₀ : R g₀ ≡ R f. By (uniq) there is q : g₀ ≡ f with R q ≡ θ₀. Move the loop of g along q to a loop l at f. Then R l is the loop of R g moved along θ₀, which is m.

The second part of (uniq), π ∘ u(θ) ≡ θ, is used in the last item. A bijection on free homotopy classes of loops would not be enough.

**Step 2. Directed cells.** Restriction to the boundary gives a commuting square

    |(W, ⟦Dᵏ⟧ ▸ L)|   →  |Φ(W, ⟦Dᵏ⟧)|
          ↓                    ↓
    |(W, ⟦∂Dᵏ⟧ ▸ L)|  →  |Φ(W, ⟦∂Dᵏ⟧)|

whose horizontal maps are equivalences, by Step 1. So the map between the fibres over (u, u′) and (R u, R u′) is an equivalence. By (S), the fibre on the left is the space of k-cells u → u′. The fibre on the right is the space of k-cells of cones, by definition. (These are homotopy fibres: the cell found first has ends ≡ u and ≡ u′, and it is moved along these two cells.) For ≡ use Step 1 for the paths from u to u′. ∎

*As terms.* For existence, the proof is for each k a finite construction from (S), (intro), (β), (uniq) at finitely many apexes, and cells of type ≡. Uniqueness of (v, R v ≡ θ) at all levels uses injectivity on π_n for every n, one construction for each n.

*No circle.* Sⁿ and ⟦Dᵏ⟧ are used only through (S), which is assumed for them at every target. In particular they are objects given by (S), and not by an initial model whose signature has an entry of type ≡.

*When Δ is empty* nothing is bound, and Step 0's argument gives Step 1. So for limits (uniq) can be replaced by the simpler η : Λ(π ∘ f) ≡ f.

*Without (S)* I have no proof. Level 0 determines L up to equivalence by the maps into it, but says nothing about the 2-cells of the ambient between such maps. (S) is what turns those cells into maps.

## 3. What it removes

*Correction, 2026-12-23.* A k-cell of cones in §2 has at an entry r : u → v a cell between multimaps out of (W, ⟦Dᵏ⟧). The former rule took a transfor, with a filled square there. The two agree only if the multimap (⟦D¹⟧, ⟦Dᵏ⟧ ▸ ⟦D¹ ⊗ Dᵏ⟧) exists, which is open (ledger S113). So the first row is right for the form of §2 only.

| Now | After |
|---|---|
| (higher): Λ on cells at every k, with prescribed boundary, in computed transfor shapes | derived |
| filler tables and (FIL) for limits and colimits | gone |
| labels μ on an index, and `mix(A\|Φ)` in A\ᵐC | types and sources of entries |
| witnesses `lift` and `cmp` for BREP | gone, as (β), (cone) and (uniq) have type ≡ |

**FULL is not covered.** Put π : Π(w ; e) in a cone, for the generic point w of W. Then the theorem needs (intro) at the apex (W, ⟦Dᵏ⟧), so Π at a generic point of W ⊗ ⟦Dᵏ⟧. In the model that point is a point of W and an end of ⟦Dᵏ⟧, but no rule says so (F1 of the check). So FULL keeps its own rule for cells, and stays a former of its own.

*The type of θ in (uniq).* π ∘ f ≡ π ∘ g is a list of cells of type ≡, one for each entry of Φ. At an entry r it says that π_r ∘ f, moved along the earlier cells, is ≡ π_r ∘ g. The rule must fix a term for "moved along". With the coherence rule of `invertible-cells-by-coherence.md` it is the coherence that contracts the earlier cells. Another choice gives an equivalent rule.

## 4. Which uses need the class `acc`

With `acc` gone, a source is a `lim` object or a list of them. `signatures-reduced.md` §3 unfolds colimits, ⊗ and nested signatures. Two cases are not covered there. I searched the spec, `ordinary-math.md`, `groupoid-core.md`, `k-core-theorem.md`, `truncation-of-initial-models.md` and the signatures in `checker/vignettes/`.

| Case not covered | Uses found |
|---|---|
| a source P × (U ⊗ V) with a sort in U ⊗ V | **none** |
| a nested signature with a boundary that uses μΔ′(X) other than by a recursor, for instance by descent over it | **none** |

The nested signatures that are used:

| Use | Source | After flattening |
|---|---|---|
| rose trees, μ(X, node : A × List(X) → X) (spec §9.1, §9.3), and recursion on them with objects as values (R-U) | A × List(X) | a second sort L with n : ⊤ → L, c : X × L → L, and node : A × L → X |
| lists over P in ⊗ form, nested (`checker/vignettes/24-sources.ktt`) | LP(X) | the same, with c : (X, L ▸ L) |

Neither has a cell entry, so there is no boundary at all. ℕ, ℤ, lists, trees, truncations, images, localisations, free objects and the k-cores have sources that are `lim` objects or lists of them, once coproducts are split. So `acc` and (PAR) can go, and no construction named in the spec is lost. What is lost is generality: a signature of one of the two kinds above. Whether they can be recovered is an open question, and no reason to keep the class.

## 5. Signatures over a base

> **Correction (2026-12-23).** An earlier version said that a sort over B is only a way to write entries p : X → B and d ; T(p) ≡ S(p) ; d♭, and that an initial model exists for any entries with `lim` targets. The second claim is false, so the kernel must check the first form.

*Counterexample.* Take Δ = (X, a : ⊤ → X, p : X → Z), with Z over Γ. A model morphism keeps the point a ; p of Z, up to ≡. If Z has two points that are not joined, there is no initial model. The target Z does not depend on X, and a constant target does not preserve limits.

So an entry with an object over Γ in its target needs a value in a fixed model. This is what the base model t is for:

    sort        X : ⋆,  p : X → B                                    t_X := B
    operation   d : S → T,  d° : d ; T(!) ≡ S(!) ; t_d               t_d : S[t] → T[t] over Γ
    cell        r : u → v (or u ≡ v),  r°, the same one level up     t_r of the same kind over Γ

Here ! is the map from the variable model to t. When T[t] is ⊤ nothing is asked. The models are the models of Δ with a morphism to t, that is, a slice, where limits exist and an initial model follows.

What can still go:
- the condition "a label only if the base part has it", since t_r has the type of r, → or ≡;
- the free choice of a term s with a cell s[t] ≡ t_d in place of S(!) ; t_d.

**The same point for S(W).** In e : S(W) → T with S(W) = μ(X; Δ′), every entry of Δ′ must have the target X. A target over Γ would need a base model.

## 6. The action of a model morphism on a `lim` expression

A model morphism h : σ → τ, with h_X : A → A′, has cells σ_d ; T(h) ≡ S(h) ; τ_d. So the rules use T(h) for every source and target of an entry. At a sort T(h) is h_X, at an object over Γ it is 1, and at a cotensor it is composition with F(h). At a limit T = ∀().Φ an entry r : u → v of Φ has ends that are built from terms over Δ. So one needs that such a term is natural along h. For a word in the operations this follows from the cells of h. For an arbitrary term it is the following lemma.

> **Lemma N.** Let S and T be `lim` over Δ, t : S → T any term over Γ, Δ, and h : σ → τ a model morphism over Γ, over the base model (§5). Then there is ν_t(h) : t[σ] ; T(h) ≡ S(h) ; t[τ].

Checked in `reviews/lemma-n-check-2026-12-23.md`. The induction below is from there.

*Proof.* Put W := S[σ], an object over Γ, and Δ_W := Δ, s : W → S. This is a signature, since S is `lim`. The base value of s is S(!_σ) : W → S[t_Δ], where !_σ is the map from σ to the base model.
1. (σ, 1_W) and (τ, S(h)) are models of Δ_W, and h is a morphism from the first to the second, since 1_W ; S(h) ≡ S(h). The base value of s at the second is S(h) ; S(!_τ) ≡ S(!_σ), by h ; !_τ ≡ !_σ and (Fun) below.
2. s ; t is a map W → T over Γ, Δ_W. By BREP at the cone target T there is Λ := Λ(s ; t) : W → T(G), for the generic model G of Δ_W, with Λ ; T(rec_ρ) ≡ (s ; t)[ρ] at each model ρ (`signatures-reduced.md` §1).
3. At the two models this gives Λ ; T(rec_σ) ≡ t[σ] and Λ ; T(rec_τ) ≡ S(h) ; t[τ]. By (cone), rec_σ ; h ≡ rec_τ, so T(rec_σ) ; T(h) ≡ T(rec_τ) by (Fun). So

       t[σ] ; T(h)  ≡  Λ ; T(rec_σ) ; T(h)  ≡  Λ ; T(rec_τ)  ≡  S(h) ; t[τ].  ∎

*Cells.* A k-cell between maps S → T over Δ is a map S → T/⟦Dᵏ⟧ by (S), and T/⟦Dᵏ⟧ is `lim`. So its naturality is a case of the lemma. On the ends it is ν of the ends, by the uniqueness of Λ.

**T(h) at a limit.** Let T = ∀().Φ with legs e_i into T_i. Then T(h) := Λ of the cone with
- e_i ; T_i(h) at a leg;
- r ▹ K(h) at an entry r : u → v of maps into K. Its ends u ; K(h) and v ; K(h) are moved to the ends that the cone asks for by the cells ν of the terms in u and v.

The cells ν are of type ≡, so they can be used on both sides of an arrow, and r keeps its direction. So a directed entry causes no difficulty: strong morphisms act on lax limits.

**Composites.** The proof uses

    (Fun)   T(f) ; T(h) ≡ T(f ; h)
    (Mul)   ν_u(f ; h) ≡ (ν_u(f) ; K(h)) followed by (S(f) ; ν_u(h))        for u : S → K

(Fun) at a limit T with an entry r : u → v into K needs (Mul) for u and v. (Mul) needs (Fun) at K, and that it is associative, which is a coherence one level up. So the statement to prove is: *for every m, T(–) is functorial up to coherences of level m, and ν is compatible with them.* T at level m uses its vertices, and its part before the entry, at level m + 1. The expression shrinks each time the level grows, so for each T and m the recursion ends and gives a term.

*No circle.* The recursion is on the length of Δ, and then on the size of T. For a limit T with entries r₁, …, r_n, first come all levels at the vertices, then the partial limits T₁, …, T_n = T in order. ν at an end of r_i goes from T_{i−1} to a vertex. An entry d of Δ has its source and target over the earlier entries.

*In the rules.* No rule is added. For words in the operations the elaborator can compute ν from the cells of h directly. The two agree up to ≡, since rec_σ ; h ≡ rec_τ is a cell of model morphisms.

## 7. To be checked

1. *Done:* Step 0.
2. *Not needed under the first-or-last rule* (`higher-from-lemma-u.md` §3). Step 1 is checked, and for the sources that are `lim` objects or lists also as terms. For the other sources: that an n-loop of cones is a cone with apex (W, Sⁿ), as terms, for each form of entry. For e : A × W → T the source is A × (W ⊗ Sⁿ), and for e : X ×_K W → T it is X ×_K (W ⊗ Sⁿ), where k is now a map out of W ⊗ Sⁿ.
   For e : S(W) → T in general it is S(W ⊗ Sⁿ), and one needs S(W) ⊗ Sⁿ ≃ S(W ⊗ Sⁿ), as terms. *Argument for these sources (unchecked).* A map (S(W), Sⁿ ▸ T) is a map S(W) → T/Sⁿ, so a structure of Δ′ on T/Sⁿ over W. An entry A ⊗ X → X on T/Sⁿ is a multimap (A, T/Sⁿ, Sⁿ ▸ T). For X ⊗ A the input A stands between, and Sⁿ is moved past it, since cells of type ≡ are central. For A × X and A ×_K X the same holds after (C1′). An inversion entry is about diagrams in T/Sⁿ, which are diagrams in T with an input Sⁿ. So a structure on T/Sⁿ over W is one on T over W ⊗ Sⁿ, which is a map S(W ⊗ Sⁿ) → T. For S(W) = |W| this says that |W| ⊗ Sⁿ is the free groupoid on W ⊗ Sⁿ, and `core-and-points-operations.md` §2C, "Higher cells", derives it (unchecked), using the core for maps only.
3. *Done:* Step 2.
4. Whether (S) follows from the rules of chapter 8 when arrows between multimaps are *defined* as multimaps with an input ⟦D¹⟧.
5. Derivations that use (higher) with a chosen form of the cell of cones. They now get that cell up to ≡.
6. *Done:* §5.
7. §6, (Mul) at the lowest level as a term, for one directed entry, as a test. Only needed if the binder ∀Δ.Φ stays (`archive/sheet-section-6-first-or-last.md`).
