# Reading of `filtered-colimits-finality-lax-adjoints.md` §§5.1 and 5.2 (every n; one side is enough)

*2026-12-23, "Get the groupoid core by comprehension", at the coordinator's request. Read against `conventions.md` §§3.1 and 3.3 and against Johnson-Freyd and Scheimbauer, [arXiv:1502.06526](https://arxiv.org/abs/1502.06526), Definition 5.16, Propositions 7.10 and 7.13, Corollary 7.12 and Theorem 7.6, which I read in the paper.*

## Verdict

**§5.1 holds.** Lemma 8′, Lemma 8″ and Theorem 12′ are right, and the sides of the adjoints are right at every level. Theorem 12′ is Theorem 7.6 of JFS at j = 1, with the same sides, once JFS's lax and oplax are matched to the note's objects by the direction of the cell (§3). One sentence is missing in part 2 (L-1). **§5.2 holds too** (§4 below): Lemma 16 and Proposition 17 derive Corollary 7.12 of JFS, so nothing in §5.1 is cited any more.

## 1. Lemma 8′: which adjoint each part needs

I recomputed the proof in the conventions of the sheet.

**The 2-cells of ⟦D¹⟧\H.**
- A map W → ⟦D¹⟧\H is a map ⟦D¹⟧ ⊗ W → H, so ⟦D¹⟧ is in the first factor.
- By the Gray boundary ∂^ε(x ⊗ y) = ∂^ε x ⊗ y ∪ x ⊗ ∂^{(−1)^{|x|}ε} y:
  - *arrows:* ι ⊗ e gives α♯ : p ; u₁ ⇒ u₀ ; q, as the note says;
  - *2-cells:* ι ⊗ θ, for θ : α ⇒ β with ends θ_p and θ_q, is a 3-cell
    ```
    (θ_p ; u₁) then β♯   ⇛   α♯ then (u₀ ; θ_q).
    ```
- At θ = the unit 1 ⇒ α ; ρ this is the note's 3-cell, from η_p ; (α ; ρ)♯ to u₀ ; η_q. ✓

**The transposition.**
- With ρ♯ : p′ ; u₀ ⇒ u₁ ; q′, its mate along p ⊣ p′ and q ⊣ q′ is v : u₀ ; q ⇒ p ; u₁, using η_p and ε_q. ✓
- (α ; ρ)♯ is (p ; ρ♯) then (α♯ ; q′).
- Mates are natural, so the mate of η_p ; (α ; ρ)♯ along q is **v then α♯**. The mate of u₀ ; η_q is the identity, by a triangle law.
- Mates are an equivalence of homs and keep the direction of 3-cells. So the unit of α gives **v ; α♯ → 1**, and dually the counit gives **1 → α♯ ; v**. ✓

**The sides.**
- In the hom H(s u₀, t u₁), α♯ goes from p ; u₁ to u₀ ; q, and v goes back.
- A 3-cell v ; α♯ → 1 is a *counit* for α♯ ⊣ v, and 1 → α♯ ; v is a *unit*. So α♯ is the **left** adjoint, that is, it **has a right adjoint**, and the ends need right adjoints. This is exactly the statement.
- With the other orientation of the 3-cell, α♯ would have come out a right adjoint. So the statement depends on the Gray convention, and in the convention of the sheet it is right.
- The remark after the lemma, "the mixed cell has to be a left adjoint", agrees.
- In a 2-category the homs are 1-categories, so there this says α♯ is invertible. That is Lemma 8. ✓

**The rest of the proof** ✓.
- The reduction to P = Q = H holds, because adjoint data are properties.
- The triangle laws in ⟦D¹⟧\H have the triangle laws of p and q at the ends, and those of α♯ ⊣ v as their mixed parts.
- No truncation of H is used, so the lemma holds for targets of any dimension.

## 2. Lemma 8″ and Theorem 12′

**Lemma 8″** ✓.
- An object of Hom_{P↓Q}(u₀, u₁) is (p, q, α♯). That is an object of P′ ↓ Q′, with P′ → H′ = H(s u₀, t u₁) given by p ↦ p ; u₁, and Q′ → H′ by q ↦ u₀ ; q.
- Its arrows are the 3-cells displayed in §1. They are oriented exactly as the arrows of ⟦D¹⟧\H′. So the hom is P′ ↓ Q′ with the same orientation, and the induction applies to it.
- The unit of α is matched with the counit of α♯ ⊣ v, and the counit of α with the unit. Equivalences of homs carry adjunctibility of every order. ✓

**Theorem 12′, part 1** ✓.
- The mixed cell of ev_f is ev_x ⇒ (g ⊗ f) ; ev_y. That is the transpose of η under the dualities of x and y, and the mixed cell of coev_f is the transpose of ε.
- So Lemma 8″ gives the statement.

**Theorem 12′, part 2** ✓.
- Both D_odd (op) and D_even (co) reverse the order of ⊗ (`conventions.md` §3.3), so either takes ⟦D¹⟧\C to C/⟦D¹⟧. The note uses op, which also swaps x and y. That is harmless, since the condition is symmetric in them.
- In an adjunction of k-cells, the k-cells set the order of composition and the (k+1)-cells are the unit and counit. The sides swap exactly when one of the two dimensions is reversed. Under either dual exactly one is, for every k. ✓
- **L-1.** Under op, "ev and coev n − 1 times right adjunctible" becomes "left adjunctible". So part 2 also needs the left-handed form of Proposition 17 (§4 below). Say so where the mirror is used.

## 3. Against JFS Theorem 7.6

- *Their statement:* for lax (C↓), f is n-dualisable iff its ends are and f is n times **left** adjunctible. For oplax (C→) the same with **right**. Their n times adjunctible is one-sided at every level, as in the note.
- *Matching by the cell.*
  - In C↓ their cell is ev_f : ev_Y ∘ (f ⊗ f\*) ⇒ ev_X (proof of Proposition 7.10), with ∘ in applicative order. That is ((f ⊗ f\*) then ev_Y) ⇒ ev_X.
  - The note's ev_f in ⟦D¹⟧\C goes the other way. So **⟦D¹⟧\C is their C→ and C/⟦D¹⟧ is their C↓**.
- *The sides then agree.* ⟦D¹⟧\C goes with right and C/⟦D¹⟧ with left, in the note and in JFS. Lax transformations are maps into C/⟦D¹⟧ here and into C↓ there (their Definition 5.16).
- *The base cases agree.* Theorem 12 is their Proposition 7.10, with the same sides.
- *Their route.* They reduce n-dualisability to ev and coev being one-sidedly adjunctible (Corollary 7.12), then argue by induction (Proposition 7.13). The note's Lemma 8″ is that induction step, in its own form.
- *Not covered,* as the note says: their j-morphism version (higher twists).

## 4. §5.2

**Lemma 16** ✓. l : a → b, r : b → a, η : 1_a → l ; r, ε : r ; l → 1_b.
- The types fit: ε^R : 1_b → r ; l is a unit for r ⊣ l, and η^R : l ; r → 1_a is a counit for it.
- Whiskering preserves adjunctions. The right adjoint of a composite of 2-cells is the composite of the right adjoints, in the other order. And 1^R = 1.
- So the triangle (η l)·(l ε) ≡ 1_l, gives (l ε^R)·(η^R l) ≡ 1_l. That is the triangle of r ⊣ l at l, namely (l ; u) then (c ; l), for u = ε^R and c = η^R.
- The other triangle (r η)·(ε r) ≡ 1_r gives (ε^R r)·(r η^R) ≡ 1_r. That is the triangle at r. ✓

**Proposition 17** ✓.
- *Step 1.* In the delooping, X ⊣ X\* has unit coev and counit ev, with composition ⊗ in this order. Lemma 16 applies because m ≥ 1. The symmetry gives a second adjunction X\* ⊣ X, made from coev and ev with the swap. Uniqueness of right adjoints of X\* gives S, so ev^R ∼ coev and coev^R ∼ ev. ✓
- *Step 2, which the note asked to be pressed on.* I checked the bookkeeping.
  - Elements of D_j have right adjoints exactly for j ≤ m, so D_{m+1} is defined, but its elements are not asked to have adjoints.
  - The step at j + 1 ≤ m needs right adjoints of η_d and ε_d. Those are elements of D_{j+1}, so it needs exactly j + 1 ≤ m. ✓
  - From d^R ∼ d′ and the involution, d′^R ∼ d″ = d. So Lemma 16's d^R ⊣ d is, up to ∼, an adjunction d′ ⊣ d′^R. Adjunction data for a given left adjoint are unique, so ε_d^R ∼ η_{d′} and η_d^R ∼ ε_{d′}.
  - The map η_d ↦ ε_{d′}, ε_d ↦ η_{d′} squares to the identity, because d″ = d. ✓
- *Step 3* ✓.
  - Every iterated adjoint of d ∈ D_j is ∼ d or ∼ d′, and the witnesses are ∼ elements of D_{j+1}: d′ ⊣ d has the witnesses η_{d′} and ε_{d′}, and d ⊣ d′ has η_d and ε_d.
  - So JFS's two-sided condition ("adjunctible", with all iterated adjoints and their witnesses) holds down to level m. The converse is trivial.
- *The left-handed form.* Lemma 16 with left adjoints for right holds by the same proof (η^L : l ; r → 1, ε^L : 1 → r ; l), and so does Proposition 17. This gives the equivalence of (2) and (3) in Corollary 7.12, which L-1 needs. Add one line saying so.

## Items

| Item | Owner |
|---|---|
| L-1: in part 2 of Theorem 12′ cite Proposition 17, and state its left-handed form in one line | "Check the strict inner interchange proof" |
| Deriving Corollary 7.12 | **done**, by §5.2 |
