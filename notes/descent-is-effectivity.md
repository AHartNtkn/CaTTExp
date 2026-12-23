# Descent is one rule: (effective), for cocartesian fibrations

*2026-12-23, ledger S115, S109. "Verify the repaired inner interchange proof", which has the question whether the sign v can go. By hand, argument level. **Read, holds** (`reviews/descent-is-effectivity-check-2026-12-23.md`, and `reviews/descent-is-effectivity-second-check-2026-12-23.md`; their precisions written in); §§7 and 8 in `reviews/effective-with-pullback-check-2026-12-23.md`. It uses `second-variance-from-the-first.md` only for comparison; that note is read in `reviews/second-variance-from-the-first-check-2026-12-23.md`. I = ⟦D¹⟧ with generating arrow c : 0 → 1, S := A ⊗ I, q : S → A the projection, f ; g is f first. w_! is transport of a cocartesian family, w^* of a cartesian one.*

## Reading path

This note is the reference for descent. A newcomer needs only these, in order:
1. Fib(X) by lifts: [`fibrations-by-lifts.md`](fibrations-by-lifts.md). Commas, free fibrations and Yoneda: [`fibrations-from-cells.md`](fibrations-from-cells.md).
2. This note, §§0–5. Then the sheet text, [`descent-one-rule.md`](descent-one-rule.md), where (effective) has two clauses at both types.
3. What descent gives: [`descent-and-what-it-gives.md`](descent-and-what-it-gives.md). The classifier: [`directed-classifier.md`](directed-classifier.md).

Where the cited proofs live:

| Fact | Proof |
|---|---|
| (universal) at ≡ | [`universality-from-last-structures.md`](universality-from-last-structures.md), with step 3 written out in [`reviews/universality-from-last-structures-check-2026-12-23.md`](reviews/universality-from-last-structures-check-2026-12-23.md) |
| (universal) at →, both signs | §§1–2 here |
| (DESC-maps)⁺ at → | [`descent-comparison-form.md`](descent-comparison-form.md) §3, with step 1 replaced by §4 here |
| (DESC-maps) at ≡ | [`what-could-still-go.md`](what-could-still-go.md) §2 |
| (effective)⁻ and the cartesian sign | §5 here |
| (C2)⁺ | Corollary 3 here. (C2)⁻: Corollary 3 of [`second-variance-from-the-first.md`](second-variance-from-the-first.md) |
| (lax-sq), S113 | Lemma 2 step 1 of [`universal-from-descent.md`](universal-from-descent.md), from (lift) at arrows |
| Lemma E, Lemma S, finite colimits | [`descent-finite-colimits.md`](descent-finite-colimits.md) |
| The older Fib(X) gives the same fibrations | [`fib-two-forms-agree.md`](fib-two-forms-agree.md) |

Earlier statements of the rule (`descent-comparison-form.md`, `descent-forms-translation.md`, `descent-from-algebras.md`, `second-variance-from-the-first.md`) are superseded. They stay live only for the citations in this table and in `spec/`.

## 0. Outcome

The sheet has (universal) and (effective), each at T ∈ {→, ≡} and v ∈ {+, −}: eight instances. **Two are enough: (effective) at v = +, at ≡ and at →.** The other six follow from them with last structures, lift→, (cells), (img), (eqv) and (prod).

| Instance | Follows from | § |
|---|---|---|
| (universal) at ≡, both signs | last structures (known) | – |
| (universal) at →, both signs, with (A ⊗ I) ×_A E₀ as the cylinder | **last structures and lift→. No descent** | 1, 2 |
| (universal)⁺ at →, in the form of the sheet | the line above and (effective)⁺ | 3 |
| (DESC-maps)⁺ at →, without v = − | (effective)⁺ | 4 |
| (effective)⁻ at ≡ and → | (effective)⁺ and (DESC-maps)⁺ | 5 |

The two that are left are independent of each other (§8). The rule at → can be stated without inverted squares (§7).

Two notes said that at → the rule for last structures gives nothing towards (universal). That is not right. It gives nothing if one only unfolds the definition of the object of functions. It gives everything if one uses that this object is a fibration of the other variance.

*One idea throughout.* For a family E over S and an object Z let

    Π(E, Z) := ∀( s : X → S,  g : E ×_S X → Z ),

the functions out of the members. It is a family of the other variance: w acts by precomposition with transport. So statements about E of one variance are read off from Π(E, Z) of the other.

## 1. Functions out of a family are a family of the other variance

> **Lemma 1.** If E → S is cocartesian, then Π(E, Z) → S is cartesian, with w^* g := w_! ; g. If E is cartesian, Π(E, Z) is cocartesian, with w_! g := w^* ; g. No descent is used.

*Proof.* This is Proposition 5 of `fibrations-from-cells.md` with fewer entries. Let E be cocartesian and v : W ⊗ I → S an arrow from b′ to b.
- *Lift.* ℓ at g : E_b → Z is R_v ; g : E ×_S (W ⊗ I) → Z, where R_v is transport of E along the cell (v, 1) from v̂ to b ∘ q. That cell is W ⊗ – of the max square I ⊗ I → I, with sides c, 1, c, 1 and the unit coherence as filler. It is an arrow of [I, I], given by lift→. R_v uses the lifts of E along it as a whole, so Inv(P) at a general point t and not only at t = 1. The ends of R_v ; g are v_! ; g and g.
- *Inverse of P.* An arrow V₀ over (w ; v) with end g goes to τ ; V₀ over w, where τ is transport of E along (1, v).
- *The two composites* are compared over W ⊗ ⟦[2]⟧. There E ×_S (W ⊗ ⟦[2]⟧) is the pushout of the parts over the two edges, which is (universal) at ≡. The computation is the one written there, and it does not look at the other entries.

The cartesian case is the same with the arrows of E's transport reversed. ∎

## 2. (universal) at → without descent

For E cocartesian over S = A ⊗ I with ends E₀, E₁ and transport t : E₀ → E₁ put

    P(t) := ( (A ⊗ I) ×_A E₀ ) ⊔_{E₀} E₁ ,       glued at the end 1 along t.

The map λ : (A ⊗ I) ×_A E₀ → E carries (a, i, e) to the transport of e along the arrow (a, 0) → (a, i), which is a component of a cell ι₀ q → 1_S from lift→. With E₁ → E it gives P(t) → E over S.

> **Proposition 2.** P(t) → E is invertible. For E cartesian, with t : E₁ → E₀, the same holds for P⁻(t) := ((A ⊗ I) ×_A E₁) ⊔_{E₁} E₀, glued at the end 0.

*Proof.* Let E be cocartesian and Z any object.
1. A map E → Z is a section of Π(E, Z) over S = A ⊗ I. It is two points g₀ : E₀ → Z and g₁ : E₁ → Z over the ends, and an arrow g₀ → g₁ over the generating cell c : ι₀ → ι₁.
2. Π(E, Z) is cartesian by Lemma 1. So such arrows are the arrows g₀ → c^* g₁ = t ; g₁ over the identity of ι₀, with parameter A. By Inv(P) this is an equivalence.
3. An arrow over the identity of ι₀ is a map A ⊗ I → Π(E, Z) over ι₀ q, so a map (A ⊗ I) ×_A E₀ → Z. Its ends are g₀ and t ; g₁.
4. So maps E → Z are the maps P(t) → Z. The correspondence is composition with P(t) → E: from 2 to 1 one composes with the lift R_c ; g₁, and λ followed by R_c is t after the projection. It is natural in Z and holds for cells of type ≡. Take Z := P(t) and Z := E.

For E cartesian, Π(E, Z) is cocartesian. Use arrows c_! g₀ = t ; g₀ → g₁ over the identity of ι₁. ∎

*A check against a model.* In (∞,1)-categories with × in place of ⊗, everything on the sheet holds but descent at →. There the first clause of (effective) fails, and (universal) holds (`descent-comparison-form.md` §4a). The Proposition says that it has to.

*A check of the content.* For A = ⊤ and t = 1 it says that E over I with transport 1 is I × E₀. It does not say that this is E₀ ⊗ I with squares inverted. That is (prod), and over a base it is (C2).

## 3. (universal)⁺ in the form of the sheet, and (C2)

The sheet uses L(h): E₀ ⊗ I with its vertical squares inverted, glued to E₁ along h.

*Note (2026-12-23, "Settle the kernel mark judgment"): the proof below uses (effective) in the earlier form, with L(t) and its clause on lifts. With the rule of the sheet (two clauses, P(h)) the same results come from Proposition 9 of §7, whose step 2 goes through `universal-from-descent.md`, and from (glue-tr) (`descent-one-rule.md` §2).*

> **Corollary 3.** (effective)⁺ at → gives (universal)⁺ at →, and (C2)⁺: (A ⊗ I) ×_A E₀ is E₀ ⊗ I with its vertical squares inverted.

*Proof.* Let E be as in §2. By (effective), L(t) → S is a cocartesian fibration with ends E₀, E₁ and transport t. By Proposition 2, for L(t) and for E, both are P(t). Let ψ be the equivalence E ≃ P(t) → L(t). The canonical map L(t) → E followed by ψ is 1, by the universal property of L(t): it is the identity on E₁, and it sends the arrows m to the lifts e → t(e) and these to lifts of L(t), which are the arrows m by (effective). So the canonical map is the inverse of ψ, up to ≡. (C2) is the case E := q^*E₀. ∎

So (universal) is not an assumption at any T or v. The content of the choice of L(h) over P(h), that is (C2), sits in (effective).

*The rule can also be stated with P(h) in place of L(h)*, without inverted squares (§7).

## 4. (DESC-maps)⁺ at → without the cartesian sign

The proof in `descent-comparison-form.md` §3 uses v = − at → twice: in §3.3 step 1, and in Lemma 2 for the end 0. So a proof of D⁻ from D⁺ that cites (DESC-maps) has a circle, unless these are replaced. Here is the replacement. Lemma 1 there, the half of Lemma 2 about the end 1, and Lemmas 3 and 4 use v = − at ≡ at most.

> **Lemma 4 (the end 0).** Let F be a cocartesian fibration over S, f in F₀ over x, and w an arrow (x, 0) → (y, 0) of S. Then w_! f ≅ q(w)_! f. So the arrows of S from the end 0 to the end 0 are those of A.

*Proof.* F is L(t), for its transport t. Let η : F₀ → T F₀ be the unit of the free fibration over A. *(With the rule of the sheet read P for L throughout: F is P(t) by Proposition 2, and P(1) = q^*F₀ by definition, so no (C2) is needed.)*
1. By Lemma 4 of that note there are maps of fibrations over S, k_t : L(η) → L(t) and k₁ : L(η) → L(1) ≃ q^*F₀. Both are the identity at the end 0.
2. In q^*F₀ the transport along w is q(w)_!. So this is so in L(η), and then in F.
3. Take F := (x, 0) ↓ S and f := 1. Then w ≅ ι₀(q(w)). As q ι₀ = 1, the claim about arrows follows. ∎

*Consequences.*
- The homs of I are Hom(0, 0) ≃ Hom(1, 1) ≃ Hom(0, 1) ≃ ⊤ and Hom(1, 0) ≃ ∅. So (Ends) holds, by `collage-equivalence-new-kernel.md` §6, whose other inputs do not use the sign.
- {0} → I is a cartesian fibration: I ↓ 0 ≃ ⊤, tested on objects and homs. So pulling back to the end 0 preserves pushouts.
- *The core of S.* Let m : J → S be the full image of Core(A) ⊔ Core(A) → S, which is monic by Lemma 4. The maps ι₀, ι₁ factor through J, and so does the arrow c between them, since m is fully faithful. This gives a section of m. A monic map with a section is an equivalence, so Core(S) ≃ Core(A) ⊔ Core(A).

> **Lemma 5 (testing a cell).** Let n, n′ : J → E′ and let θ : n → n′ be a cell. θ is invertible if its components over Core(J) are, and its naturality squares at the arrows of J between points of Core(J) are, with any parameter.

*Proof.* θ is a map J → [I, E′]. Let J′ be its pullback along the monic map E′ → [I, E′]. By lift→ an arrow of [I, E′] is two components and a filler, and it lies in E′ iff its ends do and the filler is invertible. So J′ → J is an equivalence on homs over the core and on the core. Use `smallest-type-theory-comparison.md` §3.1, which is read twice (`reviews/full-faithfulness-on-objects-check-2026-12-23.md`; `equivalences-without-directed-descent.md` §1, with step 2). ∎

*§3.3 step 1, replaced.* Let n := Φ(h₀, h₁, σ), and let θ : w_! n(e) → n(w_! e) be its comparison, over J := E ×_S [I, S] with points (e, w : p e → s). Its components are invertible by steps 2 and 3 there. An arrow (e, w) → (e₁, w₁) of J is (a : e → e₁, b : s → s₁, φ : w ; b → p a ; w₁). It is a composite of
- (1, b, 1), from w to w ; b. The square is the coherence (tr-comp), invertible;
- (1, 1, φ), between arrows with the same ends. Both lie in one of the three parts (0 to 0, 0 to 1, 1 to 1), where θ is invertible as a whole, by steps 2 and 3;
- (a, 1, 1), from p a ; w₁ to w₁. Write a as the lift of p a and a vertical arrow. At the lift the square is (tr-comp) again. At the vertical arrow both points lie in one part.

By Lemma 5, θ is invertible. ∎ Step 3 uses Lemma 5 of that note, whose proof uses Lemma 2 at the end 0. Lemma 4 here gives this.

So (DESC) and (DESC-maps) at v = + follow from (effective)⁺ alone. The case ≡ of (DESC-maps), `what-could-still-go.md` §2, uses (universal) at ≡, and (effective)⁺ at ≡ and, over ⊤, at →.

## 5. (effective)⁻, directly

Let S be a base of descent, at ≡ or at →, with cartesian fibrations over the pieces and gluing datum h. At → these are E₀, E₁ over A and **any** map h : E₁ → E₀ over A, and P := P⁻(h). At ≡, P is the pushout of the totals. Let p : P → S.

**Construction.** For an object Z glue the cocartesian families of functions out of the members:

    G_Z over S,   from Π(E₀, Z), Π(E₁, Z) and the map  h ; –  :  Π(E₀, Z) → Π(E₁, Z)     (at ≡: from Π(E_B, Z), Π(E_C, Z)).

This is (effective)⁺. At → any map over A is allowed, and h ; – preserves lifts only if h does. By (DESC-maps)⁺:
- composition with k : Z → Z′ is a map of fibrations k_* : G_Z → G_{Z′};
- constant functions give a map of fibrations S × Z → G_Z.

*Evaluation.* ev : p^*G_Z → Z, (y, g) ↦ g(y). The total object p^*G_Z is glued from its restrictions to the pieces of P, by (universal) at ≡. On E₀ it is evaluation. On (A ⊗ I) ×_A E₁, at (a, i, y) and g over (a, i), carry g to the end 1 and evaluate at y. At i = 0 this is (h ; g)(y) = g(h y), so the pieces fit. Evaluation is natural in Z.
- *(E1)* If y → y′ is one of the given lifts of P over v (a lift in a piece, or the generating arrow h(y) → y), then ev of its lift is the identity g(v^*y′) → (v_! g)(y′).

*The section of inclusions.* inc : S → G_P has the value P_s → P at s. On the pieces it is the inclusion. At → the arrow over c is, by lifts in G, a vertical arrow h ; inc₀ → inc₁, that is a map (A ⊗ I) ×_A E₁ → P with these ends: the structure map of P⁻(h).
- *(E2)* ev(y, inc(p y)) = y, natural in y. On the cylinder piece: inc(a, i) carried to the end 1 is y ↦ (a, i, y), because the arrow of inc over c was defined by the structure map of P⁻(h).
- Let κ_w : w_!(inc_x) → inc_s be the comparison of the section inc at w : x → s. It is an arrow of functions P_s → P.

**The lift.** For w : x → s and y in P_s put

    w^*y := (w_! inc_x)(y),        ℓ_w(y) := κ_w(y) : w^*y → y.

Since p_*(inc_s) is the constant function s, and constants are preserved, w^*y lies over x and ℓ_w(y) over w. κ is a map on [I, S] ×_S P, so ℓ is a cell between maps, as Fib⁻ asks.

> **Lemma 6.** ev(ℓ_w(y), inc_x) ≡ 1, as an arrow w^*y → (w_! inc_x)(y) = w^*y, naturally in w and y.

*Proof.* Let End P be the object of (z, an arrow z → z). The left side gives a map [I, S] → G_{End P} over S, w ↦ (w_! inc_x, ε_w) with ε_w(y) := ev(ℓ_w(y), inc_x).
1. *It is a map of fibrations out of the free fibration* [I, S] → S. By (DESC-maps)⁺ this can be checked for v : s → s′ in a piece or the generating arrow. There ℓ_{w;v}(y) is ℓ_w(v^*y) followed by the given lift v^*y → y, because κ_{w;v} is v_! κ_w followed by κ_v. By (E1) the second factor contributes 1. So ε_{w;v}(y) ≡ ε_w(v^*y), which is transport in G_{End P}.
2. At w = 1 it is (inc_x, 1).
3. The map w ↦ w_!(inc_x, 1) = (w_! inc_x, 1) is also a map of fibrations with this value at 1. The first family is free on 1_x, so the two agree, by a cell that is the identity at 1_x. Its part in G_P is then the identity too, so ε ≡ 1 and not only a conjugate of 1. ∎

> **Theorem 7.** P → S is a cartesian fibration with the lifts ℓ. Its restrictions to the pieces are the given ones, and its transport is h.

*Proof.* **Inv(P).** Let w : x → s, y in P_s, and e in P. Give the arrows v : e → w^*y over some b : p e → x on one side, and the arrows a : e → y over b ; w on the other. The map sends v to v ; ℓ_w(y). In the other direction send a to

    R(a) :=  e  →  ((b;w)_! inc)(y)  →  (w_! inc_x)(y) = w^*y,

the first arrow being ev(a, inc_{p e}) by (E2) for its source, the second w_!(κ_b) at y. It lies over b.
1. *R(a) ; ℓ_w(y) ≡ a.* w_! κ_b followed by κ_w is κ_{b;w}. So the left side is ev(a, inc) ; κ_{b;w}(y), and this is a, by naturality of (E2): the section inc sends a to its lift followed by κ.
2. *R(v ; ℓ_w(y)) ≡ v.* ev is compatible with composition, so ev(v ; ℓ_w(y), inc_{pe}) is ev(v, inc_{pe}) ; ev(ℓ_w(y), b_! inc_{pe}). Followed by w_!(κ_b)(y) this is ev(v, inc_{pe}) ; κ_b(w^*y) ; ev(ℓ_w(y), inc_x), by naturality of ev in the function, at the vertical arrow κ_b. The last factor is 1 by Lemma 6. What is left is v, by naturality of (E2).

All of this is for generic points with parameters, so P is invertible as a map of objects.

**The ends.** Currying ev gives a map of fibrations G_Z → Π(P, Z), and restriction along the pieces a map back, which is a map of fibrations by (DESC-maps)⁺. One composite is the identity on the pieces. The other sends g : P_s → Z to a function that agrees with g on every piece of P, so it is the identity too. Hence Π(P, Z) restricted to a piece B is Π(E_B, Z), for every Z. So functions out of ι_B^*P and out of E_B agree over B, and E_B → ι_B^*P is invertible.

**The transport** over c is w^*y at w := c, which is inc₀(h(y)). ∎

> **Corollary 8.** (universal)⁻ and (effective)⁻ hold with P⁻(h) as the glued object, at both types, for every base and map. They hold with L⁻(h) too, by (C2)⁻.

*(C2)⁻* is Corollary 3 of `second-variance-from-the-first.md`, whose proof uses (DESC-maps)⁺ and is read. Its §2 together with §5 here is all that D⁻ needs. ∎

*Compared with the other proof.* `second-variance-from-the-first.md` §§3–5 gets (effective)⁻ through a classifier for contravariant families, the opposite category. The proof here needs neither, and it names the lifts. So the cost listed there, that glued contravariant families give terms going through the classifier, is gone.

## 6. The duality

*Asked by the coordinator: a kernel with one sign is no longer closed under the duality that reverses all cells, so what is lost?*
- **Nothing that was provable.** The duality is a statement about derivations: the image of a derivation is a derivation (`kernel-soundness.md` S.3). For a rule whose image is not a rule, the image is a derived term. By §5 it exists for (effective). So the statement stays true in this form, and so does every proof "by duality" at the level of derivations. S.3 needs one more line in its table.
- **What changes.** The image of a term is no longer about as long as the term. A program that computes the dual of a proof has to insert the terms of §5. No program does this now.
- **What is gained.** One rule in place of two, no parameter v, two instances in place of eight for soundness, canonicity and the checker.
- **The choice of + is a convention.** By the duality, (effective)⁻ would do as well.
- *The sign stays* in the definition of Fib^v and in "of either variance" for the sources N ×_P X. Neither is an assumption about descent. §1 needs both.

*A user who wants the mirrored rule* has it as an operation with the same premises and conclusion. So nothing wanted gets harder to state. What gets longer is the elaborated term.

## 7. The rule can use the pullback: no inverted squares

Let (effective)ᴾ be the rule at → with P(h) := ((A ⊗ I) ×_A E₀) ⊔_{E₀} E₁, glued at the end 1 along any h : E₀ → E₁ over A, in place of L(h). It says that P(h) → S is a cocartesian fibration, that the ends are E₀ and E₁, and that the arrows (a, 0, e) → h(e) over c are lifts.

> **Proposition 9.** (effective)ᴾ gives (effective)⁺ in the form of the sheet, and conversely.

*Proof.* The converse is (C2)⁺, Corollary 3. For the first claim:
1. *(DESC-maps)⁺.* Let E be P(t), by Proposition 2, and E′ another family. A map of fibrations n : E → E′ carries the arrow (a, 0, e) → (a, i, e) of (A ⊗ I) ×_A E₀ to a lift. So there n is e ↦ (0 → i)_! h₀(e), and n is determined by h₀, h₁ and the cell σ. Conversely these three give a map Φ over S by the same formula. It preserves lifts by §4: Lemma 4 of `descent-comparison-form.md` holds with P in place of L, since P(h) is P(η) ⊔_{T E₀} E₁ too, and the rest of §4 does not mention L.
2. *(universal)⁺ with L(t).* `universal-from-descent.md` proves it from (DESC) and (DESC-maps), and uses no form of the glued object. The case t = 1 is (C2)⁺.
3. So L(h) ≃ P(h) for every h, as a pushout of the two sides of (C2)⁺. ∎

*What the rule then is.* At both types the glued object is a pseudo pushout of total objects over a pseudo pushout of bases:

| T | S | glued object | h |
|---|---|---|---|
| ≡ | B ⊔_A C | E_B ⊔_{j*E_B} E_C | an equivalence over A |
| → | A ⊗ I | (A ⊗ I) ×_A E₀ ⊔_{E₀} E₁ | any map over A |

There is no Inv clause for squares, no "vertical arrow of E₀" and no multimap in it. By standard 14 this is the better statement. What it costs: a map out of the glued object is given on (A ⊗ I) ×_A E₀, and to give it as arrows e → h(e) one uses (C2)⁺, which is now a theorem.

*What a user writes and sees.*

| Task | With L(h) | With P(h) |
|---|---|---|
| Make a family over A ⊗ I | E₀, E₁ and h | the same |
| Read its members and transport | E₀, E₁, h | the same |
| Map out of the total object, A = ⊤ | a multimap (E₀, I ▸ Z), and a proof that its squares at the arrows of E₀ are invertible | an ordinary map I × E₀ → Z that is z₁ ∘ h at the end 1 |
| The same, any A | the same, for the vertical arrows of E₀, lax along A | a map (A ⊗ I) ×_A E₀ → Z: a value at each (a, i) and e over a |
| Give it by arrows e → h(e) | the definition | the operation (C2)⁺ |

*Example.* The mapping cylinder of h : E₀ → E₁. To map it to Z with P(h) one gives z₁ : E₁ → Z and a homotopy-style map I × E₀ → Z ending at z₁ ∘ h. With L(h) one gives an arrow z₀(e) → z₁(h e) for each e, and then the proof about squares. If z₀ and z₁ are already there, the second is the natural input, and the user calls (C2)⁺. If E₀ is a groupoid, the squares are invertible anyway and the two inputs are the same. So P(h) is the better type in the rule, and both ways of mapping out should be offered as operations. The types that a user of families meets, E₀, E₁ and h, do not change.

## 8. Neither case contains the other

*§§7, 8 are read and hold (`reviews/effective-with-pullback-check-2026-12-23.md`). In the gaunt model no reflection is needed at →, for A of any dimension: §2 there.*

**→ does not follow from ≡.** In (∞,1)-categories with × in place of ⊗, (effective) holds at ≡ and fails at →, by the example of `descent-comparison-form.md` §4a. (An earlier version named Cat_ω with ×. There (cells) fails.) ∞-groupoids are a simpler model: I is ⊤ there, and (effective) at → would make every h an equivalence.

**≡ does not follow from →.** *The model:* gaunt ω-categories, that is, the 0-truncated objects of Cat_ω: those X for which the cells of each dimension form a set. Objects are gaunt, first structures are the gaunt reflections, last structures are those of Cat_ω, and ⊗ is reflected.
- *The other rules hold.* A last structure with gaunt targets is gaunt. (eqv) holds since cells of type ≡ are identities. (prod): A ⊗ B with its mixed cells inverted is A × B in Cat_ω, which is gaunt already. (img), (cells) and lift→ speak about cells of gaunt objects.
- *(effective) at → holds.* The glued object formed in Cat_ω is gaunt when A, E₀, E₁ are: its arrows are arrows of E₀, arrows of E₁, and pairs (u : p e → z, an arrow t(u_! e) → y), with no quotient (`universal-from-descent.md` Lemma 3, for the family h). The same holds for A ⊗ I.
- *(effective) at ≡ fails.* The free object with one invertible loop is ⊤ here. If (effective) held at ≡, its loops would be ℤ.

So both instances are needed, each for a wanted result: ΩS¹ ≃ ℤ at ≡, and the homs of a collage and the classifier at →. **The set of two is minimal.**

## 9. What to check

| Item | Owner |
|---|---|
| **A reading.** First Lemma 1 and Proposition 2, on which the removal of (universal) rests. Then §4, Lemma 6, Theorem 7 step 2, and §§7, 8 | requested from the coordinator |
| That `fibrations-from-cells.md` Proposition 5 uses (universal) at ≡ only, as I read it | the same reader |
| Canonicity: (universal) as a derived term, so its row goes; (effective) at v = + is the only descent row | "Prove the whole kernel sound", once read |
| The sheet: remove (universal) and the sign, and state (effective) with P(h) | "Make the kernel uniform in CaTT style", once read |

## 10. Reasons and readings (moved from the kernel sheet §7)

*Here T is the type of the gluing cell, which the sheet writes ∼.*

- **Why only this.** That the transport of the glued family along c is h is also a theorem (§11). Descent for ∞-topoi is usually stated in two halves: every family over a glued base is glued from its restrictions, and every gluing datum is realised. *The first half is a theorem here,* at both types and both variances. A last structure may have a source N ×_P X, so the functions out of the members of a family form a family over the same base, and a map out of the total object is a section of it. (lift) at an arrow then gives the case → (`notes/descent-is-effectivity.md` §§1–3, read three times). If the source N ×_P X is ever restricted, the first half has to come back as a rule.
- **Why two types.** Neither case follows from the other (§8 there). At ≡ the rule gives ΩS¹ ≃ ℤ. At → it gives the arrows of a collage and the classifier of families. "Any map h" at → is what separates ⊗ from ×: with × for ⊗ the first clause fails for h that does not preserve lifts. At ≡ the entry h is an equivalence, which is a map of fibrations, since a fibration structure is a property. This is the marked form of straightening: lax transformations exactly at the unmarked cells (Loubaton arXiv:2406.05425 Thm 4.1.4.2). The clause on the ends is the only text of the kernel that says that ⟦D¹⟧ is not ⊤ (`notes/what-could-still-go.md` §3a).
- **Why one variance.** The rule for cartesian families is a theorem: the lifts are read off from the glued families of functions out of the members (`notes/descent-is-effectivity.md` §5). Cocartesian is a convention. The duality D that reverses cells of every dimension keeps the order of the factors of ⊗ and exchanges the variances and the ends of c. It sends a derivation to a derivation, with the image of (effective) replaced by the derived term. So self-duality is admissible, and no rule states it.
- **What it gives.** The operations (DESC), which glues fibrations, and (DESC-maps), which says that the map object between any two fibrations over S_T is the pullback of the map objects of the pieces (§11). Proposition B, on pushouts of fibrations over one base (`notes/lost-results-still-wanted.md` §2), is used at both types. (arr), that ⟦D¹⟧ has one arrow from 0 to 1, is a corollary. Lifting the identity shows that every fibration is the glue of its restrictions.
- **Every finite colimit.** Fib(colim_Γ[γ]), for a finite labelled index Γ, is glued from the pieces by (DESC) at most twice per variable, with no gluing along a cell of dimension ≥ 2 (`notes/descent-finite-colimits.md`, argument level, read with fixes). A d-cell variable is attached along γX ⊗ ⟦∂Dᵈ⟧ → γX ⊗ ⟦Dᵈ⟧ (⟦Jᵈ⟧, the free invertible d-cell, if labelled) at T = ≡, and γX ⊗ ⟦Dᵈ⟧ is the lax pushout of γX ← γX ⊗ ⟦D^{d−1}⟧ → γX.
- **Orientation.** At T = → and A = S, h gives the cells F₁(s) ∘ h_x ⇒ h_y ∘ F₀(s). These are the kernel's lax naturality cells (§2), so the cylinder is S ⊗ ⟦D¹⟧ with S on the left. The cylinder and the comma use the same – ⊗ I, which is checked on a square in the H review, §1.
- **Not stated.** (coll) is a lemma (`notes/reviews/coll-vs-desc-cyl-2026-12-23.md`). Universality over a finite index is a lemma (`notes/universality-new-kernel.md` §§3, 5): with any marking, the total object of a glued family is the lax colimit of the pieces with the mixed cells N inverted, (U-lax); at full marking N is empty and it is the colimit of the pieces, (U). At partial marking the plain lax colimit is not the total object: over one arrow it is F₀ ⊗ I where the total has F₀ × I. The statement is checked (`notes/reviews/u-lax-check-2026-12-23.md`); its inputs (C2) (§2 there) and the collage lemma (§5.1 there) are read, and both are corollaries of `notes/universal-from-descent.md`. The lax square, Inv(⟦D²⟧ → I ⊗ I / ~), is no input here. It comes from (lift) at an arrow (§6). Truncated families (DESC-tr) are derived (`truncated-families-glue.md`).
- **Status.** Argument level. The case ≡ is checked (`notes/reviews/descent-comparison-form-check-2026-12-23.md`), and the case → is checked with one repair, made (`notes/reviews/descent-comparison-form-directed-check-2026-12-23.md`). The earlier form, with (DESC) and (DESC-maps) as the rules, was reviewed twice (`notes/reviews/descent-from-algebras-check-2026-12-23.md`, `…-second-reading-2026-12-23.md`, `…-second-check-2026-12-23.md`). The removal of (universal) and of the second variance is read three times (`notes/reviews/descent-is-effectivity-check-2026-12-23.md`, `…-second-check-…`, `…-second-reading-…`), and so is the present form of the glued object once (`notes/reviews/effective-with-pullback-check-2026-12-23.md`). The checks before these are of the form with E₀ ⊗ I in place of (A ⊗ I) ×_A E₀. **Theorem R** is written for (effective) and Fib(X) by lifts (`notes/theorem-r-proof.md` §4.9′). **Canonicity** is written for the earlier form (`notes/canonicity-new-kernel-assembled.md` §15 for (DESC-maps), read in `notes/reviews/canonicity-first-last-structures-check-2026-12-23.md` §4c). Both also carry over from it, since the two forms translate into each other (`notes/descent-forms-translation.md`, read). Soundness in Cat_ω is by straightening (Gepner–Heine arXiv:2608.02592; Loubaton arXiv:2406.05425 Cor. 4.1.4.3), with Fun(–, Cat_ω) sending the colimit to the matching limit, lax at T = →.

**Tests of the definition of Fib(X).** *Tests* (`notes/fibrations-by-lifts.md` §3, read). (a) 1_X is a fibration, also with directed 2-cells: α := cod and ℓ := uni. Its naturality cells are the fillers of lax squares, and they may be directed. (b) An endo-transformation over ⊤ that is not invertible is refused as ℓ, by the ⟦D¹⟧-points of P, though P is the identity at points. So j has to be Inv of a map of objects and not of each hom. (c) A second lift over X with p = 1_X is ≡ to uni, since c has type ≡. Forms with a unit u fail one of the three (`notes/fib-as-adjunction.md` §2). *The older form* had α and o with a unit a : α ∘ η ≡ 1 over X (its cell over X is t) and Inv(α · ρ), for a cell ρ made from a connection. The two agree (`notes/fib-two-forms-agree.md`, read), so the proofs written for it carry over. Without a and t they do not agree: the free groupoid on E, over ⊤, has Inv(α · ρ) but not j. Proposition B and the other steps of the proof of descent are also done directly for lifts (`notes/reviews/descent-proof-with-lifts-check-2026-12-23.md` §§2, 3, read in `notes/reviews/descent-proof-with-lifts-reading-2026-12-23.md`).
