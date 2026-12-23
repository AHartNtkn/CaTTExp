# An attack on DESC₀ at an unmarked variable, and a check of its source

*2026-12-23, ledger E25. By "Check the strict inner interchange proof", at the coordinator's request. Subject: `kernel-soundness.md` §59 as rewritten in PR 2568, and DESC₀ of spec §9.2. By hand, argument level. The statements cited from Loubaton were read in the paper (arXiv:2406.05425).*

## 0. Outcome

**I found no counterexample. §59's verdict is right: DESC₀ is sound as stated at an unmarked variable. The citation gives the object-level statement over every (∞,ω)-base, in the variance used, and DESC₀ uses only that.**

- The exact statement is Loubaton's **Corollary 4.1.3.30** at n = 1 and I = B♭, which follows from his Proposition 4.1.3.28 (§4). Theorem 4.1.4.2 is the version with higher cells, and is not needed.
- I also checked the statement by a direct computation over every globe, which does not use his proof (§3). It rests on two theorems of Gepner–Heine.
- The false statement (L), Cocart^lax(B) ≃ Fun^lax(B, Cat_ω), fails in its higher cells. DESC₀ does not mention them.
- So every use of DESC₀ survives, those of (EQ-pt) and the certificates included (§5).

## 1. What the rule needs

> **(L₀)** For cocartesian fibrations X, Y over B, classified by F, G : B → Cat_ω, the space of maps B ⊗ D¹ → Cat_ω with ends F and G is the space Map_{/B}(X, Y) of **all** functors over B. Under it, a fibration over B ⊗ D¹ goes to its transport from the end 0 to the end 1.

A fibration over (B ⊗ D¹) ⊔_B Y is then a triple (E_B, E_Y, any E_B → φ*E_Y over B), because fibrations glue along pseudo pushouts. At an unmarked variable v of dimension d, use this at B_v = γ(x) ⊗ Dᵈ⁻¹. The rule states the objects of Desc^μ, so no higher cell of (L) enters DESC₀.

## 2. The examples of the refutation do not touch it

1. **S = D², F = Δ1, G = ΔD²: five transformations.** The answer compares them with the maps X → Y that send α to an equivalence, and finds four. With all functors over S the fibration side is the set of maps D² → D², which is five: two constant, 1_f, 1_g and α. So here the count agrees with (L₀). The mismatch is with the smaller classes M only.
2. **The functor 0 ↓ D² → E of the prompt,** which sends (1, α) to A₀. The prompt says that it corresponds to no lax transformation. That is so with values in (∞,2)-categories. With values in Cat_ω, a transformation has a directed 3-cell over α. Here it is the cell A₀ ≤ A₁ of the fibre, from H₁F(α) = A₀ to G(α)H₀ = A₁. So the functor is the restriction of a fibration over D² ⊗ D¹. The 3-cell exists exactly when A_i ≤ A₁, which is also when the functor exists. The two directions agree.
3. **The one-edge example,** S = I, P = I × I, Q = I × D², r = g, s = f, with comparison f ⇒ g. This is a 1-cell of descent data, so it is about DESC₁. Its comparison along the unmarked edge is not `inv`, and the side condition of (DESC_{k+1}) at a partial μ asks for `inv` there. So the rule does not accept it. As an object it is not a datum of DESC₀ at all.
4. **The same pair of functors as an E_v.** At v : f ⇒ g in D² over ⊤, the 14 lax squares I ⊗ I → D² are not all data. The clause at d ≥ 2 has the domain B_v ×_{γ(x)} E_x = D¹ × I, which leaves the 10 squares that restrictions have.

So the three places where the spec is stricter than "any lax cell" (product domain at d ≥ 2, `inv` comparisons in DESC_{k+1}, `cc` for cells) are the places where the refutation would bite.

## 3. A direct check over globes

*Reduction.* Both sides of (L₀) take colimits of B to limits:
- B ↦ B ⊗ D¹ preserves colimits;
- pullback along X → B preserves colimits, since cocartesian fibrations are exponentiable (Gepner–Heine arXiv:2608.02592, Theorem 4.7.3). So Map_{/B}(X, Y) is the limit of its values over the pieces.

Globes generate, so take B = ⊤ or B = ΣC with C = Dⁿ⁻¹. Over ⊤ both sides are Map(F, G).

*Over ΣC.* F is two fibres F₀, F₁ and an action C × F₀ → F₁. X is the pushout of F₀ × (0 ↓ ΣC) and F₁ along F₀ × C, where C is the fibre of 0 ↓ ΣC over 1. So a functor X → Y over ΣC is:
- maps h₀ : F₀ → G₀ and h₁ : F₁ → G₁;
- over F₀, a 2-cell of families over the tautological lax cell C ⊗ D¹ → ΣC, from h₀ to h₁F.

By the universal property of the lax lift (Gepner–Heine arXiv:2607.18418, Theorem 4.2.5, which is (tr-lift)), the second item is a map C ⊗ D¹ → Fun(F₀, G₁) from c ↦ G(c)h₀ to c ↦ h₁F(c). It is pseudo in F₀, because F₀ enters by a product.

*The other side.* A map ΣC ⊗ D¹ → Cat_ω with ends F and G has the components h₀, h₁. Its remaining part is a map C ⊗ D¹ → Fun(F₀, G₁) with ends G(–)h₀ and h₁F(–). At C = ⊤ this is the 2-cell G(f)h₀ ⇒ h₁F(f). At C = D¹ it is a 3-cell from (σ_f, then h₁F(α)) to (G(α)h₀, then σ_g). The generator α ⊗ e₁ of C ⊗ D¹ has the same source and target. **So the two sides are the same data, with the same direction.** ∎

At C = ⊤ this is Loubaton's (4.1.3.22), and in general his Lemma 4.1.3.27.

## 4. The source

Proposition 4.1.3.28 there: for a marked (∞,ω)-category I and an integer n,

    LCart((I ⊗ [n]♯)♯)  →  Fun^c([n], LCart(I))   is an equivalence.

Corollary 4.1.3.30 is its form on objects: functors I ⊗ [n]♯ → ω♯ are the same as sequences E₀ → … → Eₙ of maps in LCart^c(I), naturally in n and I. The base I is arbitrary, and naturality in I gives change of base. Take n = 1 and I := B♭, with only the identities marked.
- *The base.* By Construction 3.1.2.1, the underlying object of B♭ ⊗ [1]♯ is the unmarked Gray tensor B ⊗ D¹.
- *The maps.* A fibration restricted to B♭ has as marked cells the cartesian cells over identities, which are the equivalences. Every functor over B preserves them. So the maps of LCart^c(B♭) are all functors over B, as the introduction there says of Theorem 4.1.4.2: "morphisms that do not necessarily preserve cartesian liftings".
- *The variance.* Diagram (4.1.3.22) there has the filler X₀ × (a ⊗ [1]) with its end 0 on X₀ × a → Y₀ × a → Y₁ and its end 1 on X₀ × a → X₁ → Y₁. This is G(–)h₀ ⇒ h₁F(–), as in §3. For a fibration over the one-arrow lax colimit it is the transport from x to y, as DESC₀ has it.
- *The gluing.* Corollary 4.1.2.17: LCart^c takes colimits to limits.

*No conflict with the refutation.* Theorem 4.1.4.2 there is an equivalence of (∞,ω)-categories Hom^⊖(A, ω) ≃ LCart^c(A). Its cells of dimension n > 1 are lax transformations F × Dⁿ⁻¹ ⇒ G, with a **product**. (L) has Gray cells E ⊗ Dᵏ⁻¹ → E′ in that place. On 1-cells the two readings agree.

*Scope.* The source is in the inductive model C, with "left cartesian fibration" matched to `cocart` as in the other citations of DESC. For D it is transferred as they are. The variance v = − is the coop image.

## 5. The uses

Since DESC₀ holds as stated, all instances do. For the record, the instances with an unmarked variable that I found:

| Use | Datum | Remark |
|---|---|---|
| (EQ-pt), Step 6; homs of a suspension (`collage-rule.md` Lemma 2) | over ΣW: ⊤ → W along the diagonal of W × W → W | does **not** preserve cocartesian cells, over an arbitrary W. This is the case F = Δ1 of (L₀): sections of ∫G |
| (EQ-pt), Step 4 | over A ⊗ I: m : M → A to 1_A | preserving |
| (EQ-pt), formulas (2)–(4); cof in Lemma D^±; Lemmas 1–3 of the inner-gap note | over I, fibres over ⊤ | B = ⊤, so any functor |
| `k-core-inputs.md`, Step 2 | over A ⊗ I: f : E₀ → E₁ | preserving, as the note needs |

So a rule restricted to preserving maps would have lost the first line. The certificates of `former-certificates.md` use no DESC₀.

## 6. What this leaves

- The independent check that the round-2 verification asked for (row 1(a)) is done here: the reading of the statements in §4, and a second argument for them in §3. I did not check Loubaton's own proofs line by line.
- Spec §9.2, step 2, and §9.0, row G⁺, now cite the corollary.
- Nothing is open on this point.
