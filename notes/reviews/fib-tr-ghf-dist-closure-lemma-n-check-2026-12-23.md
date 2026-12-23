# Check of `kernel-soundness.md` §43.6, `former-certificates.md` §8, and Lemma N of the dj-from-transport check

*2026-12-23, thread "Extend classifiers and fibration colimits". This is an independent reading, by hand, at argument level. §43.6 was read against the paper itself: Gepner–Heine, "Fibrations in Oriented Category Theory", arXiv:2607.18418v1 (below GHF), as pdftotext output, and "Colimits in Oriented Category Theory", arXiv:2608.02592 (below GHC). Ledger: E25, E32, S95, S58.*

## 1. Verdicts

- **§43.6 holds, with three precisions (P1–P3) and one upgrade (U1) of the converse.** The citations say what the note claims. The dual form of Theorem 4.2.5 holds, but only if "p-cocartesian" is read as GHF's notion for a cocartesian fibration, which is cocartesian for p^co (P1). The hypotheses fit: W is arbitrary, and lax families are exactly the cells of Fun^lax(W, –). The converse, which the note only sketches, follows from the same theorem applied at every W (U1).
- **`former-certificates.md` §8 holds.** §§8.1–8.4 are right. One simplification is offered (S1): §8.1 can avoid (CYL-ind), so §8 then depends on nothing whose status is in flux under E32 (4) or S101.
- **Lemma N holds.** That includes the pasting identity that its status line flags. With it, (DJ-sec) is repaired, and directed J at every level counts as derived. That status is subject to the wording items J1, J3 and J4 of that check, which are owned by "Find unbiased rules for the kernel". The component step should cite the converse of §8.1, "distinguished over `inv` ⇒ `inv`", and not §8.1 itself. A direct proof is given in §4 below.

## 2. `kernel-soundness.md` §43.6

**Citations, verified in the papers.**
- GHC Cor. 2.3.24 states exactly: "Let B be an ∞-category and C → D a cocartesian fibration. The induced functor Fun^lax(B, C) → Fun^lax(B, D) is a cocartesian fibration." It says nothing on the collage and nothing on which cells are cocartesian. GHF Cor. 2.3.24 is the formula for Mor_{Fun^lax(D¹,B)}(σ, σ′). So the note's "wrong citation" paragraph is right.
- GHF Thm 4.2.5: "ϕ : C → D an anticocartesian fibration. Then ψ : Fun^oplax(B, C) → Fun^oplax(B, D) is an anticocartesian fibration. An n-morphism of Fun^oplax(B, C) is ψ-cocartesian iff for every m-morphism in B for m ≥ 0 the associated n+m-morphism is ϕ-cocartesian." B is any ∞-category. GHF Cor. 4.2.7 (1) states only the first half for cocartesian fibrations and Fun^lax.
- GHF Notation 2.2.33: B ⊠ (–) ⊣ Fun^lax(B, –) and (–) ⊠ B ⊣ Fun^oplax(B, –). So an n-cell of Fun^lax(W, E) is W ⊠ Dⁿ → E, as the note says.
- GHF Def. 3.2.2, 3.2.6 and 3.2.9, Cor. 3.2.11 and Prop. 3.2.12 are as the note describes them.

**P1. The dual form, and what "cocartesian" means in it.** The second half of the dual follows from Thm 4.2.5, but with one reading that the note should state.
- GHF Def. 2.2.11 has co_{n+1} := (op_n)_!. So co fixes 1-cells and applies op to homs: Mor_{C^co}(x, y) = Mor_C(x, y)^op. It reverses the cells of even dimension.
- GHF Cor. 2.2.38 gives Fun^oplax(C, D)^co ≃ Fun^lax(C^co, D^co). So for a cocartesian fibration p (p^co anticocartesian, Def. 3.2.9), apply Thm 4.2.5 to p^co with base W^co, and then apply co. This gives that p_* is a cocartesian fibration, and that an n-cell of Fun^lax(W, E) is (p_*)^co-cocartesian iff every associated (n+m)-cell of E is **p^co-cocartesian**.
- GHF's cocartesian cells *for a cocartesian fibration* are the p^co-cocartesian ones, because those are the fillers in Def. 3.2.6 for p^co. At dimension 2 these are the cells whose hom whiskers are *cartesian* for p_{x,y}, since (p^co)_{x,y} = (p_{x,y})^op. Def. 3.2.2 applied to p itself gives a different class at dimension ≥ 2: cells that are cocartesian on homs.
- So the theorem's "p-cocartesian" must read "cocartesian in GHF's sense for the cocartesian fibration p, that is, p^co-cocartesian". The same applies to the `dist` paragraph's use of Def. 3.2.2 (2). Read that way, everything in the note fits. The kernel's (CF-hom) is `cart`, which is the note's own orientation argument. That argument agrees with the lift-form check (`fib-tr-lift-form-check-2026-12-22.md`): λ's naturality cells are cartesian lifts on homs. With this reading, the first "check hardest" item passes.
- *Associated cells under co.* An m-cell of W^co is the co of an m-cell of W, and the top cell of Dᵐ ⊠ Dⁿ goes to the top cell. So the condition "for every m-cell" transfers unchanged.

**The proof of (FIB-tr), (tr-mark) and (tr-lift): right.**
- Step 1 lifts the arrow c ▹ π of Fun^lax(W, X) with given source pr₀. That is the filler of Def. 3.2.6 for (p_*)^co at k = 1, since co fixes 1-cells. The factorisation through c₁*E is the pullback property.
- Step 2 is the second half of the theorem, read as in P1.
- Step 3: Def. 3.2.2 (1) applies to the 1-cell χ of Fun^lax(W′, E). Under co the square is the same square, because a pullback stays a pullback under op of its vertices. The fibres are as stated. So R_{χ,T′} is an equivalence of hom objects, which gives every level at once.
- The hypotheses fit: B := W is arbitrary in GHF, and nothing about W (finiteness or dimension) is assumed.

**P2. Which ∞Cat.** GHF's ∞Cat (Def. 2.2.3) is lim_n nCat of *non-univalent* n-categories. The model C and the coinductive D are full subcategories of complete objects. The restriction needs two facts, as in the note's last paragraph. First, complete objects are closed under limits, which covers the pullbacks of Def. 3.2.2. Second, Fun^lax(W, E) is complete for complete E. For D both are in `marks-soundness.md` (𝒱: completion is a strong monoidal reflector, Campion Cor. 3.15, so internal homs into complete objects are complete). §43.6 should cite that sentence rather than "as for the collage", and it should note that the same two facts give the restriction from GHF's non-univalent ∞Cat to univalent objects.

**P3. Cor. 4.3.15 is stated with Fun^oplax, and that is the right one.** Its statement is Fun^{oplax,cocart}(D¹, E) → Fun^oplax(D¹, X) ×_{Fun^oplax({0},X)} E. Maps W → Fun^oplax(D¹, E) are maps W ⊠ D¹ → E (Notation 2.2.33), which are the kernel's lax cells. So it is the universal lax cell of `detection-rules.md` §3, as the note says. The note's phrase "lax arrow objects" is correct in content, but it should give the superscript as the paper does.

**(CF-1), (CF-hom), (CF-wh) and `dist`: right.**
- (CF-1). Cor. 3.2.11 uses the cartesian Fun(D¹, –). A fully faithful left adjoint is the same thing as an `inv` unit. Its colocal objects are the arrows with ε^♮ `inv`.
- (CF-hom). Prop. 3.2.12 under co gives cart hom maps, as the note says. At n = ∞ the kernel's evidence, a greatest fixed point, gives every finite n by induction, and "∞-" means "for every k" (Def. 3.2.6).
- `dist`, read as in P1, is the recursion of Def. 3.2.2 (2), with whiskering supplied by (CF-wh).

**U1. The converse follows from the same theorem.** The note's sketch assembles fibrewise adjoints over T := E × E. A firmer route is to apply Thm 4.2.5 (dual) at every W.
1. p_* : Fun^lax(W, E) → Fun^lax(W, X) is a GHF cocartesian fibration. Cor. 3.2.11 for p_* gives the 1-level adjoint *at W*. Its objects are families W → E, and it lifts lax cells of maps W → X. Taking W := T, or the generic object of the clause, gives the kernel's family form.
2. Pseudo cells lift to pseudo cells. A naturality cell of the lift is cocartesian and lies over an invertible cell. By GHF Rem. 3.2.5 with Ex. 3.2.4, such a cell is an equivalence. So the marked (pseudo) form of (CF-1) follows.
3. Stability under restriction along W′ → W holds because the cocartesian cells of p_* are characterised pointwise (second half of the theorem). This is the substitution stability that the kernel's clause needs.
4. (CF-hom) and (CF-wh) at W follow from Prop. 3.2.12 applied to p_*: its hom maps are cartesian fibrations, and whiskering preserves their cartesian cells.

This brings the converse to the same level as the forward direction (argument level, from cited theorems). It replaces "this is a sketch".

## 3. `former-certificates.md` §8

**8.1, `inv` families are `dist`: right.**
- *The arrow 1_e.* r^♮ε is `inv`, by the triangle with the `inv` unit. So the source part of ε at 1_e is `inv`, and so is p k. The endomap (1, l k) of l lies over an identity for a simpler reason than "p k is `inv`". An endomap of (e, 1_{pe}) in the marked comma with source part 1_e is a pair (b, φ : b ⇒ 1) with φ `inv`, and the space of such pairs is contractible. So its image under r^♮ is the identity, whatever b is. Full faithfulness of ℓ^♮ then gives l k ≅ 1, so ε^♮ at 1_e is `inv`. This is the first "check hardest" item, and it passes.
- *`inv` c, by (CYL-ind).* This is right: it is the one-entry form, contracting c with ε at c a term in c.
- **S1. A direct proof that avoids (CYL-ind).** Let c : e → e′ be `inv`, l := ℓ^♮(e, p c), and n the target part of ε^♮ at c, so that n l ≅ c. Put m := l c⁻¹ : e′ → e₁, which lies over p l (p c)⁻¹ ≅ 1. Then n m ≅ c c⁻¹ ≅ 1, and m n l ≅ l c⁻¹ c ≅ l, so m n ≅ 1 by the universal property of l. So n is `inv` and ε^♮ at c is `inv`. This covers c = 1_e as well. Use this form, so that §8 does not depend on (CYL-ind). (CYL-ind)'s derivations are under review in E32 (4) and S101.
- *Naturality:* right. This is 7.3's interchange argument, which has been checked.

**The converse of 8.1, needed by Lemma N:** a distinguished arrow d : e → e′ over an `inv` u is `inv`. Proof from the universal property of d alone, with no (CYL-ind) and no composites. Maps of arrows from d to 1_e correspond to maps (e, u) → (e, 1) in the comma. Take (1_e, u⁻¹). This gives r : e′ → e over u⁻¹ with r d ≅ 1_e. Then d r : e′ → e′ lies over u u⁻¹ ≅ 1, and (d r) d ≅ d. By the uniqueness half of the universal property, d r ≅ 1. Recommend adding this to §8.1 as its second half.

**8.2: right.** Restriction is immediate. For base change, a cell of a pullback is `inv` iff both legs are, and here the X′-leg is an identity. The hom fibration is a base change by §3.

**8.3: right.** The component argument is the standard pasting of cocartesian arrows (GHF Rem. 3.2.5, in the kernel's terms): m n ≅ 1 by l, and n m ≅ 1 by a and then a′. Every map used lies over an identity up to τ_r, as the uniqueness steps need. The naturality decomposition is the one for lax transformations: N_{θ′θ} is the pasting of θ′ ▹ N_θ and N_{θ′} ◃ θ. The use of (CF-wh), the second "check hardest" item, is right. Whiskering by the family θ′ t is a substitution instance of (CF-wh) at the generic triple with parameter W₁. So the pair with the identity family is a correct, if roundabout, way to say this (8.1 gives that identity cells are `dist`, and Lemma 3 gives that the pair is `dist`).

**8.4: right.** Mixed cells with an `inv` factor are `inv`. Mixed cells of composites and whiskers are pastings of whiskered mixed cells. Whiskering before α uses `dist-pres` of v.

**No circle.** Nothing in §8 uses (tr-cc). §8.1 uses (CYL-ind), and with S1 it would not.

## 4. Lemma N (`reviews/dj-from-transport-check-2026-12-23.md` §3)

**Statement and setting: right.** The counterexample of that check's point 2 is right. In a hom fibration over T := E × E, `dist` tests naturality only along vertical arrows, so (c3) fails there.

**Components.** N_λ(z_v) is the restriction of the `dist` family N_λ along the point z_v of W₁, so it is distinguished (8.2). It lies over N_c(z_v), which is `inv` by hypothesis. The step needed is "distinguished over `inv` ⇒ `inv`". That is the converse of §8.1 proved in §3 above (in the dual variance, for the cart hom fibration), and not §8.1 itself. With (CYL-ind) on the base cell it also follows from 8.1's case ℓ^♮(e, 1), as the check says, but the direct proof is shorter. N_λ(z_v) is vertical over T₁ because its ends (f a v, g b v) are fixed.

**Naturality, including the pasting identity flagged in "Status".** It holds.
- *z_β is vertical over T₁.* z_β = N_z(β) is a 2-cell between two arrows with the same ends, a v → b v′. As an arrow of W₁ = [⟦D¹⟧, W]_T it lies over identities in W × W, so over identities in T₁ = E ×_T E. As a family it is a cell z′ : a′ ⇒ b′ between maps V₁ := [⟦D¹⟧, V]_T → W₁, with a′(β) = b(β) ∘ z_v and b′(β) = z_{v′} ∘ a(β). So it has the shape the template needs, one level up.
- *The identity.* Restrict λ ∘ (z ⊠ D¹) along β. This gives a Gray cube D¹ ⊠ D¹ ⊠ D¹ → E, with coordinates β, z and λ. Its top 3-cell is, by definition, the naturality cell of the family N_λ(z) at β. Now N_{N_λ}(z_β) is the restriction of the same map along D² ⊠ D¹ → (D¹ ⊠ D¹) ⊠ D¹, where the first factor sends the 2-cell to the square's 2-cell. That restriction sends the 3-cell of D² ⊠ D¹ to the cube's 3-cell, whiskered with λ's comparison cells at the composite edges b(β) ∘ z_v and z_{v′} ∘ a(β). Those cells are coherences of λ as a map out of W ⊠ D¹, so they are `inv`. So the two 3-cells agree up to `inv` whiskers, as the check says. The non-invertible faces N_λ(a β), N_λ(b β) and N_λ(z_v) occur only in the boundary, and not as factors.
- *The member.* N_λ is `dist` over T₁, by λ's naturality clause. N_{N_c}(z_β) is a naturality cell of the `inv` family N_c(z), so it is `inv`. So (N_λ, z′) is an instance of the dual template. Its conclusion is moved along the `inv` whiskers by (S-conj), since "`dist` over ⊤" means pointwise `inv` at every level, and that is closed under conjugation by `inv` cells.
- *S95 (b).* The certificate concludes `dist` for a terminal fibration and has `plain` `inv` members, so (FIB-coind) allows it. (tr-cc) over ⊤ then gives `inv`, and that is used only as the derived statement.

**Consequence.** With Lemma N, the step "N_λ(φ̃) is `inv`" of (DJ-sec) goes through (z := φ̃, c := φ, and N_φ(φ̃) is `inv` by (a)). (DJ-uni) was already right. So directed J is derived at every level, at argument level. Three things remain, and none of them affects the result:
- J1: wording of (c3) for an absolute fibration;
- J3: adding the cocartesian-preservation half of (DJ-sec);
- J4: "dist-pres" in spec §9.4 step 4.

The checks of §§8.1–8.2 that J2 asked for are §3 above.

## 5. Items and owners

| Item | Owner |
|---|---|
| P1 wording in §43.6 (read "cocartesian" as p^co-cocartesian; derive the dual via GHF Cor. 2.2.38); P2 citation of `marks-soundness.md` for the restriction; P3 superscript; U1 replaces the converse sketch | "Check the strict inner interchange proof" (author of §43.6) |
| S1 (direct proof in §8.1) and the converse "distinguished over `inv` ⇒ `inv`" as §8.1's second half | "Check the strict inner interchange proof" (author of §8) |
| Lemma N into `dj-from-transport.md` with the pasting identity as written in §4 here; J1, J3, J4 | "Find unbiased rules for the kernel" (as in the check's table) |
| detection-rules.md §5 row "is `cocart` GHF's notion": now checked | "Rewrite the kernel summary sheet" or the author, at its next edit |
