# Independent check of "Base-fixing equivalence by cylinder lifting"

*2026-12-22, thread "Verify coherence for homwise Steiner diagrams". The reviewer did not write the sketch. Object: `unified-engine.md` §5.3 (PR 1227), a candidate answer to Q1 of `conjectures/answered/gray-catt-base-fixing-decorations-prompt-2026-12-22.md`.*

**Verdict: the main idea is right, and the conclusion holds at argument level for the two instances (I) and (II), every finite Γ and every n. Three steps need amendment.**
- Step 1 as written does not go through: it uses a theorem of r5 outside its hypotheses. A shorter argument replaces it (§2).
- Step 2 passes, and is simpler than stated (§3). **It never inverts a cell that is only directed.**
- Step 3 leaves out a coherence that is needed. It is supplied (§4).

The conclusion for B23 does not follow (§6). The replacements in §§2 and 4 are this reviewer's, so they need a reading by someone else. The argument rests on Theorem HSS, whose Step 1 was replaced today (`theorem-hss-2026-12-22.md`).

## 1. The five points

| Point | Answer |
|---|---|
| 1. L-local equivalence, stated through d₁ | contractible fibres of d₁ are not enough; the relative form is needed (r5 App. B4 Thm 2.1, mirrored to d₁). With it, no localization is needed at all (§2) |
| 2. Padding cylinders as the types of κ | fine. In the replaced Step 1 the Leibniz form is never used, so there is nothing to compare |
| 3. Images of marked terms; algebra maps in place of substitutions | passes, and the maps **are** substitutions (§3) |
| 4. Composition of cylinders | existence passes; compatibility with lower faces was missing (§4) |
| 5. r5 §8's tower with S = S_c | passes in the replaced form: every package added is on a cell that is already invertible |

## 2. Step 1

**What fails.** The sketch runs "r5 §§6–8 verbatim" with the Gray model S_c as target. Those sections go through the reflection theorem (5.1). Its second condition is App. E3, which is stated for Cartesian targets ∏ Sᵢ and maps out of them. Composition in S_c is defined on the Gray tensor and does not factor through the product. An E3 for Gray targets looks plausible, but it is not in r5. There is also an ordering problem: K^T is a term that uses DES on lower κ's, so A_{G(Q)} is not a raw L-algebra on a context.

**Replacement.** Build P(G(Q)^inv) in this order. Every stage after the first is a trivial cofibration of raw L-algebras.
1. *All of 𝒞₂(Q).* It is homwise strong Steiner, so A_{𝒞₂(Q)} → S_c is a homwise globular trivial fibration (Theorem HSS).
2. *DES on 𝒞₂(Q).* Cells with identity image are already invertible there. So the packages are neutral, by r5 §5 for positive homs and §7 for ambient one-cells.
3. *The pairs (N₁(q, l), κ(q, l)), in context order, each followed by DES on the new marked cells.*
   - The boundary cylinder K^T from T¹[N₁ data] to T²[N₂ data] exists in the part already built. Its two endpoints have equal S_c-image by θ, and that part is trivial over S_c, so r5's relative pair-endpoint lifting applies.
   - Attaching the pair is the pushout of K_alg(∂Dᵏ) ⊔_{∂Dᵏ} Dᵏ → K_alg(Dᵏ), with Dᵏ the N₂ end. By adjunction, its lifting property against equifibrations f : A → B is that R_alg(A) → A ×_B R_alg(B) is a globular trivial fibration. That is App. B4 Theorem 2.1 with packages lifted exactly.
   - So the attachment is a trivial cofibration, the new algebra is still weak over S_c, and new marked cells are again already invertible.

The union is P(G(Q)^inv), and it is a homwise trivial fibration over S_c. This is (G⁺) for padded κ. The inputs are HSS for 𝒞₂(Q), θ, and r5 §§4, 5, 7 with App. B4–B6. It does not use r5 (5.1) or homwise strong Steinerness of G(Q).

## 3. Step 2, and the direction of κ

**Where the earlier proof failed.** It needed a generic term for σ(N₁(v, l)) in a context where κ is a directed variable, and there is none. The new proof lifts through d₁ in Y₂. That amounts to solving P(x) ≃ Q(N₂(v, l)) for x, and the solution uses inverses of the pads. So every pad must be invertible **in Y₂**. The pads are the tops of c(v, ∂l) and of the transported K^T.

- *They are invertible.* In G(Q)^inv each of these cells has identity image in S_c. The composite G(Q)^inv → Y₂ → 𝔉(𝒞₂(Γ)) factors through S_c, because N₁ and N₂ have the same image and κ goes to identities. So their images in 𝔉(𝒞₂(Γ)) are identities. Two-tier L marks such cells `inv` ((F1), Prop. 6.1), and Y₂ contains their inverses by DES.
- *The image of κ is an identity for every Γ.* The top of a lifted cylinder is invertible, and free Gray homs of finite contexts have only identity invertible cells (r2 Part II). No coherence of Γ is used.
- *Mixed cells.* This is where a directed cell could enter. For a base 2-cell α : f ⇒ g : x → y, the cylinder between α ▷ N₁(y) and α ▷ N₂(y) has the interchanger of α and κ_y as its top. L has that interchanger in one direction only. Its image is α ⊗ 1, an identity, because κ_y goes to an identity. So it is `inv`. An interchanger of α with a cell that is not a comparison never occurs as a pad.
- *Smallest instance (m = 1, n = 0).* The lift is σ(N₁f) = κ_x ; N₂f ; (f ◁ κ_y)⁻¹, from N₁x to f ; N₁y. The one inverse is of a whisker of κ_y. This is the arrow that the old generic context lacked.

**Transport is literal substitution.** The sketch extends the map P(G(Q)^inv) → Y₂ to DES fields "by exact package lifting". Then the choice of lift would matter, and the lower faces of different cylinders need not match literally. It is not needed. Marked terms go to marked terms, so DES(t) ↦ DES(t[…]) defines the map. It is a substitution, substitutions compose strictly, and the endpoint and face equations of Step 2 hold literally.

**One condition to state.** K^H_{Q,B,l} must be chosen with lower faces equal to K^T_{m,l} transported along the classifying map of coh_{Q,B} and its boundary terms. Induction on dimension allows this, and without it the variable step does not get well-formed lower faces.

**τ.** The sketch lifts through d₀, which gives c₁ from N₁ to τN₂. Step 3 uses the other direction. Build τ with the two decorations exchanged, again lifting through d₁. Then c₁ runs from τ𝒟₂ to 𝒟₁.

## 4. Step 3

τ(c₂(v, l)) followed by c₁(v, l) is an invertible cylinder from τσN₁(v, l) to N₁(v, l). But its lower faces are composites of two type comparisons. A comparison τσ ⇒ id needs lower faces that are the type comparison of the comparison itself on ∂v. For a composite face w these are two different cylinders, so a cell relating them is needed.

**Repair, by the same method.** For pasting Q use a context with N₁, N₂, N₁′ and
- κ : N₁ → N₂ and κ′ : N₂ → N₁′, as in §2;
- a pair (e, Φ) for each (q, l), with e : N₁ → N₁′ a cylinder whose lower faces come from the lower e's, and Φ : ĉ(κ, κ′, lower Φ) → e an invertible cell.

Here ĉ is a term chosen generically. It exists because the part already built is trivial over S_c. Since e is a free face of the invertible Φ, each pair is a trivial cofibration. So the context is still trivial over S_c, and E^H, Φ^H for heads can be chosen in it.

Over Γ, in Y₁, define by recursion:
- on terms, e and Φ by transporting E^H and Φ^H;
- on variables, e(v, l) := ĉ(τc₂(v, l), c₁(v, l), …) and Φ(v, l) := its identity.

Then e is an invertible cylinder from τσ to id, the identity on Γ and X, natural by construction. στ is symmetric. This is the form Lemma U4.3 needs.

**Without DES.** The prompt asks about raw L. The equivalence descends:
- In A_Δ, for every finite Δ, a cell of a positive hom with identity 𝔉-image is invertible. Coherence heads are covered by r2 Part XI §1.1. An operation head with identity image has a factor total with identity image, which is invertible by induction on the term, and then r2 Part XI §6.2 applies.
- Ambient one-cells with identity image are joined to the identity by ELid₁, which holds in every finite context.
- So A_Δ → P(Δ) is a trivial cofibration and has a retraction. Applying the retractions to σ, τ and the cylinders gives them in raw L.

## 5. What it settles in the sent prompt

*Written before the researcher response was read. The response refutes general Q1 as worded and proves Q2(a) in the Leibniz form: see `base-fixing-response-2026-12-22.md` §4, which replaces this table.*

| Question | Status if this check stands |
|---|---|
| **Q1, instances (I) and (II)**, every finite Γ, every n | **yes**, argument level |
| **Q1 for general pasting-equivalent systems** | **partly open.** Yes when each 𝒞ᵢ(Q) is coherent for pasting Q and the two have the same strict model, matching generators, types and heads. The prompt's hypothesis is weaker: it does not make 𝒞ᵢ(Q) coherent, and it asks for compatibility only up to comparison. The proof needs cylinders K^T, K^H with prescribed lower faces, and that hypothesis is not shown to give them |
| **Q2(a)** | yes for padded κ, for (I) and (II). Not shown for κ of the Leibniz shape the prompt states. Q1 does not need that |
| **Q2(b)** | the initial-model half follows for these decorations, from σ, τ, e and Lemma U4.3. The general lemma for a common extension, and the contravariant form for representing objects, are not shown |
| **Q3** | yes: it is a case of Q1 for (I) and (II) |

The project's own need for the colimit counit is instances (I) and (II) only. The researchers' answer is still useful as an independent check and for the general form.

It does not contradict the round-3 counterexample. Γ stays incoherent, σ and τ are the identity on it, and both sides decorate the same terms.

## 6. Consequences claimed

- **couni's coTr_n premise is derived syntax in two-tier L for every finite Γ: follows,** with coTr_n defined as a decoration. The heads of (II) must exist for every L-head, and r3 §7 writes them only for some. They exist by FULL in 𝒞₂(Q) over the strict cells that θ carries from instance (I). This should be stated.
- **B23's L reading for every Γ: does not follow.** The odd dual handles Tr_n. The other side, Cone((Dⁿ)° ⊗ Γ; c)[π], has not been shown to be a decoration in L, nor to have the matching strict model over 𝔉. That is open even for pasting Γ (`theorem-hss-2026-12-22.md` §5).

## 7. Open items

| Item | Owner |
|---|---|
| Reading of §§2 and 4 by someone other than their writer, then folding them into the sketch as one proof | "Take over orphaned invertibility and colimit items" |
| Heads of instance (II) for every L-head, by FULL and θ | same |
| B23 in L | same |
| Q1 for general systems, Q2(b) in general | with researchers |
| Agda (standard 9): the finite part that can be encoded is the smallest instance, σ(N₁f) with its cylinder, and one with a mixed pad | same thread |
