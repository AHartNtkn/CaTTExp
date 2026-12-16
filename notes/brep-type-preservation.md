# S52(b4): type preservation of the INIT → BREP translation

Owner: thread "Encode BREP β on cells and telescopes". Status (2026-12-16): step 1 is proved in Agda for μ, η, rec, rec_y and uni at map-only telescopes (`Binder/BrepInitSubst`). For uni_y it is reduced to a scoping fact (`Binder/BrepUniYTrSubst`). Step 2 is done for μ, rec, and η at an X-free source that is a parameter or a constant (`Binder/BrepInitTP`, below), and for η at a sort source when Γ and Δ are binder-free (`Binder/BrepInitTPLam`, below); η at other X-free sources (e.g. coherence types), rec_y, uni and uni_y are open.

## Statement

Let `tr` be `CaTTExp.Binder.BrepInit`'s translation, with uni_y's image taken from `BrepUniYTr` and BREP's formers extended by `BrepCoh`.

**Theorem (TP).** Let Δ be a positive map-only telescope: sorts X_k, and operations o : S → X_k where S is a sort or is free of Δ. Suppose Γ ⊢_INIT t : A, where the judgment uses cattSide and the variable mark judgment, and Γ, t, A mention INIT's formers only over such telescopes. Then tr Γ ⊢_BREP+BrepCoh tr t : tr A.

TP is the general form of what the compiled runs check today on examples: ℕ, the even/odd naturals and a parameter source for μ, η, rec, rec_y and uni, and every operation of ℕ and even/odd (closed telescopes) plus every operation of two telescopes with parameters for uni_y (`BrepUniYRun`). TP's uni_y case at a Δ with parameters is thus checked on examples only, and its step 1 is open (below). A proof of TP replaces those examples for the map-only fragment.

## Proof plan

The proof is by induction on the INIT derivation.

1. **Structural rules** (variables, constants, coherences, contexts, substitutions). These need three facts:
   - tr commutes with substitution and with opening: tr(A[σ]) = (tr A)[tr σ], and tr(opTy n ts A) = opTy n (tr ts) (tr A). This is a syntactic induction.
   - tr fixes binder-free syntax, so cattSide and checkPs hold of tr Δ, tr A exactly when they hold of Δ, A. INIT's side condition already rejects binders in coherence types, as `CohHeadFree` shows.
   - Marks are preserved. Under varMark, tr fixes variables.
   - The first fact is not purely structural. tr sends a binder occurrence to trB b y (tr Δ) (tr ts), which computes its image from Δ and ts (`j1Cell`, `j2`, `genOp`). So tr commutes with substitution only if every image construction commutes with substituting the parameters: trB b y (Δ[σ]) (ts[σ]) = (trB b y Δ ts)[σ]. This is the translation's analogue of BinderLaws' args-stable, and it is the first lemma to prove (2026-12-16 refinement). For map-only Δ it is a finite set of constructions (allX, genOp, legX, β at a map body, j2, uY), each built from Δ's entries by opening and Cyl, which commute with σ by `CylLaws`.
2. **The binder rule**, one lemma per former. Each lemma is stated in the argument context: assume Γ ⊢ tr ts : tr(bargs b y Δ). Then Γ ⊢ trB b y (tr Δ) (tr ts) : tr(bres b y Δ opened at ts).
   - μ ↦ ∀Δ.X_k: Brep's ∀ rule, plus positivity of tr Δ.
   - η ↦ Λ(S(π) ; o): Brep's Λ rule. For map-only Δ the body is π_j ; o (S a sort) or o (S free of Δ).
   - rec ↦ π_σ: Brep's π rule.
   - rec_y ↦ β_σ on the operation body: Brep's β rule. The remaining syntactic lemma is that β's cylinder type at a map body equals the translation of INIT's rec_y type. Both come from `Binder/Cyl` at dimension 1, so the lemma reduces to tr commuting with Cyl (as in `CylLaws`).
   - uni ↦ a fixed composite of unitors, e, e⁻, cone and cone⁻. Its shape does not depend on Δ beyond k. The coherences have fixed pasting contexts, so their checks are closed computations (refl), and the substitution entries are typed by the hypotheses.
   - uni_y ↦ `BrepUniYGen`'s six squares, in two shapes (sort source, Δ-free source). This is the same argument as for uni.
3. **Substitution.** `BrepUniYTr` builds the cell once in the generic argument context and substitutes it. Typing that substitution needs substitution admissibility for BrepCoh, which needs BinderLaws for BrepCoh's interface: S52(b1′), owned by the thread "Encode BREP at general diagrams and its inverse laws". To avoid the dependency, build uni_y directly at the arguments (the lemma in step 2 is then stated at arbitrary ts). Otherwise TP is conditional on (b1′).

## Agda plan

The work goes into `Binder/BrepInitTP.agda`. The proofs construct typing derivations (`TypingWith`) directly, not by running the checker, so that Δ can stay abstract. Order: step 1, then μ, η, rec, then rec_y, then uni, then uni_y. Each lemma's statement is checked against the compiled examples before its proof starts.

## Step 2: status

`Binder/BrepInitTP` (over BrepCoh's signature `cohSig b shape`, any base, cone shape, coh side condition and mark judgment; no postulates) builds typing derivations of `TypingWith`:

- **μ** (`allX-wf`): Γ ⊢ ∀Δ.X_k : ⋆, from: Δ scoped in Γ and locally closed, Γ ⧺ openTel Δ well-formed, the cone shape valid at pt, Δ positive, k a sort of Δ with entry type ⋆. With `allX-side`, `allX-args`, `allX-res`: ∀'s side condition holds, it takes no arguments, and its type is ⋆.
- **rec** (`legX-wf`): Γ ⊢ π_σ : (cell 0 of the cone over pt at (X_k, ∀Δ.X_k))[σ], from the same facts, the shape having a cell, and Γ ⊢ σ : Δ as arguments. At `coneShape` (`Binder/BrepInitTPCone`) the shape facts hold by computation and cell 0 at (X, L) is L → X (`cell0`), which at σ computes to ∀Δ.X_k → σ_k (checked by refl at an example by the reviewer, not stated in the repo for every Δ).
- `AtBrepInit`: the terms are BrepInit's own `allX` and `legX`, by definition.
- **η at a parameter source** (`lamOpC-wf`): for y : C → X_k with C a variable c of Γ of type ⋆ (e.g. ℕ's z with ⊤ a parameter; a constant source is `lamOpK-wf`, below), Γ ⊢ Λo : (C → ∀Δ.X_k) (as `opTy 0 ⟨⟩` of it, the bnd rule's form), from the μ facts plus: the cone shape has exactly one cell, k < y, entry y of Δ is C → X_k. No weakening is needed, since W = C and the body o are variables. `AtBrepInitLam.lamOp≡`: this is BrepInit's `lamOp Δ y` whenever `opShape Δ y = (k, C)` and y's entry type is C → X_k.
- **η at a constant source** (`lamOpK-wf`): the same for C = cst κ with `Valid κ`, `ty κ = ⋆` and κ ==K κ (a constant is typed in every context, so again no weakening); `lamOpK≡` ties it to `lamOp`.
- `Binder/BrepInitTPExamples` applies the lemmas at ℕ = (X, z : ⊤ → X, s : X → X) at coneShape with the certified checker's side condition and marks: ∀ℕ.X : ⋆ and Λz : ⊤ → ∀ℕ.X, with the opened telescope's well-formedness from the checker, and Λz is BrepInit's `lamOp` at z.

The hypotheses are BREP-side facts about tr Δ. Getting them from INIT's premises is the structural part (proof plan step 1, second bullet). **Positivity and sorts are done** (`Binder/BrepInitTPStruct`, 2026-12-16): for a binder-free map-only INIT telescope Δ (no `bnd`; every entry ⋆ or a map), `positive-tr : positive (tr Δ) ≡ positive Δ`, with `sorts-tr`, `srt-tr`, `lookup-tr`, `len-tr`, `marksAt-tr` and INIT's based-telescope check (`basedOK-tr`, through its Info record). Map-only is used only for the companion-shape field, which matches a literal pasting context. **Context formation is done on the binder-free fragment** (`Binder/BrepInitTPBF`, 2026-12-16): for INIT over a base β (`initSig β`, plain CaTT side condition `cattSide`, marks by rule MARK) and BREP with BrepCoh over β's constants with translated types, `TP.tr-ctx`, `tr-ty`, `tr-tm`, `tr-sub` send a derivation of a context, type, term or substitution to a derivation of its translation, provided the syntax, its ambient context (and a substitution's target context) contain no binder occurrence, and every constant's type is binder-free. The pieces: tr commutes with substitution, scoping, free variables, boundaries, `toPure` (so ⊢ps), the head-free check and `varMark`. `Open.open-wf` (with `openTel-tr`, `⧺-tr`): INIT's opened-telescope premise (Γ ⧺ openTel Δ ⊢) gives the BREP one for tr Γ and tr Δ, for binder-free Γ and Δ; this is the opened-telescope hypothesis of BrepInitTP's lemmas when those are taken at side `cattSide`, marks `varMark` and base `cbase`. Terms containing binder occurrences are the per-former lemmas (step 2) plus their assembly into the full induction, which is open. η at a sort source and the remaining formers need typing inside the opened telescope (W = ∀Δ.X_j and the body π_j ; o live in Γ ⧺ openTel Δ), which needs weakening for BrepCoh's signature, i.e. BinderLaws for BrepCoh (S52(b1′), owned by the thread "Encode BREP at general diagrams and its inverse laws"). Plan: state those lemmas over a BinderLaws hypothesis, so TP is conditional on (b1′) exactly where weakening is used. Alternative route for binder-free telescopes (2026-12-16): weaken on the INIT side instead, where BinderLaws are proved (`Binder/InitLaws`), and transfer the weakened INIT derivation with `BrepInitTPBF.Open.open-wf`/`tr-ctx`. That covers the reopened telescope needed for W = ∀Δ.X_j in η at a sort source without (b1′); the body π_j ; o additionally needs typing of the Cyl whisker coherence `lwT 0 0` (a closed pasting context, so its ⊢ps, context and type derivations are closed computations, and its side condition holds by computation at `cattSide`).

**η at a sort source is done for binder-free Γ and Δ** (`Binder/BrepInitTPLam`, 2026-12-16), without (b1′). For y : X_j → X_k, `lamOpS-wf` gives Γ ⊢ Λ(π_j ; y) : ∀Δ.X_j → ∀Δ.X_k (as `opTy 0 ⟨⟩` of it), and `AtBrepInitLamS.lamOpS≡` says this is BrepInit's `lamOp Δ y`. The pieces:

- `Binder/BrepInitTPLw.lw0-wf`: the whisker coherence `lwT 0 0` (h ; c : x → b for h : x → a, c : a → b) is typed in any context, for any signature whose side condition accepts pure CaTT's (`SidePure`); its pasting context, context and type are CaTTExp.Derived's pure derivations, embedded.
- `Binder/BrepInitTPRen`: renaming of derivations of binder-free syntax into any context (binders allowed in the target), for any signature, side condition and mark judgment, with no BinderLaws (Rename needs them only at a binder occurrence). Its application `reopen`: if Γ ⧺ openTel Δ is well formed with Γ, Δ binder-free, then Δ re-opened after any well-formed extension Γ ⧺ Ξ is well formed. This is the opened-telescope premise of W = ∀Δ.X_j and of π_j inside Λ's own telescope, whose last entries contain binder terms (so the INIT-side route of the previous paragraph does not reach them). `open-args`: the opened variables are arguments for Δ. `varMark-ren`, `varMark-self`: varMark satisfies the two mark hypotheses.
- `lamS-side`, `lamS-args`, `lamS-res`: Λ's side condition, empty arguments and result type at this telescope.

Hypotheses of `lamOpS-wf` beyond `lamOpC-wf`'s: Γ and Δ binder-free; j, k < y and j a sort of Δ; Δ ==Ctx Δ (reflexivity of the syntactic equality at Δ, which the side condition runs on the tags; it holds whenever the constants' equality is reflexive); constants have closed types; cattSide-like side condition (`SidePure`); the mark facts above; the cone shape's cell 0 is L → X (true at `coneShape`). All are discharged at ℕ's s : X → X in `BrepInitTPExamples` (`ηs`, `lamOp-s`). Not covered: Γ or Δ containing binder terms (needs (b1′) or a renaming lemma for binder terms), and the assembly into the full induction.

## Beyond map-only

Cell entries need J1 at every dimension. Today J1 is built at 2-cells (any boundaries) and at 3-cells over corrected 2-cells. A general J1 at every dimension needs the squares-of-squares recursion (S52(b3), open). uni_y at cell entries waits on (C2) at cell entries (b5′).

## Step 1: status

`Binder/BrepInitSubst` is generic over BrepInit's parameters and has no postulates. For a locally closed σ and a map-only Δ (`MapOnly`: every entry is a sort or an operation into a sort) it proves:

- **The binder images commute with σ.** `allX-[]`, `legX-[]`, `lamOp-[]`, `j1Cell-[]` (rec_y at an operation), `genOp-[]` (η at an operation, the only place η's image is reached) and `j2-[]`, together with their building blocks: whiskers, sorts, lookup, opShape, bodies, the generic model, J1's components, and e and e⁻.
- **Two equalities at operations.** `genOp-map`: the generic model's component at an operation is Λ of its body, with no correction. `j1Cell-map`: J1 at an operation is β on its body.

`Binder/BrepUniYTrSubst` covers uni_y. Its image is G[ts] for a generic cell G built from Δ alone. So at a closed Δ the image commutes with σ by `closed-tel` and `inst-[]`, provided G is scoped in its argument context. A Δ with parameters uses `uniYBp Γp` (see the finding, now fixed); there σ also substitutes into Γp and Δ, so the generic cell itself changes, and step 1 for that case is open. Two things are not proved at closed Δ:

- **That scoping fact.** It is a property of BrepUniYGen's construction.
- **The statement at BrepUniYTr's own G.** Naming G in a statement makes Agda's conversion check unfold it and exhaust 9 GB.

**Finding (2026-12-16).** uni_y's generic context is ΓB Δ = openTel 0 (Δ ⧺ …). It has no room for parameters of Δ: a free variable of Δ, such as a parameter source C, would be read as an entry of ΓB. So BrepUniYTr's image is only meant for closed telescopes. The checked examples (ℕ, even/odd) are closed. A Δ with parameters needs the parameters prefixed to ΓB, with the substitution extended by them. This is S52(b4)(i).

**Fixed (2026-12-16).** `BrepUniYTr.ΓBp Γp Δ = Γp ⧺ openTel (len Γp) (Δ ⧺ …)` puts the ambient context Γp (Δ's parameters) first, and `uniYBp Γp y Δ ts` instantiates the generic cell at `fresh 0 (len Γp) ++ₛ ts` (identity on the parameters). The translation at a context with parameters is `BrepUniYTr.In Γp`. `BrepUniYGen` reads the parameter count pΓ = len Γ − 3m off its context and offsets every reference to the arguments by pΓ (the model σ at pΓ + k, h at pΓ + m + k, h′ at pΓ + 2m + k; closing a body sends var (pΓ + j) to bvar d j and keeps var i for i < pΓ). The precondition is that every uni_y occurrence sits in a context starting with exactly Γp and that Δ's free variables are Γp's; `In Γp` fixes Γp for the whole term. So this is fixed in the construction and checked on examples, not proved. Checked by the compiled run `BrepUniYRun` at two telescopes: Γp = (C : ⋆), Δ = (X : ⋆, a : C → X, s : X → X), and Γp = (D : ⋆, C : ⋆), Δ = (X : ⋆, Y : ⋆, a : C → X, f : X → Y) (two parameters, the used one not the first, an operation between distinct sorts). For every operation the contexts agree and the translated INIT term has exactly the translated INIT type, with the closed cases unchanged. What stays open is step 1 (commuting with σ) at a Δ with parameters, since σ then acts on Γp and Δ themselves; it is part of (b4) step 1, owned here.
