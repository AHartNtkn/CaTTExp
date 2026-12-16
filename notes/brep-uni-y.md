# uni_y over BREP: the construction (S52 (b3), B.1 step 5)

Working note of the thread "Encode BREP β on cells and telescopes". It
fixes the 3-cell that translates INIT's uni_y at an operation
o : X_i → X_k of a map-only telescope Δ (and o : S → X_k with S free of
Δ), and lists every BREP / BrepCoh cell it uses. Status: encoded for every
operation of a map-only telescope and wired into the translation
(`CaTTExp.Binder.BrepUniYGen`, `BrepUniYTr`, 2026-12-16; see "Encoding"
below), checked at every operation of ℕ and of the even/odd naturals.

## Setting

Notation: `;` is vertical composition of 2-cells (Cy.rwT 1 0), `f · g`
composition of maps, `o ◃ α` and `α ▹ o` whiskers. L_j = ∀Δ.X_j. Inside
a Λ-body, π_j : L_j → X_j is the leg at the variable model. g is the
generic model (components L_j and o_L = Λ(π_i · o)); πg_j : L_j → L_j
is the leg at g. β_σ := β of o's body π_i · o at the model σ:
o_L · π_σ,k ⇒ π_σ,i · o_σ.

INIT's arguments: a model σ, model morphisms h, h′ : g → σ (components
h_j, and h_o : o_L · h_k ⇒ h_i · o_σ). J2 at sort j (BrepInit `j2`):

    u_j : h_j ⇒ id·h_j ⇒ πg_j·h_j ⇒ π_σ,j ⇒ πg_j·h′_j ⇒ id·h′_j ⇒ h′_j
          (lu)     (e_j ▹ h)  (cone_h)  (cone⁻_h′)  (e⁻_j ▹ h′)  (ru)

with e_j : id ⇒ πg_j = η⁻_id ; Λ(ru) ; Λ(cone⁻ along π_X) ; η_πg (step 3)
and e⁻_j its companion built from η⁻_πg, Λ(cone), Λ(lu), η_id.

INIT's uni_y type is the cylinder of h_o along the modification u
(`uniYTy`): h_o ; K_b ⇛ K_a ; h′_o, with K_b : h_i·o_σ ⇒ h′_i·o_σ and
K_a : o_L·h_k ⇒ o_L·h′_k the K₁ cylinders of the two composites. Up to
one coherence at each end (K₁'s forms against u_i ▹ o_σ and o_L ◃ u_k),
the goal is

    M : h_o ; (u_i ▹ o_σ) ⇛ (o_L ◃ u_k) ; h′_o.

## The ladder

The six steps m₀ = h, m₁ = id·h, m₂ = πg·h, m₃ = π_σ, m₄ = πg·h′,
m₅ = id·h′, m₆ = h′ are model morphisms g → σ with structure cells
str(m) : o_L · m_k ⇒ m_i · o_σ: str(m₀) = h_o, str(m₆) = h′_o,
str(m₃) = β_σ, str(πg·h) = coneY's P(h) (BrepCoh `coneYTy`), and the
unit steps conjugate h_o by unitors. M is the paste (Paste3 steps in the
hom L_i → σ_k) of six squares

    S_j : str(m_{j-1}) ; (u_j,i ▹ o_σ) ⇛ (o_L ◃ u_j,k) ; str(m_j).

* S₁, S₆: coherences (unitor cancellation, whiskered into the chain).
* S₃: coneY_o along h, backward (BrepCoh `cell pConeY bwd pt`).
* S₄: the square of cone⁻ along h′, the mate of coneY_o along h′: it
  uses coneY, the cone rule's laws, and their (DES) inverses (units
  id ⇛ cone ; cone⁻).
* S₂ = E_o ▹ h, S₅ = E⁻_o ▹ h′, with interchange coherences against h_o,
  where E_o is the square making e a model-morphism cell id ⇒ πg:

      E_o : (o_L ◃ e_k) ; β_g  ⇛  U ; (e_i ▹ o_L).

## E_o (π-gen is a model-morphism cell)

Transfer through η. For 2-cells A, B : f ⇒ f′ between maps into L_k and
a 3-cell Φ : A ▹ π_k ⇛ B ▹ π_k in the body,

    A ⇛ η⁻_f ; η_f ; A                (inverse of η's law lawL, DES)
      ⇛ η⁻_f ; Λ(A ▹ π) ; η_f′        (η on the 2-cell A, backward)
      ⇛ η⁻_f ; Λ(B ▹ π) ; η_f′        (Λ on the 3-cell Φ)
      ⇛ η⁻_f ; η_f ; B ⇛ B            (η on the 2-cell B; lawL)

with associators. Body level, with A = (o_L ◃ e_k) ; β_g and
B = U ; (e_i ▹ o_L):

* e_j ▹ π_j ≅ ru ; cone⁻_j(π_X): tri and its mate (η_f ▹ π ⇛ β_{f·π}),
  β on the 2-cells Λ(ru), Λ(cone⁻) and β's laws.
* (e_i ▹ o_L) ▹ π_k against J1_o = β_o at the variable model
  (o_L · π_k ⇒ π_i · o): interchange coherence.
* The remaining square is the mate of coneY_o along the morphism π_X
  (g → variable model, components π_j and J1_o) for cone⁻, as in S₄.

E⁻_o is the same with e⁻ (coneY itself in place of its mate).

## Cells used

BREP: Λ on maps and on 2- and 3-cells, β on maps and 2-cells, η on maps
and on 2-cells (added for this), the cone rule. BrepCoh: tri, coneY_o
(fwd and bwd), the laws of β, η, cone, and (DES) inverses of laws
(BrepCoh's `dz`, checked under HeadMark at cohInv?). natW and N1–N3 are
not needed on this route.

## Encoding (2026-12-16)

`CaTTExp.Binder.BrepUniYGen` (parameters: the BREP telescope Δ, the
entry y, the context Γ of uni_y's arguments, and a memo, below) builds
the cell at an operation y. In the code y : X_j → X_i (source sort j,
target sort i; the note above writes o : X_i → X_k). The chain lives in
the hom W → X_i, W = L_j, and the squares S1–S6 pair step m of J2 at
sort j, whiskered by y, with step m at sort i, whiskered by o_L; E_o and
E⁻_o are transfers through η at maps L_j → L_i, with Φ in the hom
L_j → X_i of the body (F1 at j whiskered by y, F1 at i whiskered by
o_L, coneY along π_X at y).

At an operation y : C → X_i from an X-free source C (e.g. ℕ's z) INIT's
type is h_y ⇛ K_a ∗ h′_y (no cylinder at C), and the same plan runs at
sort i only, in the hom C → X_i (`uniYCB`): S1 as before; S2 from
E_o : (o_L ◃ e_i) ∙ β_G ⇛ U ∙ ru; S3 coneY backwards and S4 its mate
(coneY has three leaves here: asR, β_σ ▹ h, h_y); S5 from
E⁻_o : β_G ⇛ ((o_L ◃ e⁻_i) ∙ U) ∙ ru; no S6. Both transfers are through
η at maps C → L_i, their body cells framed by J1 ∙ J1⁻ (β's law and its
(DES) unit) so that coneY along π_X applies.

`CaTTExp.Binder.BrepUniYTr` is the full translation: BrepInit's
translation now takes the image of uni_y as a parameter
(`Translation`; BrepInit's own instance leaves it `junk`), and here it
is the cell built once in the generic context `ΓB Δ` (INIT's
`args uniY` as BREP telescopes: `morPreB`, INIT's `morTel` with the
generic model ηL for INIT's η) and substituted at the actual arguments.
The memo (`BrepUniYMemo`) holds the boundaries read off inferred types
(coneY's composites, the cone laws, the end conversions), computed once
by `BrepUniYGen.memo` and passed back in, since the compiled code does
not share them otherwise; it only feeds the chain bookkeeping, and the
cell is checked as a whole.

`CaTTExp.Binder.BrepUniYExamples` with the compiled runner
`tools/agda-run/BrepUniYRun.agda` checks, at ℕ's z and s and at the
even/odd naturals' z : ⊤ → E, s : E → O, t : O → E, with the certified
checker under the head mark judgment at `cohInv?`: ΓB is exactly the
translation of INIT's argument context; the cell types at its recorded
type; the translation of INIT's uni_y term types at exactly the
translation of INIT's uni_y type; the end conversion(s) type; every
coherence in the cell has a head-free context and type (heads only in
substitutions, ledger S67) and none is `junk`; and the parts (E_o,
E⁻_o with their reverses, S2, S5). All 48 checks pass.

Telescopes with parameters (S52 (b4)(i), 2026-12-16): the generic
context is `ΓBp Γp Δ`, the ambient context Γp (Δ's parameters) followed
by the opened arguments, and the cell is instantiated at
`fresh 0 (len Γp) ++ₛ ts`; the translation there is `In Γp`.
`BrepUniYGen` reads the parameter count off Γ and offsets the argument
variables by it. Precondition: each uni_y occurrence's context starts
with exactly Γp. Checked (contexts up to entry marks, the INIT type
exactly, head-free coherences, plus the diagnostics of the closed
cases and a few more) at Γp = (C : ⋆), Δ = (X, a : C → X, s : X → X)
and at Γp = (D : ⋆, C : ⋆), Δ = (X, Y, a : C → X, f : X → Y), at
every operation.

Differences from the plan above, all forced by CaTT's pasting
discipline (a coherence's variables must have variable boundaries):

* The end conversions are single coherences over the lifted pasting
  contexts (x, y, f⁻, f⁺, f↑, z, k), with K₁'s filler taken
  generically (`fillK`), since K_b = K₁(Q, B, Y)[γ↑] exactly.
* Every 3-cell is a chain of rewrites in one hom (Paste3): reshape,
  whisker a given 3-cell into place, reshape. Coherences that would
  mix e (source id) with unitors are split, so that e only meets
  unitors through cells whose boundaries are atoms: (e ▹ h) ▹ s is
  first re-associated to e ▹ (h;s), unitor naturality moves lu past
  h_o, the interchange of e with h_o is a coherence with h_o's
  boundaries as atoms, then E_o ▹ h is applied.
* str_j are chosen as: str₁ = (o_L ◃ ru) ∙ h_o ∙ (lu ▹ s), str₂ and
  str₄ coneY's paste at h and h′, str₃ = β_σ, str₅ as str₁ at h′.
* Φ (body level) is reached from both sides to a common normal form
  after appending T = a ∙ (πg ◃ J1) (for E⁻_o: prepending a and
  appending a ∙ (id ◃ J1)), and T is cancelled with β's laws at J1 and
  their (DES) units. Reversed paths are built step by step (the head
  mark judgment marks only BrepCoh's heads inv, so a composite has no
  (DES) inverse).
