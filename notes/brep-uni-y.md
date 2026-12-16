# uni_y over BREP: the construction (S52 (b3), B.1 step 5)

Working note of the thread "Encode BREP β on cells and telescopes". It
fixes the 3-cell that translates INIT's uni_y at an operation
o : X_i → X_k of a map-only telescope Δ (and o : S → X_k with S free of
Δ), and lists every BREP / BrepCoh cell it uses. Status: design, being
encoded (`CaTTExp.Binder.BrepUniY`, planned).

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
