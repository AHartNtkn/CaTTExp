------------------------------------------------------------------------
-- A typed term with its marks, from one shared table (ledger S62(a),
-- step 2c).
--
-- The typing certificate (CaTTExp.Dag.SoundWith at a side condition
-- `side`) and the mark claims (CaTTExp.Dag.MarksTab at a coherence-case
-- predicate cc) are checked over the same table Rt. Their conclusions
-- are about the same term, the unfolding ⟦ n ⟧ of the root id n, so
-- together they give: there is a term of type B in Γ whose kernel mark
-- judgment (CaTTExp.Gray.MarksG ∅ cc) under the marks ms is v.
--
-- At side = SupportG ∅ ccV's sideG and cc = ccV this is the two-tier
-- kernel's typing together with its marks.
------------------------------------------------------------------------
open import CaTTExp.Prelude
open import CaTTExp.Signature
open import CaTTExp.Pure using (∅)

module CaTTExp.Dag.MarksCert
  (side : Signature.Ctx ∅ → Signature.Ty ∅ → Signature.Tm ∅ → Signature.Tm ∅ → Bool)
  (cc : Signature.Ctx ∅ → Signature.Ty ∅ → List (List Nat) → List (List Nat) → Bool)
  where

open Signature ∅
open import CaTTExp.TypingWith ∅ side
open import CaTTExp.Dag.Table
open import CaTTExp.Dag.NatMap
open import CaTTExp.Dag.Run
open import Agda.Builtin.String using (String)
open import CaTTExp.Gray.MarksG ∅ cc using (Marks; IP; judge)
import CaTTExp.Dag.SoundWith side as SW
import CaTTExp.Dag.MarksTab cc as MT

private
  true-T′ : ∀ {b} → b ≡ true → T b
  true-T′ refl = tt

  item0 : itemOf 0 ≡ nothing
  item0 = refl

-- The mark run over the certificate's own table: `is` are the table's
-- items (as for runCertU), `mcs` the mark claims, one code per id.
runMarks : List String → List String → Marks → Ctx → Nat → IP → Bool
runMarks is mcs ms Γ n v = MT.Run.check itemOf item0 (natmap (nums is)) (natmap (nums mcs)) ms Γ n v

certifiedUM : ∀ K (is cs mcs : List String) g n (A : List Nat) Γ B ms v →
              runCertU side K is cs g n A Γ B ≡ true →
              runMarks is mcs ms Γ n v ≡ true →
              Σ Tm (λ w → (Γ ⊢tm w ∶ B) × (judge ms Γ w ≡ v))
certifiedUM K is cs mcs g n A Γ B ms v ok okm =
  fst c , snd c ,
  MT.Run.certifiedM itemOf item0 (natmap (nums is)) (natmap (nums mcs)) ms Γ n v (true-T′ okm)
  where
  c : Σ Tm (λ w → Γ ⊢tm w ∶ B)
  c = SW.Concrete.certOKU-sound K (natmap (nums is)) (claims (nums cs)) g n (fst (rty A)) Γ B (true-T′ ok)
