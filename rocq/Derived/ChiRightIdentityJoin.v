(* Source paths shared by all three fields of the identity comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  PullbackEndpointProjectionPasting PullbackSquarePastingLaws Presupposition SubstitutionJudgment TermFormation UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import ChiRightIdentityGeometry.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.

Section Join.
Context (W T E s u : tm).
Local Abbreviation id := (id_ob W).
Local Definition a := thenm W T E s u.
Local Definition s0 := thenm W W T id s.
Local Definition d := thenm W T E s0 u.
Local Definition alpha := assoc3 W W T E id s u.
Local Definition back := post W T E u s s0 (reverse_map_equality W T s0 s (unit_l W T s)).
Local Definition unit := post W T E u s s (reflT (mapT W T) s).
Definition identity_join_type := join_type W E a a d alpha back unit.
End Join.

Local Definition parameters := [star;star;star;mapT (v 0) (v 1);mapT (v 1) (v 2)].
Local Definition template := lower_ty 5 (identity_join_type (v 0) (v 1) (v 2) (v 3) (v 4)).
Definition identity_join W T E s u := coh (tel_ctx parameters) template [u;s;E;T;W].
Theorem identity_join_typed Sigma Gamma W T E s u :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma s (mapT W T)) -> derivable Sigma (j_tm Gamma u (mapT T E)) ->
  derivable Sigma (j_tm Gamma (identity_join W T E s u) (identity_join_type W T E s u)).
Proof.
  intros W_type T_type E_type s_type u_type.
  set (args := [u;s;E;T;W]).
  assert (shape : template[^args] = identity_join_type W T E s u).
  { lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  rewrite <- shape.
  apply (PullbackSquarePastingLaws.checked_pasting_coherence Sigma Gamma
    (tel_ctx parameters) template args 100 105).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - unfold args, parameters.
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
