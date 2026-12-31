(* Equality in a final ordinary field induces equality of its carrier lifts. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping LiftCarrierFormation
  MorphismTelescopeFormation RecordedSignatureSyntax RenamingSound RenamingSyntax RuleWidths
  SourceSubstitution Substitution SubstitutionJudgment TermFormation TypedRenaming.
From CaTTExp.Derived Require Import EqualityMapCongruence LastLiftTopBody.
Import ListNotations.
Local Abbreviation v := var.

Definition last_lift_top_change outward g P W A s x y h :=
  map_path_congruence outward g W (gen P 0) A (last_lift_top_body P s) x y h.

Theorem last_lift_top_change_typed Σ Γ later i s D C outward g x y h :
  let es := later ++ [carrier] in let P := Sg Last es in
  let W := nth i s (v 0) in let A := C[^ s] in
  definitions_ok Σ -> operation_entries es -> signature_over Σ Γ Last es ->
  total entry_size later = S i -> sg_ctx es = C :: D ->
  derivable Σ (j_args Γ s D) -> derivable Σ (j_ty Γ A) ->
  side_holds (s_gap Eq g A) ->
  derivable Σ (j_tm Γ x A) -> derivable Σ (j_tm Γ y A) ->
  derivable Σ (j_tm Γ h (equality_path_type outward g A x y)) ->
  derivable Σ (j_tm Γ (last_lift_top_change outward g P W A s x y h)
    (eqm W (gen P 0) (lft P (x :: s) 0) (lft P (y :: s) 0))).
Proof.
  intros es P W A checked fragment signature first display supplied A_formed gap x_typed y_typed h_typed.
  destruct (last_lift_top_body_typed Σ Γ later i s D C x checked fragment signature first display supplied
    A_formed x_typed) as (W_typed & U_typed & body).
  pose proof (map_path_congruence_typed Σ Γ outward g W (gen P 0) A (last_lift_top_body P s) x y h
    checked W_typed U_typed A_formed gap body x_typed y_typed h_typed) as compared.
  now rewrite !last_lift_top_body_at in compared.
Qed.
