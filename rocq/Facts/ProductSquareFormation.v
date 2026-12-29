(* Typing of the multimap used to form the product square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowIntervalFormation DoubleWhiskFormation Presupposition ResidualFormation.
Import ListNotations.

Theorem product_square_multimap_typed Σ Γ A B X m :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ m (maps [A; B] X)) ->
  let evA := gen (res_sg false I_ A) 1 in
  let evB := gen (res_sg true I_ B) 1 in
  let mm := whisk [Some ([resid false I_ A; I_], evA); Some ([I_; resid true I_ B], evB)] None
    (map_cel [A; B] X m) in
  derivable Σ (j_tm Γ (term mm) (ty_of (hom_of mm))).
Proof.
  intros checked A_typed B_typed X_typed m_typed. cbn zeta.
  pose proof (term_context Σ Γ A star A_typed) as Γ_formed.
  destruct (free_arrow_typed Σ Γ Γ_formed) as (I_typed & _).
  apply double_binary_whisk_typed; try assumption.
  - now apply residual_object_typed.
  - now apply residual_object_typed.
  - exact (residual_generator_typed Σ Γ false I_ A checked I_typed A_typed).
  - exact (residual_generator_typed Σ Γ true I_ B checked I_typed B_typed).
Qed.
