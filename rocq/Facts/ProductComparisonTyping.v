(* The canonical map from the tensor to the cartesian product. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CommaObjectFormation
  ProductProjectionTyping TensorFormation.
Import ListNotations.

Theorem can_typed Σ Γ A B :
  definitions_ok Σ -> derivable Σ (j_tm Γ A star) -> derivable Σ (j_tm Γ B star) ->
  derivable Σ (j_tm Γ (can A B) (maps [tensor A B] (times A B))).
Proof.
  intros registry A_typed B_typed. unfold can.
  apply pairing_typed; try assumption.
  - now apply tensor_typed.
  - apply tensor_lift_typed; try assumption. now apply proj1_typed.
  - apply tensor_lift_typed; try assumption. now apply proj2_typed.
Qed.
