(* The raw head of unary binary composition. The order of the generic
   objects in thenm is middle, output, input. Its two generic arrows
   are the two sides of UnaryChainSpine. *)
From CaTTExp.Kernel Require Import Named Coherence.
From CaTTExp.Facts Require Import CoherenceSound.
Import ListNotations.

Definition unary_composition_head_context : list ty :=
  [star; star; star; maps [var 2] (var 0); maps [var 0] (var 1)].

Definition unary_composition_head_result : ty := maps [var 2] (var 1).

Theorem thenm_unary_composition_head X Y Z f g :
  thenm X Y Z f g =
  gencoh unary_composition_head_context unary_composition_head_result [Y; Z; X; f; g].
Proof. reflexivity. Qed.

Theorem unary_composition_side_condition :
  coherent (tel_ctx unary_composition_head_context)
    (lower_ty (length unary_composition_head_context) unary_composition_head_result).
Proof. apply (coherent_b_sound 8). reflexivity. Qed.
