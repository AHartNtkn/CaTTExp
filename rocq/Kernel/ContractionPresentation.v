(* Def 9. The order of the surviving declarations in a contraction. *)
From CaTTExp.Kernel Require Import Coherence.

(* A named declaration can use only names from its suffix. Its type is
   unchanged under any two substitutions that coincide on that suffix. *)
Fixpoint contraction_presentation_order D st names : Prop :=
  match names with
  | [] => True
  | x :: suffix =>
      (forall f g, (forall i, In i suffix -> f i = g i) ->
        sub_ty f (now D st x) = sub_ty g (now D st x)) /\
      contraction_presentation_order D st suffix
  end.
