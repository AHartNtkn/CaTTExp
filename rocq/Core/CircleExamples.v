(* Descent at the circle, in the kernel's table (Core/Kernel.v, with no definitions).

   S¹ is the pseudo pushout ⊤ ⊔_{⊤ ⊔ ⊤} ⊤: two points, and a cell of type ≡ between them for
   each point of ⊤ ⊔ ⊤. A family on it is glued from a fibration F over ⊤, used for both
   points, and an invertible map h over ⊤ ⊔ ⊤ between the two restrictions of F, that is, an
   equivalence of the fibre with itself for each of the two cells. Every symbol of the rule at
   ≡ applies there ([circle_part]), so the glued object is a fibration over S¹ and its
   restrictions to the points are F.

   Not here: the instance with fibre ℤ and the successor, which gives ΩS¹ ≃ ℤ. The signature of
   ℤ is accepted ([Z_accepted]). Missing are the data of a fibration for ℤ → ⊤, which need the
   lift of an invertible cell (Core/InvertibleLift.v) with its inverse, and the map h from the
   two equivalences, by cases on ⊤ ⊔ ⊤ under a base change. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.CellsTyped Core.Contract Core.Side Core.Cells Core.Maps Core.Definitions Core.Brep Core.Structures Core.Telescope Core.FibData Core.Desc Core.DescExamples.
Import ListNotations.
Local Notation v := (@var name).
Definition none : Ctx name := empty.
Definition point : Tm name := at_head n_st s_form false 0 0 (sig_ix (ctx_of [star])) sub_empty.
Definition to_point (W : Tm name) : Tm name := at_head n_st s_lift false 0 0 (sig_ix (ctx_of [star])) (subs [W]).
Definition two_sig : Ctx name := ctx_of [star; star; ob 0 1; ob 0 1].
Definition two : Tm name := at_head n_st s_form true 1 1 (sig_ix two_sig) (subs [point]).
Definition S1 : Tm name := push n_st two point point (to_point two) (to_point two).

Example circle_formed : ck none S1 star = true. Proof. vm_compute. reflexivity. Qed.
Example two_points : ck none (in_l n_st two point point (to_point two) (to_point two)) (hom point S1) = true /\ ck none (in_r n_st two point point (to_point two) (to_point two)) (hom point S1) = true.
Proof. vm_compute. split; reflexivity. Qed.

(* F : Fib(⊤) (0–7), then h : j*E → k*E, h over ⊤ ⊔ ⊤, and an inverse of h *)
Definition fibre : Ctx name := instantiate empty 1 (subs [point]) (fib n_st n_cell).
Definition ends : list (Tm name) := [two; point; point; to_point two; to_point two] ++ map v (seq 0 8) ++ map v (seq 0 8).
Definition circle_ctx : Ctx name := instantiate fibre 21 (subs ends) (g_ctx (G t_eqv)).
Definition circle_args : Sub name := subs (ends ++ map v (seq 8 4)).
Definition circle_symbol i := former (n_desc (mk_desc t_eqv i)) d_nil circle_args.
Definition circle_type i := match glued_type n_st n_cell n_desc t_eqv i with Some A => subst_ty A circle_args | None => star end.
Example circle_ctx_ok : closed_ok circle_ctx = true. Proof. vm_compute. reflexivity. Qed.
(* The given data are an instance of the arity *)
Theorem circle_data : ok_sub name T circle_ctx circle_args (g_ctx (G t_eqv)).
Proof.
  assert (e : ck circle_ctx (circle_symbol 6) (circle_type 6) = true) by (vm_compute; reflexivity).
  apply ck_sound in e as [_ d]. unfold circle_symbol in d. inversion d; subst. cbn [term_rows Kernel.bare_kernel Kernel.kernel Kernel.kernel_rows] in *.
  match goal with h : desc_rows _ _ _ _ _ = Some ?r |- _ => unfold desc_rows in h; cbn [d_glue d_part] in h; destruct (glued_type _ _ _ t_eqv 6); [|discriminate]; injection h as <- end. assumption.
Qed.
Theorem circle_part i A : glued_type n_st n_cell n_desc t_eqv i = Some A -> ok_tm name T circle_ctx (circle_symbol i) (circle_type i).
Proof. intros e. unfold circle_type. rewrite e. exact (part_at circle_ctx t_eqv i A circle_args e circle_data). Qed.
(* The glued family is over S¹ *)
Example over_circle : ck circle_ctx (subst_tm (g_map (G t_eqv)) circle_args) (hom (subst_tm (g_total (G t_eqv)) circle_args) S1) = true.
Proof. vm_compute. reflexivity. Qed.
(* ℤ over a parameter: a point and a map s with a left and a right inverse *)
Definition Z_sig : Ctx name := ctx_of [star; star; ob 0 1; ob 1 1; ob 1 1; ob 1 1;
  eqv (ob 1 1) (comp (v 1) (v 1) (v 4) (v 1) (v 3)) (unit_ star (v 1)); eqv (ob 1 1) (comp (v 1) (v 1) (v 3) (v 1) (v 5)) (unit_ star (v 1))].
Example Z_accepted : closed_ok Z_sig = true /\ signature n_st Kernel.bare_same true 1 Z_sig = true.
Proof. vm_compute. split; reflexivity. Qed.
Print Assumptions circle_part.
