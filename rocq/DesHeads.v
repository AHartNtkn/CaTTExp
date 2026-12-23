From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax Pasting GrayMarks Subst.
From CaTTExp Require Export DesArity.
(* composition_context, composition, identity and composition_pasting are in
   DesArity.v, which reads no marks. It is exported, so users of this file see
   them as before. *)
Import ListNotations.

Inductive des_kind := left_inverse | right_inverse | left_cancel | right_cancel.

Record des_name := { des_operation : des_kind; des_dimension : nat }.

Definition kind_code k :=
  match k with left_inverse => 0 | right_inverse => 1 | left_cancel => 2 | right_cancel => 3 end.

Definition des_eqb p q :=
  Nat.eqb (kind_code (des_operation p)) (kind_code (des_operation q)) &&
  Nat.eqb (des_dimension p) (des_dimension q).

Lemma des_eqb_sound p q : des_eqb p q = true -> p = q.
Proof.
  destruct p as [p n], q as [q m]; unfold des_eqb; simpl.
  rewrite andb_true_iff, !Nat.eqb_eq.
  destruct p, q; intros [kind dims]; try discriminate; congruence.
Qed.

Definition des_eqb_refl p : des_eqb p p = true.
Proof. unfold des_eqb. now rewrite !Nat.eqb_refl. Qed.

(* The arities and types of (DES), over any set of names that contains them. *)
Section Interfaces.
Context {K : Type} (des : des_name -> K).

Definition des_arity (p : des_name) : Ctx K := disk (S (des_dimension p)).
Definition des_top p := 2 + (des_dimension p + des_dimension p).
Definition des_parameters p : marks := [(des_top p, inv)].

Definition apply_des (name : des_name) (args : Sub K) : Tm K := former (des name) d_nil args.

Definition des_result (p : des_name) : Ty K :=
  let n := des_dimension p in
  let bd := id_sub_n K (n + n) in
  let all_args := id_sub_n K (3 + (n + n)) in
  let f := var (n + n) in
  let g := var (S (n + n)) in
  let alpha := var (des_top p) in
  match des_operation p with
  | left_inverse | right_inverse => inverse_result n
  | left_cancel =>
      let inverse := apply_des (Build_des_name left_inverse n) all_args in
      arr (arr (disk_ty n) g g) (composition n bd g f inverse g alpha) (identity n bd g)
  | right_cancel =>
      let inverse := apply_des (Build_des_name right_inverse n) all_args in
      arr (arr (disk_ty n) f f) (composition n bd f g alpha f inverse) (identity n bd f)
  end.

Definition des_verdict p :=
  {| jinv := true;
     jps := match des_operation p with
       | left_cancel | right_cancel => true
       | _ => Nat.ltb 0 (des_dimension p)
       end |}.

End Interfaces.
