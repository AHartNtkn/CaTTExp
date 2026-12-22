From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Syntax Pasting GrayMarks Subst DesArity.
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

Definition composition_context n : Ctx K :=
  extend (extend (disk (S n)) (disk_ty n))
    (arr (disk_ty n) (var (S (n + n))) (var (3 + (n + n)))).

Definition composition n bd f g alpha h beta : Tm K :=
  coh (composition_context n) (arr (disk_ty n) (var (n + n)) (var (3 + (n + n))))
    (sub_extend (sub_extend (sub_extend (sub_extend (sub_extend bd f) g) alpha) h) beta).

Definition identity n bd f : Tm K :=
  coh (disk n) (arr (disk_ty n) (var (n + n)) (var (n + n))) (sub_extend bd f).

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

Lemma composition_pasting n : pasting (composition_context n).
Proof.
  pose proof (psd _ _ (disk_ty n) (n + n) (S (n + n))
    (disk_dangling (K:=K) (S n))) as target.
  change (dangling (disk (K:=K) (S n)) (S (n + n)) (disk_ty n)) in target.
  pose proof (pse _ _ _ target) as added.
  rewrite disk_len in added.
  replace (S (S n + S n)) with (3 + (n + n)) in added by lia.
  cbn [len] in added.
  change (dangling (composition_context n) (4 + (n + n))
    (arr (disk_ty n) (var (S (n + n))) (var (3 + (n + n))))) in added.
  pose proof (psd _ _ _ _ _ added) as descend.
  clear -descend.
  assert (finish : forall (D : Ctx K) k i, dangling D i (disk_ty k) -> pasting D).
  { intros D k. induction k as [|k IH]; intros i d; [exact (ps D i d)|].
    exact (IH (S (k + k)) (psd D i (disk_ty k) _ _ d)). }
  exact (finish (composition_context n) n _ descend).
Qed.

End Interfaces.
