From Stdlib Require Import Lists.List.
From CaTTExp Require Import Syntax TypingWith GrayMarks DesHeads DesInterfaces
  Kernel.Rules Kernel.Worlds Kernel.Marks Kernel.Typing Kernel.Brep.
From CaTTExp Require Kernel.Multimap Kernel.Names Kernel.BrepDerived.
Import ListNotations.

(* BREP at a sort beside (DES), in a kernel of their names alone. These are
   the prototype's examples (rocq/Design/HeadExamples.v) on the kernel's
   syntax and judgment. *)
Inductive name := n_des (p : des_name) | n_brep (b : brep_name).

Definition name_eqb a b :=
  match a, b with
  | n_des p, n_des q => des_eqb p q
  | n_brep p, n_brep q => brep_eqb p q
  | _, _ => false
  end.
Lemma name_eqb_sound a b : name_eqb a b = true -> a = b.
Proof.
  destruct a, b; cbn [name_eqb]; try discriminate; intros e; f_equal.
  - now apply des_eqb_sound.
  - now apply brep_eqb_sound.
Qed.

Definition names : Signature :=
  {| constants := name; eqb_const := name_eqb; eqb_const_sound := name_eqb_sound;
     const_ty := fun _ => star; valid := fun _ => Empty_set; valid_dec := fun _ => None |}.

Definition rules (k : name) (ix : Data name) : option (rule name) :=
  match k, ix with
  | n_des p, d_nil => Some (des_rule n_des p)
  | n_brep b, ix => brep_rule n_brep name_eqb b ix
  | _, _ => None
  end.

Definition kit : formers name := {| rule_of := rules; hook := None; evidence := no_evidence |}.
Definition here ms (G : Ctx name) := top names ms (len G).

Definition infer ms G t := infer_kernel names kit 40 (here ms G) G t.
Definition checks ms (G : Ctx name) t A :=
  match infer ms G t with Some B => eqb_ty name name_eqb A B | None => false end.
Definition judge ms G t := kernel_judge names kit (here ms G) G t.
(* A rejection is stated with the sound refutation: a proof that no derivation exists. *)
Definition rejected ms (G : Ctx name) t A := refuted names kit 40 (here ms G) G t A = true.
Lemma rejected_sound ms G t A : rejected ms G t A -> ok_tm names kit (here ms G) G t A -> False.
Proof. apply refuted_sound. intros [p|b]; [apply des_eqb_refl|apply brep_eqb_refl]. Qed.

Definition ctx (As : list (Ty name)) := fold_left (@extend name) As empty.
Abbreviation obs := (@obs name).
Abbreviation comp := (@comp name).
Abbreviation subs := (@subs name).
Definition all_ E ms q i s := forall_at n_brep E ms q i s.
Definition leg E ms q i s := leg_at n_brep E ms q i s.
Definition lam p q i ix s := former (n_brep (mk_brep b_lam p q i)) ix s.
Definition beta p q i ix s := former (n_brep (mk_brep b_beta p q i)) ix s.
(* Level 2 into a based sort: params A B a♭ b♭ r♭ s♭ θ♭ (q = 7) *)
Definition hpars : Ctx name := ctx [star; star; obs 0 1; obs 0 1; arr (obs 0 1) (var 2) (var 3); arr (obs 0 1) (var 2) (var 3);
  arr (arr (obs 0 1) (var 2) (var 3)) (var 4) (var 5)].
Definition hfa := comp (var 0) (var 7) (var 9) (var 1) (var 8).
Definition hfb := comp (var 0) (var 7) (var 11) (var 1) (var 8).
Definition hE1 : Ctx name := ctx [star; star; obs 0 1; obs 0 1; arr (obs 0 1) (var 2) (var 3); arr (obs 0 1) (var 2) (var 3);
  arr (arr (obs 0 1) (var 2) (var 3)) (var 4) (var 5);
  star; obs 7 1; obs 0 7; arr (obs 0 1) hfa (var 2); obs 0 7; arr (obs 0 1) hfb (var 3); arr (obs 0 7) (var 9) (var 11)].
Definition rc := @cell_companion_ty name name_eqb 7 hE1 13 (var 0) (var 7) (var 1) 9 11 (var 2) (var 3) (var 4).
Definition hE2 := extend (extend (extend hE1 rc) (arr (obs 0 7) (var 9) (var 11))) .
Eval vm_compute in rc.
