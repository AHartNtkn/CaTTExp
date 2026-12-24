(* A section of a monic map supplies its other inverse law. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Desc Core.FibData Core.Equations Core.Subst Core.Cells
  Core.LastLifts Core.MonicCancellation.
Import ListNotations.

Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation A := (v 0).
Local Abbreviation B := (v 1).
Local Definition p := mp A B (v 2).
Local Definition Q := pull st A B (tm p) A (tm p).
Local Definition diagonal :=
  eqn Q A (p_up st A B (tm p) A (tm p)) (p_down st A B (tm p) A (tm p)) (v 3).
Local Definition s := mp B A (v 5).
Local Definition section_law := eqn B B (tm (cmp s p)) (tm (id_ B)) (v 6).

Definition monic_section_context :=
  ctx_of [star; star; ob 0 1; eq_ty diagonal;
    eqv (eq_ty (post_ cell diagonal p)) (pf (post_ cell diagonal p)) (p_cell st A B (tm p) A (tm p));
    ob 1 0; eq_ty section_law].

Local Definition test_over_base :=
  path cell (assoc cell p s p)
    [pre_ cell p section_law; one_r cell p; turn cell (one_l cell p)].
Local Definition test_args :=
  subs [A; B; tm p; A; tm (cmp p s); tm (id_ A); pf test_over_base; v 3; v 4].

Lemma monic_section_test_ok :
  ok_sub K bare_kernel monic_section_context test_args monic_cancellation_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)).
  vm_compute. reflexivity.
Qed.

Definition monic_section_other_law := subst_tm monic_cancellation_path test_args.
Theorem monic_section_other_law_ok :
  ok_tm K bare_kernel monic_section_context monic_section_other_law
    (eqv (hom A A) (tm (cmp p s)) (tm (id_ A))).
Proof. exact (fst (monic_cancellation_at _ _ monic_section_test_ok)). Qed.

Definition monic_section_inverse :=
  inverse_of cell A B (tm p) (tm s) (pf section_law) monic_section_other_law.
Definition monic_section_inverse_arrow :=
  inverse_arrow cell A B (tm p) (tm s) (pf section_law) monic_section_other_law.
Definition monic_section_inverse_arrow_type :=
  eqv (hom A B) (arrow_of cell star A B monic_section_inverse) (tm p).

Local Lemma monic_section_inverse_checked :
  checks K bare_kernel 60 monic_section_context monic_section_inverse (eqv star A B) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem monic_section_inverse_at D args :
  ok_sub K bare_kernel D args monic_section_context ->
  (ok_tm K bare_kernel D (subst_tm monic_section_inverse args)
    (subst_ty (eqv star A B) args) *
   ok_tm K bare_kernel D (subst_tm monic_section_inverse_arrow args)
    (subst_ty monic_section_inverse_arrow_type args))%type.
Proof.
  intros typed.
  destruct (checks_sound K bare_kernel 60 _ _ _ monic_section_inverse_checked) as [formed inverse].
  assert (checked : checks K bare_kernel 60 monic_section_context monic_section_inverse_arrow
      monic_section_inverse_arrow_type = true) by (vm_compute; reflexivity).
  pose proof (ctx_scope K bare_kernel _ formed) as scope.
  split.
  - exact (tm_subst K bare_kernel _ _ _ typed scope _ _ inverse).
  - exact (tm_subst K bare_kernel _ _ _ typed scope _ _ (snd (checks_sound K bare_kernel 60 _ _ _ checked))).
Qed.

Print Assumptions monic_section_inverse_at.
