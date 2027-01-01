(* Whiskering the displayed Core equation of the sliced filler (Def 19, §8). *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution FibrationUnaryWhiskering
  PostcompositionSubstitution Presupposition RunSound SubstitutionJudgment TermFormation PasteSubstitution UnaryWhiskeringEquations.
Import ListNotations.

Local Definition core_equation_post s W X C p a b u v w :=
  term (postc (Cel (view (eqT (arrv Cocart s W X a b) u v)) w) C p).

Local Lemma core_equation_post_substitution f s W X C p a b u v w :
  sub f (core_equation_post s W X C p a b u v w) =
  core_equation_post s (sub f W) (sub f X) (sub f C) (sub f p)
    (sub f a) (sub f b) (sub f u) (sub f v) (sub f w).
Proof.
  unfold core_equation_post.
  change (sub f (term (postc (Cel (view (eqT (arrv Cocart s W X a b) u v)) w) C p)))
    with (term (sub_cel f (postc (Cel (view (eqT (arrv Cocart s W X a b) u v)) w) C p))).
  rewrite postc_substitution by (destruct s; discriminate).
  change (sub_cel f (Cel (view (eqT (arrv Cocart s W X a b) u v)) w))
    with (Cel (sub_hom f (view (eqT (arrv Cocart s W X a b) u v))) (sub f w)).
  rewrite <- view_substitution, subst_eqT. destruct s; reflexivity.
Qed.

Local Lemma core_equation_post_template Σ s :
  let D := tel_ctx (UnaryWhiskeringEquations.suffix_parameters Cocart s) in
  let W := var 8 in let X := var 7 in let C := var 6 in let p := var 5 in
  let a := var 4 in let b := var 3 in let u := var 2 in let v := var 1 in let w := var 0 in
  derivable Σ (j_tm D (core_equation_post s W X C p a b u v w)
    (post_lift_arrow_equation_type Cocart s W X C p a b u v)).
Proof.
  cbv zeta. change Σ with ([] ++ Σ). apply derivable_registry_extension.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 50 [] _ empty). destruct s; vm_compute; reflexivity.
Qed.

Theorem core_equation_post_typed Σ Γ s W X C p a b u v w :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ C star) ->
  derivable Σ (j_tm Γ p (mapT X C)) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ u (arrv Cocart s W X a b)) -> derivable Σ (j_tm Γ v (arrv Cocart s W X a b)) ->
  derivable Σ (j_tm Γ w (eqT (arrv Cocart s W X a b) u v)) ->
  derivable Σ (j_tm Γ (core_equation_post s W X C p a b u v w)
    (post_lift_arrow_equation_type Cocart s W X C p a b u v)).
Proof.
  intros checked Wt Xt Ct pt a_type b_type ut vt wt.
  pose proof (core_equation_post_template Σ s) as template. cbv zeta in template.
  assert (args : derivable Σ (j_sub Γ [w;v;u;b;a;p;C;X;W]
    (tel_ctx (UnaryWhiskeringEquations.suffix_parameters Cocart s)))).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ template)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ Wt). }
  pose proof (substitute_complete_term Σ checked _ _ _ _ _ args template) as specialized.
  rewrite core_equation_post_substitution in specialized.
  unfold post_lift_arrow_equation_type in specialized |- *.
  rewrite subst_eqT, !UnaryWhiskeringEquations.post_lift_cell_substitution in specialized.
  destruct s; cbn [sub_ty tr_ty] in specialized; fold sub in specialized.
  all: exact specialized.
Qed.
