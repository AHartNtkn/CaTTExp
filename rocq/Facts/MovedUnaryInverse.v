(* Recover inverse data before moving both endpoints of a directed unary map cell. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution CoherenceSound ConeSubstitution ContractionReflexivityTyping
  NamedTermSubstitution Presupposition RunSound SubstitutionJudgment TermFormation
  UnaryArrowTransport UnaryMapEqualityRegap.
Import ListNotations.
Local Abbreviation v := var.

Definition moved_unary_inverse_path g W X a b A B l r e :=
  let H := Hom (Some ([W],X)) g [] in
  let left := map_equality_at_gap W X A a l 1 g in
  let right := map_equality_at_gap W X B b r 1 g in
  glue H [a;A;B;b] [(1,0,left);(1,2,e);(2,3,right)] 0 3.

Definition unary_inverse_move_back g W X a b A B l r z' :=
  move_unary_arrow g W X A B a b
    (reverse_map_equality W X A a l) (reverse_map_equality W X B b r) z'.

Definition unary_inverse_move_back_type g W X a b A B l r z z' :=
  unary_arrow_eq g W X a b z (unary_inverse_move_back g W X a b A B l r z').

Local Definition moved_inverse_parameters g :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
    unary_arrow g (v 0) (v 1) (v 2) (v 3);unary_arrow g (v 0) (v 1) (v 4) (v 5);
    eqm (v 0) (v 1) (v 4) (v 2);eqm (v 0) (v 1) (v 5) (v 3);
    cell Eq g (maps [v 0] (v 1)) (v 4) (v 5);
    unary_inverse_move_back_type g (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 8) (v 9) (v 6) (v 7);
    unary_arrow_eq g (v 0) (v 1) (v 4) (v 5)
      (arrow_of (Hom (Some ([v 0],v 1)) g []) (v 4) (v 5) (v 10)) (v 7)].

Local Definition moved_inverse_type g W X a b A B z l r e :=
  unary_arrow_eq g W X a b
    (arrow_of (Hom (Some ([W],X)) g []) a b (moved_unary_inverse_path g W X a b A B l r e)) z.

Definition moved_unary_inverse_comparison g W X a b A B z z' l r e move_cmp inverse_cmp :=
  gencoh (moved_inverse_parameters g)
    (moved_inverse_type g (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 8) (v 9) (v 10))
    [W;X;a;b;A;B;z;z';l;r;e;move_cmp;inverse_cmp].

Local Definition moved_inverse_template g :=
  moved_inverse_type g (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 4) (v 3) (v 2).

Local Lemma moved_inverse_empty : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma moved_inverse_formed g :
  g <= 1 -> derivable [] (j_ty (tel_ctx (moved_inverse_parameters g)) (moved_inverse_template g)).
Proof.
  intro gap. apply (run_sound [] 75 [] _ moved_inverse_empty).
  destruct g as [|[|g]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia].
Qed.

Local Lemma moved_inverse_coherent g :
  g <= 1 -> coherent (tel_ctx (moved_inverse_parameters g)) (moved_inverse_template g).
Proof.
  intro gap. apply (coherent_b_sound 75).
  destruct g as [|[|g]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia].
Qed.

Theorem moved_unary_inverse_comparison_typed Sigma Gamma g W X a b A B z z' l r e move_cmp inverse_cmp :
  g <= 1 ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (maps [W] X)) -> derivable Sigma (j_tm Gamma b (maps [W] X)) ->
  derivable Sigma (j_tm Gamma A (maps [W] X)) -> derivable Sigma (j_tm Gamma B (maps [W] X)) ->
  derivable Sigma (j_tm Gamma z (unary_arrow g W X a b)) ->
  derivable Sigma (j_tm Gamma z' (unary_arrow g W X A B)) ->
  derivable Sigma (j_tm Gamma l (eqm W X A a)) -> derivable Sigma (j_tm Gamma r (eqm W X B b)) ->
  derivable Sigma (j_tm Gamma e (cell Eq g (maps [W] X) A B)) ->
  derivable Sigma (j_tm Gamma move_cmp (unary_inverse_move_back_type g W X a b A B l r z z')) ->
  derivable Sigma (j_tm Gamma inverse_cmp (unary_arrow_eq g W X A B
    (arrow_of (Hom (Some ([W],X)) g []) A B e) z')) ->
  derivable Sigma (j_tm Gamma
    (moved_unary_inverse_comparison g W X a b A B z z' l r e move_cmp inverse_cmp)
    (moved_inverse_type g W X a b A B z l r e)).
Proof.
  intros gap Wt Xt atype btype At Bt zt z't lt rt et move_t inv_t.
  set (s := [inverse_cmp;move_cmp;e;r;l;z';z;B;A;b;a;X;W]).
  assert (shape : (moved_inverse_template g)[^s] = moved_inverse_type g W X a b A B z l r e)
    by reflexivity.
  rewrite <- shape.
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx (moved_inverse_parameters g)) (moved_inverse_template g) s)
    ((moved_inverse_template g)[^s]))).
  pose proof (derivable_registry_extension [] Sigma _ (moved_inverse_formed g gap)) as Ty.
  apply reflexivity_apply_coherence; [exact Ty|now apply moved_inverse_coherent|].
  apply substitution_iff. split.
  - exact (SubstitutionJudgment.type_context _ _ _ Ty).
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.

Local Definition move_back_parameters g :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
    unary_arrow g (v 0) (v 1) (v 2) (v 3);unary_arrow g (v 0) (v 1) (v 4) (v 5);
    eqm (v 0) (v 1) (v 4) (v 2);eqm (v 0) (v 1) (v 5) (v 3);
    unary_arrow_eq g (v 0) (v 1) (v 4) (v 5)
      (move_unary_arrow g (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 8) (v 9) (v 6)) (v 7)].

Definition unary_move_back_comparison g W X a b A B l r z z' m :=
  gencoh (move_back_parameters g)
    (unary_inverse_move_back_type g (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 8) (v 9) (v 6) (v 7))
    [W;X;a;b;A;B;z;z';l;r;m].

Local Definition move_back_template g :=
  unary_inverse_move_back_type g (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 2) (v 1) (v 4) (v 3).

Local Lemma move_back_formed g :
  g <= 1 -> derivable [] (j_ty (tel_ctx (move_back_parameters g)) (move_back_template g)).
Proof.
  intro gap. apply (run_sound [] 55 [] _ moved_inverse_empty).
  destruct g as [|[|g]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia].
Qed.

Local Lemma move_back_coherent g :
  g <= 1 -> coherent (tel_ctx (move_back_parameters g)) (move_back_template g).
Proof.
  intro gap. apply (coherent_b_sound 55).
  destruct g as [|[|g]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia].
Qed.

Theorem unary_move_back_comparison_typed Sigma Gamma g W X a b A B l r z z' m :
  g <= 1 ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (maps [W] X)) -> derivable Sigma (j_tm Gamma b (maps [W] X)) ->
  derivable Sigma (j_tm Gamma A (maps [W] X)) -> derivable Sigma (j_tm Gamma B (maps [W] X)) ->
  derivable Sigma (j_tm Gamma z (unary_arrow g W X a b)) ->
  derivable Sigma (j_tm Gamma z' (unary_arrow g W X A B)) ->
  derivable Sigma (j_tm Gamma l (eqm W X A a)) -> derivable Sigma (j_tm Gamma r (eqm W X B b)) ->
  derivable Sigma (j_tm Gamma m (unary_arrow_eq g W X A B (move_unary_arrow g W X a b A B l r z) z')) ->
  derivable Sigma (j_tm Gamma (unary_move_back_comparison g W X a b A B l r z z' m)
    (unary_inverse_move_back_type g W X a b A B l r z z')).
Proof.
  intros gap Wt Xt atype btype At Bt zt z't lt rt mt.
  set (s := [m;r;l;z';z;B;A;b;a;X;W]).
  change (derivable Sigma (j_tm Gamma (coh (tel_ctx (move_back_parameters g)) (move_back_template g) s)
    ((move_back_template g)[^s]))).
  pose proof (derivable_registry_extension [] Sigma _ (move_back_formed g gap)) as Ty.
  apply reflexivity_apply_coherence; [exact Ty|now apply move_back_coherent|].
  apply substitution_iff. split.
  - exact (SubstitutionJudgment.type_context _ _ _ Ty).
  - repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.

Local Definition moved_path_parameters g :=
  [star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);mapT (v 0) (v 1);
    eqm (v 0) (v 1) (v 4) (v 2);eqm (v 0) (v 1) (v 5) (v 3);
    cell Eq g (maps [v 0] (v 1)) (v 4) (v 5)].

Local Lemma moved_path_template_typed g :
  g <= 1 ->
  derivable [] (j_tm (tel_ctx (moved_path_parameters g))
    (moved_unary_inverse_path g (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    (cell Eq g (maps [v 8] (v 7)) (v 6) (v 5))).
Proof.
  intro gap. apply (run_sound [] 60 [] _ moved_inverse_empty).
  destruct g as [|[|g]]; [vm_compute; reflexivity|vm_compute; reflexivity|lia].
Qed.

Lemma moved_unary_inverse_path_typed Sigma Gamma g W X a b A B l r e :
  definitions_ok Sigma -> g <= 1 ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (maps [W] X)) -> derivable Sigma (j_tm Gamma b (maps [W] X)) ->
  derivable Sigma (j_tm Gamma A (maps [W] X)) -> derivable Sigma (j_tm Gamma B (maps [W] X)) ->
  derivable Sigma (j_tm Gamma l (eqm W X A a)) -> derivable Sigma (j_tm Gamma r (eqm W X B b)) ->
  derivable Sigma (j_tm Gamma e (cell Eq g (maps [W] X) A B)) ->
  derivable Sigma (j_tm Gamma (moved_unary_inverse_path g W X a b A B l r e)
    (cell Eq g (maps [W] X) a b)).
Proof.
  intros checked gap Wt Xt atype btype At Bt lt rt et.
  set (s := [e;r;l;B;A;b;a;X;W]).
  pose proof (derivable_registry_extension [] Sigma _ (moved_path_template_typed g gap)) as Ty.
  assert (args : derivable Sigma (j_sub Gamma s (tel_ctx (moved_path_parameters g)))).
  { apply substitution_iff. split.
    - exact (term_context _ _ _ _ Ty).
    - repeat (apply arguments_ext_iff; split; [|assumption]).
      apply arguments_empty_iff. exact (term_context _ _ _ _ Wt). }
  exact (substitute_complete_term Sigma checked _ _ _ _ _ args Ty).
Qed.
