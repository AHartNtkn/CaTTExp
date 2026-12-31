(* Paste the coordinate comparisons for a forward map and a reverse lift. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution PasteSubstitution Presupposition RunSound
  SphereBridgeTyping SubstitutionJudgment TermFormation.
Import ListNotations.
Local Abbreviation v := var.

Section Comparison.
Context (W P U X i b e f k j : tm).
Local Definition p0 := thenm W W X (thenm W P W i b) j.
Local Definition p1 := thenm W P X i (thenm P W X b j).
Local Definition p2 := thenm W P X i (thenm P U X e k).
Local Definition p3 := thenm W U X (thenm W P U i e) k.
Local Definition p4 := thenm W U X f k.
Local Definition coordinate_pasting beta_forward beta_reverse beta_final :=
  let right := term (postc (sphere_map_equation W U (thenm W P U i e) f beta_forward) X k) in
  glue (mH W X) [p0; p1; p2; p3; p4; j]
    [(0, 1, assoc3 W P W X i b j);
     (1, 2, wh W P X i (thenm P W X b j) (thenm P U X e k) beta_reverse);
     (3, 2, assoc3 W P U X i e k); (3, 4, right); (4, 5, beta_final)] 0 5.
End Comparison.

Local Definition frame := tel_ctx
  [star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 0); mapT (v 1) (v 2); mapT (v 0) (v 2);
   mapT (v 2) (v 3); mapT (v 0) (v 3);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 6)) (v 7);
   eqm (v 1) (v 3) (thenm (v 1) (v 0) (v 3) (v 5) (v 9)) (thenm (v 1) (v 2) (v 3) (v 6) (v 8));
   eqm (v 0) (v 3) (thenm (v 0) (v 2) (v 3) (v 7) (v 8)) (v 9)].
Local Definition template := coordinate_pasting (v 12) (v 11) (v 10) (v 9) (v 8) (v 7)
  (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Lemma template_typed : derivable [] (j_tm frame template
  (eqm (v 12) (v 9) (thenm (v 12) (v 12) (v 9) (thenm (v 12) (v 11) (v 12) (v 8) (v 7)) (v 3)) (v 3))).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 60 [] _ empty). vm_compute. reflexivity.
Qed.

Definition chi_triangle_coordinate_pasting W P U X i b e f k j beta_forward beta_reverse beta_final :=
  template[! [beta_final; beta_reverse; beta_forward; j; k; f; e; b; i; X; U; P; W]].

Theorem chi_triangle_coordinate_pasting_typed Sigma Gamma W P U X i b e f k j beta_forward beta_reverse beta_final :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma P star) ->
  derivable Sigma (j_tm Gamma U star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma i (mapT W P)) -> derivable Sigma (j_tm Gamma b (mapT P W)) ->
  derivable Sigma (j_tm Gamma e (mapT P U)) -> derivable Sigma (j_tm Gamma f (mapT W U)) ->
  derivable Sigma (j_tm Gamma k (mapT U X)) -> derivable Sigma (j_tm Gamma j (mapT W X)) ->
  derivable Sigma (j_tm Gamma beta_forward (eqm W U (thenm W P U i e) f)) ->
  derivable Sigma (j_tm Gamma beta_reverse (eqm P X (thenm P W X b j) (thenm P U X e k))) ->
  derivable Sigma (j_tm Gamma beta_final (eqm W X (thenm W U X f k) j)) ->
  derivable Sigma (j_tm Gamma (chi_triangle_coordinate_pasting W P U X i b e f k j beta_forward beta_reverse beta_final)
    (eqm W X (thenm W W X (thenm W P W i b) j) j)).
Proof.
  intros registry W_type P_type U_type X_type i_type b_type e_type f_type k_type j_type left middle last.
  pose proof (derivable_registry_extension [] Sigma _ template_typed) as generic.
  set (args := [beta_final; beta_reverse; beta_forward; j; k; f; e; b; i; X; U; P; W]).
  assert (input : derivable Sigma (j_sub Gamma args frame)).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ generic)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input generic) as result.
  rewrite subst_eqm, !subst_thenm in result. exact result.
Qed.
