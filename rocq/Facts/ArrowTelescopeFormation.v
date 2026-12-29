(* Thm 6 for the point and beta result of arrow contraction. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowRuleSubstitution EqualityTelescopeFormation
  Presupposition SourceSubstitution SubstitutionJudgment.
Import ListNotations.

Local Lemma arrow_point_part Xs Ys A bs p q r s :
  let i := length s in
  (arr_part (wks i Xs) (wks i Ys) (wk i A) (wkp i bs) (wk i p) (wk i q) (wk i r)
    i (var (i - 1)) (var (i - 2)) (var (i - 3)))[^ s] =
  arr_part Xs Ys A bs p q r i (at_ s (i - 1)) (at_ s (i - 2)) (at_ s (i - 3)).
Proof.
  cbn zeta. rewrite arr_part_substitution, !SourceSubstitution.subst_args_cancel_wk,
    !point_substitution_cancel_wks.
  assert (cancel_faces : sub_arrow_faces (at_ s) (wkp (length s) bs) = bs).
  { unfold sub_arrow_faces, wkp. rewrite map_map.
    transitivity (map (fun b => b) bs); [|apply map_id].
    apply map_ext. intros [u v]. cbn [fst snd].
    now rewrite !SourceSubstitution.subst_args_cancel_wk. }
  now rewrite cancel_faces.
Qed.

Theorem arrow_contraction_point_typing Σ Γ Xs Ys A bs p q r T δ :
  telescope_contracts Σ Γ (eArr Xs Ys A bs p q r) T δ -> derivable Σ (j_args Γ δ T).
Proof.
  intros [K row inputs].
  (* Project the option before rewriting to keep the row's types folded. *)
  pose proof (f_equal (fun result => match result with Some data => data | None => K end) row) as same.
  cbv beta iota zeta delta [contracts_to] in same. subst K.
  cbv beta iota zeta delta [telescope point_ premises map] in *.
  repeat (apply arguments_ext_iff; split).
  all: try solve [apply arguments_empty_iff; exact (type_context Σ Γ _ (Forall_inv inputs))].
  all: match goal with |- derivable _ (j_tm _ _ (_ [^ ?s])) =>
    let instantiated := fresh "instantiated" in
    pose proof (arrow_point_part Xs Ys A bs p q r s) as instantiated;
    cbv beta iota zeta delta [length] in instantiated;
    rewrite instantiated
  end.
  all: refine (derive Σ _ _ _ inputs); apply r_tm; reflexivity.
Qed.

Theorem arrow_contraction_beta_formation Σ Γ Xs Ys A bs p q r D t B ps :
  definitions_ok Σ ->
  rule_tm Σ Γ (conb (eArr Xs Ys A bs p q r) D t) = Some (ps, B) ->
  Forall (derivable Σ) ps -> derivable Σ (j_ty Γ B).
Proof.
  intros checked.
  apply contraction_beta_formation_from_point; [exact checked|].
  exact (arrow_contraction_point_typing Σ Γ Xs Ys A bs p q r).
Qed.
