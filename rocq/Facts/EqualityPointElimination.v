(* Instantiate a cell motive by eliminating an equality with one fixed endpoint. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ContractionReflexivityTyping EqualityTelescopeFormation
  Presupposition SignatureContextSubstitution RenamingSound RenamingSubstitution RenamingSyntax SourceSubstitution SubstitutionInduction SubstitutionJudgment TypedRenaming TermFormation.
Import ListNotations.

Definition eq_point_type (left : bool) g A u :=
  if left then cell Eq g (wk_ty 1 A) (wk 1 u) (var 0)
  else cell Eq g (wk_ty 1 A) (var 0) (wk 1 u).

Definition eq_point_data g A u :=
  [refl (inverse_hom g A) u;u].

Local Lemma point_argument_type left g A u v :
  (eq_point_type left g A u)[^ [v]] =
  if left then cell Eq g A u v else cell Eq g A v u.
Proof.
  assert (base : (wk_ty 1 A)[^ [v]] = A).
  { unfold wk_ty. rewrite ren_ty_as_sub, (sub_ty_comp A _ _ var) by apply EqualityTelescopeFormation.point_lookup.
    apply sub_ty_identity. intros i. reflexivity. }
  assert (endpoint : (wk 1 u)[! [v]] = u).
  { rewrite SourceSubstitution.wk_as_sub, (sub_tm_comp u _ _ var) by apply EqualityTelescopeFormation.point_lookup.
    apply sub_tm_identity. intros i. reflexivity. }
  destruct left.
  - change (cell Eq g ((wk_ty 1 A)[^ [v]]) ((wk 1 u)[! [v]]) v = cell Eq g A u v).
    now rewrite base, endpoint.
  - change (cell Eq g ((wk_ty 1 A)[^ [v]]) v ((wk 1 u)[! [v]]) = cell Eq g A v u).
    now rewrite base, endpoint.
Qed.

Theorem equality_point_elimination_typed Sigma Gamma left g A u v h C base :
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_ty (eq_point_type left g A u :: A :: Gamma) C) ->
  derivable Sigma (j_side (s_cells C)) ->
  derivable Sigma (j_tm Gamma base (C[^ eq_point_data g A u])) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma h (if left then cell Eq g A u v else cell Eq g A v u)) ->
  derivable Sigma (j_tm Gamma (con (ordinary_motive (ePt left g A u)) C base [h;v]) (C[^ [h;v]])).
Proof.
  intros A_type u_type gap C_type condition base_type v_type h_type.
  assert (args : derivable Sigma (j_args Gamma [h;v] [eq_point_type left g A u; A])).
  { apply arguments_ext_iff. split.
    - apply arguments_ext_iff. split.
      + apply arguments_empty_iff. exact (term_context _ _ _ _ u_type).
      + replace (A[^ []]) with A; [exact v_type|].
        symmetry. apply sub_ty_identity. intro i. unfold at_.
        rewrite nth_overflow by (cbn [length]; lia). now rewrite Nat.sub_0_r.
    - rewrite point_argument_type.
      exact h_type. }
  eapply derive.
  - apply r_tm. reflexivity.
  - repeat constructor; assumption.
Qed.

Theorem equality_point_elimination_beta_typed Sigma Gamma left g A u C base :
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_ty (eq_point_type left g A u :: A :: Gamma) C) ->
  derivable Sigma (j_side (s_cells C)) ->
  derivable Sigma (j_tm Gamma base (C[^ eq_point_data g A u])) ->
  derivable Sigma (j_tm Gamma (conb (ordinary_motive (ePt left g A u)) C base)
    (eqT (C[^ eq_point_data g A u])
      (con (ordinary_motive (ePt left g A u)) C base (eq_point_data g A u)) base)).
Proof.
  intros A_type u_type gap C_type condition base_type.
  eapply derive.
  - apply r_tm. reflexivity.
  - repeat constructor; assumption.
Qed.

(* Instance of a dependent field after supplying its previous field, then
   instantiating the equality telescope on which both fields depend. *)
Lemma substitute_dependent_field_instantiation (args : list tm) e F :
  sub_ty (at_ args) (sub_ty (at_ [e]) F) =
  sub_ty (at_ (sub (at_ args) e :: args)) F.
Proof.
  apply sub_ty_comp. intros [|i].
  - reflexivity.
  - change (sub (at_ args) (nth i [] (var (i - 0))) = at_ (sub (at_ args) e :: args) (S i)).
    rewrite nth_overflow by (cbn [length]; lia). rewrite Nat.sub_0_r.
    change (at_ args i = at_ (sub (at_ args) e :: args) (S i)).
    reflexivity.
Qed.

Local Lemma substitute_over_equality_point C e h :
  (wk_ty 1 C)[^ [h;e]] = C[^ [e]].
Proof.
  unfold wk_ty. rewrite ren_ty_as_sub. apply sub_ty_comp.
  intros [|i]; reflexivity.
Qed.

(* Transport a cell whose type depends on one endpoint, omitting the
   equality itself from the motive. *)
Definition equality_point_transport left g A u v h C base :=
  con (ordinary_motive (ePt left g A u)) (wk_ty 1 C) base [h;v].

Theorem equality_point_transport_typed Sigma Gamma (left : bool) g A u v h C base :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_ty (A :: Gamma) C) ->
  derivable Sigma (j_side (s_cells (wk_ty 1 C))) ->
  derivable Sigma (j_tm Gamma base (C[^ [u]])) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma h (if left then cell Eq g A u v else cell Eq g A v u)) ->
  derivable Sigma (j_tm Gamma (equality_point_transport left g A u v h C base) (C[^ [v]])).
Proof.
  intros checked A_type u_type gap C_type condition base_type v_type h_type.
  assert (contracted : telescope_contracts Sigma Gamma (ePt left g A u)
    [eq_point_type left g A u;A] (eq_point_data g A u)).
  { apply (telescope_contraction _ _ _
      (Contraction [j_ty Gamma A;j_tm Gamma u A;j_side (s_gap Eq g A)]
        [eq_point_type left g A u;A] (eq_point_data g A u) (fun T => j_side (s_cells T)))).
    - reflexivity.
    - repeat constructor; assumption. }
  destruct (equality_telescope_formation _ _ _ _ _ _ _ _ checked contracted) as [frame _].
  pose proof (derivable_renaming_aligned Sigma checked _ C_type
    (A :: Gamma) (eq_point_type left g A u :: A :: Gamma) [] (Nat.add 1) eq_refl
    (typed_renaming_weaken Sigma (A :: Gamma) [eq_point_type left g A u] frame)) as renamed.
  change (derivable Sigma (j_ty (eq_point_type left g A u :: A :: Gamma)
    (ren_ty (up_ren 0 (Nat.add 1)) C))) in renamed.
  rewrite (ren_ty_ext _ _ (shift_lookup 0 (Nat.add 1))) in renamed.
  change (derivable Sigma (j_ty (eq_point_type left g A u :: A :: Gamma) (wk_ty 1 C))) in renamed.
  unfold equality_point_transport.
  rewrite <- (substitute_over_equality_point C v h).
  apply equality_point_elimination_typed; try assumption.
  unfold eq_point_data. rewrite substitute_over_equality_point. exact base_type.
Qed.

Local Lemma substitute_at_one_weakening e A : (wk_ty 1 A)[^ [e]] = A.
Proof.
  unfold wk_ty. rewrite ren_ty_as_sub, (sub_ty_comp A _ _ var).
  - apply sub_ty_identity. intro i. reflexivity.
  - apply EqualityTelescopeFormation.point_lookup.
Qed.

(* Supplying the first field in the ambient context forms the dependent
   second field, without replacing the ambient variables. *)
Theorem equality_dependent_field_instantiation Sigma Gamma A e C :
  definitions_ok Sigma ->
  derivable Sigma (j_ty (A :: Gamma) C) ->
  derivable Sigma (j_tm Gamma e A) ->
  derivable Sigma (j_ty Gamma (C[^ [e]])).
Proof.
  intros checked C_type e_type.
  assert (action : typed_substitution_action Sigma (A :: Gamma) Gamma (at_ [e])).
  { split.
    - exact (type_context _ _ _ C_type).
    - split; [exact (term_context _ _ _ _ e_type)|].
      intros [|i] B found.
      + cbn in found. injection found as <-.
        change (derivable Sigma (j_tm Gamma e ((wk_ty 1 A)[^ [e]]))).
        now rewrite substitute_at_one_weakening.
      + cbn in found.
        change (derivable Sigma (j_tm Gamma (at_ [e] (S i))
          ((wk_ty (1 + S i) B)[^ [e]]))).
        rewrite <- wk_ty_plus, substitute_at_one_weakening, EqualityTelescopeFormation.point_lookup.
        exact (variable_derivable Sigma Gamma i B (term_context _ _ _ _ e_type) found). }
  pose proof (derivable_substitution_aligned Sigma checked _ C_type
    (A :: Gamma) Gamma [] (at_ [e]) eq_refl action) as image.
  change (derivable Sigma (j_ty Gamma (sub_ty (up_sub 0 (at_ [e])) C))) in image.
  rewrite (RenamingSyntax.sub_ty_ext C _ _ (SignatureContextSubstitution.up_sub_zero (at_ [e]))) in image.
  exact image.
Qed.

Theorem equality_point_argument_action Sigma Gamma (left : bool) g A u v h :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma h (if left then cell Eq g A u v else cell Eq g A v u)) ->
  typed_substitution_action Sigma (eq_point_type left g A u :: A :: Gamma) Gamma (at_ [h;v]).
Proof.
  intros checked A_type u_type gap v_type h_type.
  assert (contracted : telescope_contracts Sigma Gamma (ePt left g A u)
    [eq_point_type left g A u;A] (eq_point_data g A u)).
  { apply (telescope_contraction _ _ _
      (Contraction [j_ty Gamma A;j_tm Gamma u A;j_side (s_gap Eq g A)]
        [eq_point_type left g A u;A] (eq_point_data g A u) (fun T => j_side (s_cells T)))).
    - reflexivity.
    - repeat constructor; assumption. }
  destruct (equality_telescope_formation _ _ _ _ _ _ _ _ checked contracted) as [frame _].
  split; [exact frame|].
  split; [exact (term_context _ _ _ _ u_type)|].
  assert (drop_two : forall C, (wk_ty 2 C)[^ [h;v]] = C).
  { intro C. unfold wk_ty. rewrite ren_ty_as_sub, (sub_ty_comp C _ _ var).
    - apply sub_ty_identity. intros i. reflexivity.
    - intro i. change (nth i [] (var (i - 0)) = var i).
      rewrite nth_overflow by (cbn [length]; lia). now rewrite Nat.sub_0_r. }
  intros [|[|i]] F found.
  - cbn in found. injection found as <-.
    change (derivable Sigma (j_tm Gamma h ((wk_ty 1 (eq_point_type left g A u))[^ [h;v]]))).
    rewrite substitute_over_equality_point, point_argument_type. exact h_type.
  - cbn in found. injection found as <-.
    change (derivable Sigma (j_tm Gamma v ((wk_ty 2 A)[^ [h;v]]))).
    now rewrite drop_two.
  - cbn in found.
    change (derivable Sigma (j_tm Gamma (nth i [] (var (i - 0)))
      ((wk_ty (2 + S i) F)[^ [h;v]]))).
    rewrite nth_overflow by (cbn [length]; lia). rewrite Nat.sub_0_r, <- wk_ty_plus, drop_two.
    exact (variable_derivable Sigma Gamma i F (term_context _ _ _ _ u_type) found).
Qed.
