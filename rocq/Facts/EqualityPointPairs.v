(* Eliminate a point equality into two dependent cell fields. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution ContractionReflexivityTyping
  DependentEqualityFields EqualityPathTransport EqualityPointElimination EqualityTelescopeFormation
  Presupposition ResultTypeFormation ContractionReflexivity RenamingSound RenamingInduction RenamingSyntax RenamingSubstitution
  SignatureContextSubstitution SourceSubstitution SubstitutionContractions TermFormation TypedRenaming.
Import ListNotations.

Section Pair.
Context (left : bool) (g : nat) (A : ty) (u : tm) (C : ty) (e : tm).
Local Definition F := [eq_point_type left g A u;A].
Local Definition D := eq_point_data g A u.
Local Definition shift := fun i => var (2 + i).
Local Definition lifted_C := sub_ty (up_sub 2 shift) C.

Definition equality_point_open_first :=
  con (ordinary_motive (ePt left g (wk_ty 2 A) (wk 2 u))) lifted_C (wk 2 e) [var 0;var 1].

Local Lemma open_first_type_action :
  lifted_C[^ [var 0;var 1]] = C.
Proof.
  unfold lifted_C. rewrite (sub_ty_comp C _ _ var).
  - apply sub_ty_identity. intro i. reflexivity.
  - intros [|[|i]]; [reflexivity|reflexivity|].
    change ((up_sub 2 shift (2 + i))[! [var 0;var 1]] = var (2+i)).
    rewrite up_sub_shift. apply SourceSubstitution.subst_args_cancel_wk.
Qed.

Local Lemma equality_point_open_first_instance v h :
  sub (at_ [h;v]) equality_point_open_first =
  con (ordinary_motive (ePt left g A u)) C e [h;v].
Proof.
  unfold equality_point_open_first, lifted_C.
  rewrite SubstitutionContractions.substitute_con_syntax.
  cbn [sub_motive tr_motive sub_tel tr_tel motive_tel tel_size sub_args map].
  rewrite SourceSubstitution.subst_args_cancel_wk.
  assert (A_action : (wk_ty 2 A)[^ [h;v]] = A).
  { unfold wk_ty. rewrite ren_ty_as_sub, (sub_ty_comp A _ _ var).
    - apply sub_ty_identity. intro i. reflexivity.
    - intros [|i]; reflexivity. }
  change (con (ordinary_motive (ePt left g ((wk_ty 2 A)[^ [h;v]]) u))
    (sub_ty (up_sub 2 (at_ [h;v])) (sub_ty (up_sub 2 shift) C))
    ((wk 2 e)[! [h;v]]) [h;v] = con (ordinary_motive (ePt left g A u)) C e [h;v]).
  rewrite A_action, SourceSubstitution.subst_args_cancel_wk.
  f_equal.
  rewrite (sub_ty_comp C _ _ var).
  - apply sub_ty_identity. intro i. reflexivity.
  - intros [|[|i]]; [reflexivity|reflexivity|].
    change (sub (up_sub 2 (at_ [h;v])) (up_sub 2 shift (2+i)) = var (2+i)).
    rewrite up_sub_shift. unfold shift.
    change (up_sub 2 (at_ [h;v]) (2+(2+i)) = var (2+i)).
    rewrite up_sub_shift. destruct i; reflexivity.
Qed.

Local Lemma shifted_point_context :
  ren_prefix (Nat.add 2) F =
  [eq_point_type left g (wk_ty 2 A) (wk 2 u);wk_ty 2 A].
Proof.
  unfold F. rewrite !ren_prefix_cons. cbn [length].
  change ([ren_ty (up_ren 1 (Nat.add 2)) (eq_point_type left g A u);
           ren_ty (up_ren 0 (Nat.add 2)) A] = [eq_point_type left g (wk_ty 2 A) (wk 2 u);wk_ty 2 A]).
  rewrite (ren_ty_ext (up_ren 0 (Nat.add 2)) (Nat.add 2)) by apply (shift_lookup 0).
  change ([ren_ty (up_ren 1 (Nat.add 2)) (eq_point_type left g A u);wk_ty 2 A] = [eq_point_type left g (wk_ty 2 A) (wk 2 u);wk_ty 2 A]).
  rewrite (ren_ty_as_sub (up_ren 1 (Nat.add 2))).
  rewrite (sub_ty_ext _ _ (up_sub 1 shift)) by (intros [|i]; reflexivity).
  rewrite eq_point_type_substitution.
  unfold shift, wk_ty. rewrite ren_ty_as_sub, wk_as_sub. reflexivity.
Qed.

Local Lemma equality_point_open_first_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_ty (F ++ Gamma) C) ->
  derivable Sigma (j_side (s_cells C)) ->
  derivable Sigma (j_tm Gamma e (C[^ D])) ->
  derivable Sigma (j_tm (F ++ Gamma) equality_point_open_first C).
Proof.
  intros checked A_type u_type gap C_type C_cells e_type.
  Local Abbreviation A' := (wk_ty 2 A).
  Local Abbreviation u' := (wk 2 u).
  Local Abbreviation over G := (F ++ G).
  Local Abbreviation F' := ([eq_point_type left g A' u';A']).
  Local Abbreviation D' := (eq_point_data g A' u').
  assert (frame : derivable Sigma (j_ctx (over Gamma))).
  { apply (type_context _ _ _ C_type). }
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame u_type) as u'_type.
  cbn [F length] in u'_type.
  assert (A'_type : derivable Sigma (j_ty (over Gamma) A')).
  { exact (Logic.proj2 (term_presupposition _ _ _ _ checked u'_type)). }
  assert (gap' : derivable Sigma (j_side (s_gap Eq g A'))).
  { eapply derive; [apply r_side|constructor]. unfold wk_ty. apply rename_gap. apply derivable_side_holds in gap; exact gap. }
  assert (h_type : derivable Sigma (j_tm (over Gamma) (var 0)
    (if left then cell Eq g A' u' (var 1) else cell Eq g A' (var 1) u'))).
  { pose proof (variable_derivable Sigma (over Gamma) 0 _ frame eq_refl) as path.
    destruct left.
    - change (derivable Sigma (j_tm (over Gamma) (var 0)
        (cell Eq g (wk_ty 1 (wk_ty 1 A)) (wk 1 (wk 1 u)) (var 1)))) in path.
      rewrite wk_ty_plus, wk_add in path. exact path.
    - change (derivable Sigma (j_tm (over Gamma) (var 0)
        (cell Eq g (wk_ty 1 (wk_ty 1 A)) (var 1) (wk 1 (wk 1 u))))) in path.
      rewrite wk_ty_plus, wk_add in path. exact path. }
  pose proof (variable_derivable Sigma (over Gamma) 1 A frame eq_refl) as v_type.
  assert (renaming : typed_renaming Sigma Gamma (over Gamma) (Nat.add 2)).
  { exact (typed_renaming_weaken Sigma Gamma F frame). }
  pose proof (derivable_renaming_aligned Sigma checked _ C_type Gamma (over Gamma) F (Nat.add 2) eq_refl renaming) as C'_type.
  rewrite shifted_point_context in C'_type.
  change (derivable Sigma (j_ty (F' ++ (over Gamma)) (ren_ty (up_ren 2 (Nat.add 2)) C))) in C'_type.
  rewrite ren_ty_as_sub in C'_type.
  rewrite (sub_ty_ext _ _ (up_sub 2 shift)) in C'_type by (intros [|[|i]]; reflexivity).
  assert (C'_cells : derivable Sigma (j_side (s_cells lifted_C))).
  { eapply derive; [apply r_side|constructor]. apply derivable_side_holds in C_cells.
    unfold lifted_C. destruct C; [contradiction|discriminate|discriminate]. }
  pose proof (weaken_typed_term_aligned _ _ F _ _ checked frame e_type) as e'_type.
  cbn [F length] in e'_type. unfold wk_ty in e'_type.
  rewrite ren_ty_as_sub, DependentEqualityFields.instantiate_type_action in e'_type.
  change (derivable Sigma (j_tm (over Gamma) (wk 2 e)
    (lifted_C[^ sub_args shift D]))) in e'_type.
  unfold D in e'_type. rewrite DependentEqualityFields.equality_point_data_substitution in e'_type.
  assert (u_action : sub shift u = u') by (unfold shift; apply (eq_sym (wk_as_sub 2 u))).
  assert (A_action : sub_ty shift A = A') by (unfold shift, wk_ty; rewrite ren_ty_as_sub; reflexivity).
  rewrite u_action, A_action in e'_type.
  change (derivable Sigma (j_tm (over Gamma) (wk 2 e) (lifted_C[^ D']))) in e'_type.
  pose proof (equality_point_elimination_typed Sigma (over Gamma) left g A' u' (var 1) (var 0) lifted_C (wk 2 e)
    A'_type u'_type gap' C'_type C'_cells e'_type v_type h_type) as result.
  rewrite open_first_type_action in result. exact result.
Qed.

Context (R : ty) (r : tm).
Local Definition beta := conb (ordinary_motive (ePt left g A u)) C e.

Definition equality_point_pair g0 v h :=
  let first := equality_point_open_first in
  (con (ordinary_motive (ePt left g A u)) C e [h;v],
   dependent_equality_second left g A u C R first g0 e beta r v h).

Theorem equality_point_pair_typed Sigma Gamma v h g0 :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma u A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma h (if left then cell Eq g A u v else cell Eq g A v u)) ->
  derivable Sigma (j_ty (F ++ Gamma) C) ->
  derivable Sigma (j_side (s_cells C)) ->
  derivable Sigma (j_ty (C :: F ++ Gamma) R) ->
  R <> star ->
  derivable Sigma (j_tm Gamma e (C[^ D])) ->
  derivable Sigma (j_tm Gamma r (R[^ e :: D])) ->
  derivable Sigma (j_side (s_gap Eq g0 (C[^ D]))) ->
  (forall x y, eqT (C[^ D]) x y = cell Eq g0 (C[^ D]) x y) ->
  let (f,s) := equality_point_pair g0 v h in
  derivable Sigma (j_tm Gamma f (C[^ [h;v]])) /\
  derivable Sigma (j_tm Gamma s (R[^ [f;h;v]])).
Proof.
  intros checked A_type u_type gap v_type h_type C_type C_cells R_type R_cells e_type r_type gap0 shape.
  pose proof (equality_point_open_first_typed Sigma Gamma checked A_type u_type gap C_type C_cells e_type) as first_type.
  pose proof (equality_point_elimination_beta_typed Sigma Gamma left g A u C e
    A_type u_type gap C_type C_cells e_type) as beta_type.
  fold D beta in beta_type. rewrite shape in beta_type.
  assert (beta_open : derivable Sigma (j_tm Gamma beta
    (cell Eq g0 (C[^ D]) (sub (at_ D) equality_point_open_first) e))).
  { unfold D, eq_point_data. now rewrite equality_point_open_first_instance. }
  pose proof (dependent_equality_fields_typed left g A u C R equality_point_open_first Sigma Gamma v h g0 e beta r
    checked A_type u_type gap v_type h_type C_type R_type R_cells first_type gap0 e_type beta_open r_type) as result.
  rewrite equality_point_open_first_instance in result.
  exact result.
Qed.
End Pair.

Lemma equality_point_open_first_substitution rho left g A u C e :
  sub (up_sub 2 rho) (equality_point_open_first left g A u C e) =
  equality_point_open_first left g (sub_ty rho A) (sub rho u) (sub_ty (up_sub 2 rho) C) (sub rho e).
Proof.
  unfold equality_point_open_first, lifted_C.
  rewrite SubstitutionContractions.substitute_con_syntax.
  cbn [motive_tel tel_size sub_args map sub_motive sub_tel tr_motive tr_tel].
  rewrite subst_wk_ty, !sub_wk_ambient.
  f_equal.
  transitivity (sub_ty (fun i => sub (up_sub 2 (up_sub 2 rho)) (up_sub 2 shift i)) C).
  - apply sub_ty_comp. reflexivity.
  - symmetry. apply sub_ty_comp.
    intros [|[|i]]; [reflexivity|reflexivity|].
    change (sub (up_sub 2 shift) (up_sub 2 rho (2+i)) =
      sub (up_sub 2 (up_sub 2 rho)) (up_sub 2 shift (2+i))).
    rewrite !up_sub_shift, sub_wk_ambient.
    unfold shift. rewrite <- wk_as_sub. change (wk 2 (wk 2 (rho i)) = up_sub 2 (up_sub 2 rho) (2+(2+i))).
    now rewrite !up_sub_shift.
Qed.

Lemma equality_point_pair_substitution rho left g A u C e R r g0 v h :
  let pair := equality_point_pair left g A u C e R r g0 v h in
  (sub rho (fst pair), sub rho (snd pair)) =
  equality_point_pair left g (sub_ty rho A) (sub rho u) (sub_ty (up_sub 2 rho) C) (sub rho e)
    (sub_ty (up_sub 1 (up_sub 2 rho)) R) (sub rho r) g0 (sub rho v) (sub rho h).
Proof.
  unfold equality_point_pair. cbn [fst snd].
  rewrite dependent_equality_second_substitution, equality_point_open_first_substitution.
  unfold beta.
  now rewrite SubstitutionContractions.substitute_con_syntax,
    SubstitutionContractions.substitute_conb_syntax.
Qed.
