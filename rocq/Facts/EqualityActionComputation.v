(* The computation cell follows from a typed equality-point application. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution EqualityCongruenceTyping EqualityPointElimination
  EqualityPathTransport NamedTermSubstitution SignatureContextSubstitution SourceSubstitution SquareResultCongruence StructureSourceSubstitution
  SubstitutionContractions SubstitutionJudgment TermFormation.
Import ListNotations.

Lemma equality_point_beta_from_application Sigma Gamma left g A u C base args R :
  derivable Sigma (j_tm Gamma (con (ordinary_motive (ePt left g A u)) C base args) R) ->
  derivable Sigma (j_tm Gamma (conb (ordinary_motive (ePt left g A u)) C base)
    (eqT (C[^ eq_point_data g A u])
      (con (ordinary_motive (ePt left g A u)) C base (eq_point_data g A u)) base)).
Proof.
  intros typed.
  apply term_derivation_iff in typed as (ps & row & premises).
  set (F := [eq_point_type left g A u;A]).
  set (common := [j_ty Gamma A; j_tm Gamma u A; j_side (s_gap Eq g A);
    j_ty (F ++ Gamma) C; j_side (s_cells C); j_tm Gamma base (C[^ eq_point_data g A u])]).
  assert (application :
    rule_tm Sigma Gamma (con (ordinary_motive (ePt left g A u)) C base args) =
      Some (common ++ [j_args Gamma args F], C[^ args])) by reflexivity.
  rewrite application in row. injection row as <- <-.
  change (Forall (derivable Sigma) (common ++ [j_args Gamma args F])) in premises.
  apply Forall_app in premises as [shared _].
  eapply derive; [apply r_tm; reflexivity|exact shared].
Qed.

Definition constant_result_congruence_beta g A B F x :=
  let Fx := F[! [x]] in
  let body := eqT (wk_ty 2 B) (wk 2 Fx) (wk 1 F) in
  conb (ordinary_motive (ePt true g A x)) body (reflT B Fx).

Lemma constant_result_congruence_beta_from_typed Sigma Gamma g A B F x y p R :
  derivable Sigma (j_tm Gamma (square_result_congruence g A B F x y p) R) ->
  derivable Sigma (j_tm Gamma (constant_result_congruence_beta g A B F x)
    (eqT (eqT B (F[! [x]]) (F[! [x]]))
      (square_result_congruence g A B F x x (refl (inverse_hom g A) x))
      (reflT B (F[! [x]])))).
Proof.
  unfold square_result_congruence, constant_result_congruence_beta.
  intros typed.
  pose proof (equality_point_beta_from_application _ _ _ _ _ _ _ _ _ _ typed) as beta.
  unfold eq_point_data in beta.
  now rewrite EqualityCongruenceTyping.congruence_motive_instance in beta.
Qed.

Lemma constant_result_congruence_substitution rho g A B F x y p :
  sub rho (square_result_congruence g A B F x y p) =
  square_result_congruence g (sub_ty rho A) (sub_ty rho B) (sub (up_sub 1 rho) F)
    (sub rho x) (sub rho y) (sub rho p).
Proof.
  unfold square_result_congruence.
  rewrite SubstitutionContractions.substitute_con_syntax.
  cbn [motive_tel tel_size sub_args map sub_motive sub_tel tr_motive tr_tel].
  rewrite subst_eqT, subst_reflT, subst_wk_ty, sub_wk_ambient.
  rewrite (SourceSubstitution.sub_agree (wk 1 F) (up_sub 2 rho) (up_sub 1 (up_sub 1 rho)))
    by (intro i; symmetry; apply up_sub_nested).
  rewrite sub_wk_ambient, !subst_instantiated_source.
  reflexivity.
Qed.
