(* Literal ambient actions for endpoint transport and its normalization. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution EqualityActionComputation EqualityDifferenceReadback EqualityEndpointTransport
  EqualityPathTransport EqualityTargetTransportLaws NamedTermSubstitution RenamingSyntax SourceSubstitution
  StructureSourceSubstitution SubstitutionContractions.

Local Lemma reflexive_path_substitution rho g A t :
  sub rho (refl (inverse_hom g A) t) = refl (inverse_hom g (sub_ty rho A)) (sub rho t).
Proof. now rewrite ConeSubstitution.refl_hom_substitution, subst_inverse_hom. Qed.

Local Lemma transport_beta_substitution rho left g A u C base :
  sub rho (equality_point_transport_beta left g A u C base) =
  equality_point_transport_beta left g (sub_ty rho A) (sub rho u)
    (sub_ty (up_sub 1 rho) C) (sub rho base).
Proof.
  unfold equality_point_transport_beta.
  rewrite SubstitutionContractions.substitute_conb_syntax.
  change (conb (ordinary_motive (ePt left g (sub_ty rho A) (sub rho u)))
    (sub_ty (up_sub 2 rho) (wk_ty 1 C)) (sub rho base) =
    conb (ordinary_motive (ePt left g (sub_ty rho A) (sub rho u)))
      (wk_ty 1 (sub_ty (up_sub 1 rho) C)) (sub rho base)).
  rewrite (sub_ty_ext (wk_ty 1 C) (up_sub 2 rho) (up_sub 1 (up_sub 1 rho)))
    by (intro n; symmetry; apply up_sub_nested).
  now rewrite subst_wk_ty.
Qed.


Lemma equality_endpoint_transport_path_change_substitution rho g A x y u v l r f h c :
  sub rho (equality_endpoint_transport_path_change g A x y u v l r f h c) =
  equality_endpoint_transport_path_change g (sub_ty rho A) (sub rho x) (sub rho y) (sub rho u) (sub rho v)
    (sub rho l) (sub rho r) (sub rho f) (sub rho h) (sub rho c).
Proof.
  unfold equality_endpoint_transport_path_change.
  rewrite constant_result_congruence_substitution.
  unfold EqualityEndpointTransport.path_body.
  now rewrite equality_endpoint_transport_substitution, subst_wk_ty, !sub_wk_ambient.
Qed.

Local Lemma equality_endpoint_transport_change_substitution rho b g A x y u v p fixed l r c :
  sub rho (equality_endpoint_transport_change b g A x y u v p fixed l r c) =
  equality_endpoint_transport_change b g (sub_ty rho A) (sub rho x) (sub rho y) (sub rho u) (sub rho v)
    (sub rho p) (sub rho fixed) (sub rho l) (sub rho r) (sub rho c).
Proof.
  unfold equality_endpoint_transport_change.
  rewrite constant_result_congruence_substitution.
  unfold EqualityEndpointTransport.body, EqualityEndpointTransport.input.
  destruct b;
    now rewrite equality_endpoint_transport_substitution, subst_wk_ty, !sub_wk_ambient.
Qed.

Lemma equality_endpoint_transport_beta_substitution rho g A x y p :
  sub rho (equality_endpoint_transport_beta g A x y p) =
  equality_endpoint_transport_beta g (sub_ty rho A) (sub rho x) (sub rho y) (sub rho p).
Proof.
  unfold equality_endpoint_transport_beta, EqualityEndpointTransport.after,
    EqualityEndpointTransport.start_beta, EqualityEndpointTransport.end_beta, EqualityEndpointTransport.before,
    EqualityEndpointTransport.idx, EqualityEndpointTransport.idy.
  now rewrite equality_path_rebase_substitution, equality_endpoint_transport_substitution,
    !transport_beta_substitution, !target_transport_substitution, !eq_point_type_substitution,
    !reflexive_path_substitution.
Qed.

Lemma equality_endpoint_transport_beta_aligned_substitution rho g A u v path l r bl br :
  sub rho (equality_endpoint_transport_beta_aligned g A u v path l r bl br) =
  equality_endpoint_transport_beta_aligned g (sub_ty rho A) (sub rho u) (sub rho v)
    (sub rho path) (sub rho l) (sub rho r) (sub rho bl) (sub rho br).
Proof.
  unfold equality_endpoint_transport_beta_aligned, EqualityEndpointTransport.change_both,
    EqualityEndpointTransport.move_path, EqualityEndpointTransport.change_one, EqualityEndpointTransport.change_two,
    EqualityEndpointTransport.one_u, EqualityEndpointTransport.one_v.
  now rewrite !equality_path_rebase_substitution, !equality_endpoint_transport_substitution,
    !equality_endpoint_transport_change_substitution, equality_endpoint_transport_beta_substitution,
    !reflexive_path_substitution.
Qed.
