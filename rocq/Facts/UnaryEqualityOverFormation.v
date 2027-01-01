(* Dependent base comparison above a unary equality field. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ContractionReflexivityTyping
  EqualityTelescopeFormation GenericTemplateInstantiation NamedTermSubstitution PostcompositionSubstitution
  ReflexivityEquality ReflexivityTemplate RenamingSound RenamingSyntax ResultTypeFormation SourceSubstitution TypedRenaming
  UnaryPostWhiskSyntax UnaryPostWhiskTemplate UnaryPostWhiskTyping.
Import ListNotations.

Theorem unary_equality_over_formed Sigma Gamma W X B g fs p lambda :
  definitions_ok Sigma ->
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) fs ->
  fs <> [] ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  let H := Hom (Some ([W],X)) g fs in let A := ty_of H in
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma lambda (ty_of (unary_post_result_hom B p H))) ->
  let posted := followed A B p in
  derivable Sigma (j_ty (A :: Gamma)
    (eqT (ty_of (hom_of posted)) (term posted) (wk 1 lambda))).
Proof.
  intros checked all nonempty W_type X_type B_type p_type H A A_type lambda_type posted.
  assert (frame : derivable Sigma (j_ctx (A :: Gamma))) by now apply reflexivity_context_extend.
  pose proof (weaken_typed_term_aligned _ _ [A] _ _ checked frame W_type) as W'.
  pose proof (weaken_typed_term_aligned _ _ [A] _ _ checked frame X_type) as X'.
  pose proof (weaken_typed_term_aligned _ _ [A] _ _ checked frame B_type) as B'.
  pose proof (weaken_typed_term_aligned _ _ [A] _ _ checked frame p_type) as p'.
  pose proof (weaken_typed_term_aligned _ _ [A] _ _ checked frame lambda_type) as lambda'.
  pose proof (variable_derivable Sigma (A :: Gamma) 0 A frame eq_refl) as field.
  set (f := fun i => var (1 + i)).
  set (G := sub_hom f H).
  assert (weakened : wk_ty 1 A = ty_of G).
  { unfold A, G, f, wk_ty. now rewrite ren_ty_as_sub, ty_of_substitution. }
  assert (positive : view (wk_ty 1 A) = G).
  { unfold wk_ty, A, G, f. rewrite ren_ty_as_sub, view_substitution.
    assert (view_H : view (ty_of H) = H).
    { apply positive_view_ty_of. unfold H, dim. cbn [faces]. destruct fs; [contradiction|cbn [length]; lia]. }
    now rewrite view_H. }
  assert (G_shape : G = Hom (Some ([wk 1 W], wk 1 X)) g
    (map (fun '(k,t,u) => (k,sub f t,sub f u)) fs)).
  { unfold G, H, sub_hom. cbn [base_of gap_of faces option_map sub_args map].
    unfold f. now rewrite !wk_as_sub. }
  assert (all' : Forall (fun face : kind * tm * tm => fst (fst face) = Eq)
    (map (fun '(k,t,u) => (k,sub f t,sub f u)) fs)).
  { apply Forall_map. eapply Forall_impl; [|exact all].
    now intros [[k t] u]. }
  assert (nonempty' : faces G <> []).
  { rewrite G_shape. destruct fs; [contradiction|discriminate]. }
  assert (typed : derivable Sigma (j_tm (A :: Gamma) (term posted) (ty_of (hom_of posted)))).
  { unfold posted, followed. rewrite positive.
    rewrite weakened in field. rewrite G_shape in field |- *.
    exact (unary_equality_postcomposition_typed Sigma (A :: Gamma) _ _ _ g _ _ _
      checked all' nonempty' W' X' B' p' field). }
  assert (output : ty_of (hom_of posted) = wk_ty 1 (ty_of (unary_post_result_hom B p H))).
  { unfold posted, followed. rewrite positive.
    rewrite unary_post_whisk_hom by exact nonempty'.
    unfold wk_ty. rewrite ren_ty_as_sub, <- ty_of_substitution. fold f.
    rewrite unary_post_result_hom_substitution by (assumption || discriminate).
    unfold f. now rewrite <- !wk_as_sub. }
  apply equality_type_formation_at_last_gap; [|exact typed|].
  - exact (Logic.proj2 (term_presupposition _ _ _ _ checked typed)).
  - now rewrite output.
Qed.
