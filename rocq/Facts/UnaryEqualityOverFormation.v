(* Dependent base comparison above a unary cell field. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ArrowMoveScope ConeSubstitution ContractionReflexivityTyping
  EqualityTelescopeFormation GenericTemplateInstantiation NamedTermSubstitution PostcompositionSubstitution
  ReflexivityEquality ReflexivityTemplate RenamingSound RenamingSyntax ResultTypeFormation SourceSubstitution TypedRenaming
  UnaryPostWhiskSyntax UnaryPostWhiskTemplate UnaryPostWhiskTyping.
Import ListNotations.

Theorem unary_cell_over_formed Sigma Gamma W X B A p lambda :
  definitions_ok Sigma ->
  base_of (view A) = Some ([W],X) ->
  faces (view A) <> [] ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma lambda (ty_of (unary_post_result_hom B p (view A)))) ->
  let posted := followed A B p in
  derivable Sigma (j_ty (A :: Gamma)
    (eqT (ty_of (hom_of posted)) (term posted) (wk 1 lambda))).
Proof.
  intros checked based positive Wt Xt Bt pt At lt posted.
  assert (frame : derivable Sigma (j_ctx (A :: Gamma))) by now apply reflexivity_context_extend.
  pose proof (weaken_typed_term_aligned _ _ [A] _ _ checked frame Wt) as W'.
  pose proof (weaken_typed_term_aligned _ _ [A] _ _ checked frame Xt) as X'.
  pose proof (weaken_typed_term_aligned _ _ [A] _ _ checked frame Bt) as B'.
  pose proof (weaken_typed_term_aligned _ _ [A] _ _ checked frame pt) as p'.
  pose proof (weaken_typed_term_aligned _ _ [A] _ _ checked frame lt) as lambda'.
  pose proof (variable_derivable Sigma (A :: Gamma) 0 A frame eq_refl) as field.
  set (shift := fun i => var (1+i)).
  assert (view_shift : view (wk_ty 1 A) = sub_hom shift (view A)).
  { unfold wk_ty. now rewrite ren_ty_as_sub,view_substitution. }
  assert (new_base : base_of (view (wk_ty 1 A)) = Some ([wk 1 W],wk 1 X)).
  { unfold wk_ty. now rewrite view_ren_base,based. }
  assert (new_positive : faces (view (wk_ty 1 A)) <> []).
  { rewrite view_shift. destruct (view A) as [base gap [|[[k l] r] fs]]; [contradiction|discriminate]. }
  assert (typed : derivable Sigma (j_tm (A :: Gamma) (term posted) (ty_of (hom_of posted)))).
  { unfold posted,followed. now apply (unary_post_typed_cell Sigma (A :: Gamma) (wk 1 W) (wk 1 X)). }
  assert (output : ty_of (hom_of posted) = wk_ty 1 (ty_of (unary_post_result_hom B p (view A)))).
  { unfold posted,followed.
    rewrite unary_post_whisk_hom by exact new_positive.
    rewrite view_shift. unfold wk_ty. rewrite ren_ty_as_sub, <- ty_of_substitution. fold shift.
    rewrite unary_post_result_hom_substitution by (assumption || now rewrite based).
    unfold shift. now rewrite <- !wk_as_sub. }
  apply equality_type_formation_at_last_gap; [|exact typed|].
  - exact (Logic.proj2 (term_presupposition _ _ _ _ checked typed)).
  - now rewrite output.
Qed.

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
  intros checked all nonempty Wt Xt Bt pt H A At lt.
  assert (viewed : view A = H).
  { apply positive_view_ty_of. unfold H,dim. cbn [faces].
    destruct fs; [contradiction|cbn [length]; lia]. }
  apply (unary_cell_over_formed Sigma Gamma W X B A p lambda); try assumption;
    now rewrite viewed.
Qed.
