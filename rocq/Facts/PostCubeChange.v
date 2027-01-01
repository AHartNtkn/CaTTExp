(* Native posting of a change of cubes on the same globular boundary. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping EqualityPathTransport PostCubeReflexivity PostUnaryCube
  PostUnaryEqComparison Presupposition ResultTypeFormation UnaryPostWhiskSyntax UnaryPostWhiskTemplate UnaryPostWhiskTyping.
Import ListNotations.
Local Opaque postc.

Section Change.
Context (W X B p a b x y e f : tm).
Local Definition H := Hom (Some ([W],X)) 1 [(Eq,a,b);(Eq,x,y);(Eq,e,f)].
Local Definition P := ty_of H.
Local Definition Q := eqT (ty_of (hom_of (post_unary_eq_comparison W X B a b x y e p)))
  (term (post_unary_eq_comparison W X B a b x y e p))
  (term (post_unary_eq_comparison W X B a b x y f p)).
Local Definition image c := term (post_unary_cube W X B a b x y e f c p).

Definition post_cube_change c d alpha :=
  term (postc (Cel (with_face H Eq c d) alpha) B p).

Theorem post_cube_change_typed Sigma Gamma c d alpha :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma alpha (eqT P c d)) ->
  derivable Sigma (j_tm Gamma (post_cube_change c d alpha) (cell Eq 1 Q (image c) (image d))).
Proof.
  intros checked Wt Xt Bt pt alpha_type.
  pose proof (unary_equality_postcomposition_typed Sigma Gamma W X B 1
    (faces (with_face H Eq c d)) p alpha checked ltac:(repeat constructor) ltac:(discriminate)
    Wt Xt Bt pt alpha_type) as result.
  cbv zeta in result.
  change (derivable Sigma (j_tm Gamma (post_cube_change c d alpha)
    (ty_of (hom_of (postc (Cel (with_face H Eq c d) alpha) B p))))) in result.
  rewrite unary_post_whisk_hom, unary_post_result_type_snoc in result by discriminate.
  pose proof (post_unary_cube_type W X B a b x y e f c p) as boundary.
  change (ty_of (hom_of (postc (Cel H c) B p)) = Q) in boundary.
  rewrite unary_post_whisk_hom in boundary by discriminate.
  now rewrite boundary in result.
Qed.
End Change.

Section Loop.
Context (W X B p a b x y e c alpha : tm).
Local Definition A := eqq W X a b x y.
Local Definition D := eqT A e e.
Local Definition posted := post_unary_eq_comparison W X B a b x y e p.
Local Definition A' := ty_of (hom_of posted).
Local Definition e' := term posted.
Local Definition D' := eqT A' e' e'.
Local Definition posted_loop h := term (post_unary_cube W X B a b x y e e h p).
Definition post_cube_change_to_identity :=
  equality_path_rebase true 1 D' (posted_loop c) (posted_loop (reflT A e)) (reflT A' e')
    (post_cube_change W X B p a b x y e e c (reflT A e) alpha)
    (post_cube_reflexivity W X B p a b x y e).

Theorem post_cube_change_to_identity_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma x (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma y (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma e A) ->
  derivable Sigma (j_tm Gamma alpha (eqT D c (reflT A e))) ->
  derivable Sigma (j_tm Gamma post_cube_change_to_identity (cell Eq 1 D' (posted_loop c) (reflT A' e'))).
Proof.
  intros checked Wt Xt Bt pt at' bt xt yt et alpha_type.
  pose proof (post_cube_change_typed W X B p a b x y e e Sigma Gamma c (reflT A e) alpha
    checked Wt Xt Bt pt alpha_type) as native_change.
  pose proof (post_cube_reflexivity_typed Sigma Gamma W X B p a b x y e
    Wt Xt Bt pt at' bt xt yt et) as native_beta.
  fold A' e' D' posted_loop in native_change.
  unfold post_cube_reflexivity_type in native_beta. cbv zeta in native_beta.
  unfold DiagonalRetractionPasting.post in native_beta.
  rewrite <- (post_unary_eq_comparison_type W X B a b x y e p) in native_beta.
  fold A' e' D' posted_loop in native_beta.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked native_change)) as change_type.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ change_type)
    as (D_type & source_type & center_type & gap).
  rewrite (formed_higher_equality_type Sigma Gamma 1 A' e' e' _ _ D_type) in native_beta.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked native_beta))) as (_ & _ & target_type & _).
  unfold post_cube_change_to_identity.
  apply equality_path_rebase_typed; try assumption.
  eapply derive; [apply r_side|constructor]. exact gap.
Qed.
End Loop.
