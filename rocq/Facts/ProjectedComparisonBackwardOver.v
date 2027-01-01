(* Compare the exact backward transport with the supplied over field. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution DiagonalComparedFields EqualityPathTransport
  Presupposition RelativeComparisonOverReadback RelativeTruncationComparisonStep ResultTypeFormation
  UnaryComparedFieldsCenter UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.
Local Opaque postc.

Section Comparison.
Context (W X B p : tm) (fs : list (kind * tm * tm)) (l r base f t sf st e s : tm).
Local Definition H := with_face (Hom (Some ([W],X)) 1 fs) Eq l r.
Local Definition J := relative_comparison_hom H f t.
Local Definition prescribed := relative_comparison_base B p H base f t sf st.
Local Definition C := UnaryComparedFieldsCenter.A W X fs l r.
Local Definition K := UnaryComparedFieldsCenter.Q W X B p fs l r.
Local Definition image := UnaryComparedFieldsCenter.image W X B p fs l r.
Local Definition T := cell Eq 1 K (image f) base.
Local Definition transported := UnaryComparedFieldsCenter.transported W X B p fs l r base f t st e.
Local Definition moved := relative_comparison_over_transport B p H base f t st e.
Local Definition transport_comparison := unary_compared_over_transport W X B p fs l r base f t st e.
Local Definition readback := relative_comparison_over_readback B p H base f t sf st e s.
Definition projected_comparison_backward_over :=
  equality_path_rebase true 1 T transported moved sf transport_comparison readback.

Theorem projected_comparison_backward_over_typed Sigma Gamma :
  definitions_ok Sigma ->
  Forall (fun face : kind * tm * tm => fst (fst face) = Eq) fs ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma base K) ->
  derivable Sigma (j_tm Gamma f C) ->
  derivable Sigma (j_tm Gamma t C) ->
  derivable Sigma (j_tm Gamma sf T) ->
  derivable Sigma (j_tm Gamma st (cell Eq 1 K (image t) base)) ->
  derivable Sigma (j_tm Gamma e (cell Eq 1 C f t)) ->
  derivable Sigma (j_tm Gamma s (diagonal_compared_over B p J prescribed e)) ->
  derivable Sigma (j_tm Gamma projected_comparison_backward_over (eqT T transported sf)).
Proof.
  intros checked all Wt Xt Bt pt bt ft tt sft stt et s_t.
  destruct (unary_compared_over_transport_typed W X B p fs l r base f t sf st e Sigma Gamma
    checked all Wt Xt Bt pt bt ft tt sft stt et) as [_ normal].
  assert (K_shape : ty_of (unary_post_result_hom B p H) = K).
  { unfold H,K,UnaryComparedFieldsCenter.Q. now rewrite unary_post_result_type_snoc. }
  assert (move_shape : moved = UnaryComparedFieldsCenter.native_move W X B p fs l r base f t st e).
  { unfold moved,relative_comparison_over_transport,RelativeComparisonOverReadback.K. now rewrite K_shape. }
  change (derivable Sigma (j_tm Gamma transport_comparison (eqT T transported
    (UnaryComparedFieldsCenter.native_move W X B p fs l r base f t st e)))) in normal.
  rewrite <- move_shape in normal.
  pose proof (relative_comparison_over_readback_typed B p H base f t sf st e s Sigma Gamma) as raw.
  change (definitions_ok Sigma ->
    derivable Sigma (j_tm Gamma sf (cell Eq 1 (ty_of (unary_post_result_hom B p H)) (image f) base)) ->
    derivable Sigma (j_tm Gamma st (cell Eq 1 (ty_of (unary_post_result_hom B p H)) (image t) base)) ->
    derivable Sigma (j_tm Gamma s (diagonal_compared_over B p J prescribed e)) ->
    derivable Sigma (j_tm Gamma readback (eqT
      (cell Eq 1 (ty_of (unary_post_result_hom B p H)) (image f) base) moved sf))) in raw.
  rewrite K_shape in raw.
  pose proof (raw checked sft stt s_t) as cap.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked sft)) as Tt.
  assert (T_shape : forall u v, eqT T u v = cell Eq 1 T u v).
  { intros. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ Tt). }
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 T)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  rewrite T_shape in normal,cap |- *.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked normal)))
    as [transported_t moved_t].
  exact (equality_path_rebase_typed Sigma Gamma true 1 T transported moved sf transport_comparison readback
    checked Tt gap transported_t moved_t sft normal cap).
Qed.
End Comparison.
