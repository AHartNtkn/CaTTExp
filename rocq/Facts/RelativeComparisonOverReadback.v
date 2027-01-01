(* Read a projected comparison's over witness as a transport equation
   in the posted boundary, at any equality depth. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ContractionReflexivityTyping DiagonalComparedFields EqualityDifferenceReadback
  EqualityPathTransport Presupposition RelativeTruncationComparisonStep ResultTypeFormation UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Local Opaque postc.

Section Readback.
Context (B p : tm) (H : hom) (prescribed e f r s c constraint : tm).
Local Definition g := unary_post_gap H.
Local Definition K := ty_of (unary_post_result_hom B p H).
Local Definition image t := term (postc (Cel H t) B p).
Local Definition edge := relative_comparison_hom H e f.
Local Definition base := relative_comparison_base B p H prescribed e f r s.
Local Definition posted := term (postc (Cel edge c) B p).
Local Definition source := cell Eq g K (image e) (image f).
Local Definition target := cell Eq g K (image e) prescribed.
Definition relative_comparison_over_transport :=
  target_transport g K (image e) (image f) prescribed posted s.
Definition relative_comparison_over_readback :=
  transport_from_difference g K (image e) (image f) prescribed r s posted constraint.

Theorem relative_comparison_over_readback_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma r target) ->
  derivable Sigma (j_tm Gamma s (cell Eq g K (image f) prescribed)) ->
  derivable Sigma (j_tm Gamma constraint (diagonal_compared_over B p edge base c)) ->
  derivable Sigma (j_tm Gamma relative_comparison_over_readback
    (eqT target relative_comparison_over_transport r)).
Proof.
  intros checked rt st ct.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked rt))) as (Kt & et & pt & side).
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ checked st))) as (_ & ft & _ & _).
  assert (gap : derivable Sigma (j_side (s_gap Eq g K))).
  { eapply derive; [apply r_side|constructor]. exact side. }
  assert (source_t : derivable Sigma (j_ty Gamma source)).
  { apply reflexivity_cell_formation; assumption. }
  assert (form : ty_of (unary_post_result_hom B p edge) = source).
  { unfold edge, relative_comparison_hom. rewrite unary_post_result_type_snoc. reflexivity. }
  unfold diagonal_compared_over in ct. rewrite form in ct. fold posted in ct.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ct)) as app_type.
  rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ source_t) in app_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ app_type) as [posted_t _].
  exact (transport_from_difference_typed g K (image e) (image f) prescribed r s Sigma Gamma posted constraint
    checked Kt gap et ft pt rt st posted_t ct).
Qed.
End Readback.
