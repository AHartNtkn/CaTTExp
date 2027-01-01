From CaTTExp.Derived Require Import ChiRightPrefixTransportTyping.
(* The reverse prefix comparison is the inverse transport of the forward one. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import EqualityTelescopeFormation FibrationUnaryWhiskering ProductProjectionTyping Presupposition PullbackLiftTotalArrow
  ResultTypeFormation SelfPullSupportingCoherences TermFormation TypedRenaming UnaryMapEquations.
From CaTTExp.Derived Require Import ChiRestrictionEquation ChiRightReturnFields ChiRightUnrestriction
  ChiTriangleTransportCancellation.
Import ListNotations.
Local Abbreviation v := var.
(* Keep the shared compositions intact when comparing the two prefix paths. *)
Local Strategy 1000 [thenm postc glue PullbackLiftTotalArrow.move_lift_leg pre_lift_cell assoc3].

Section Prefix.
Context (variance : sign) (side : side) (W V T E t h u u' ell : tm).
Local Definition s := thenm W V T t h.
Local Definition source q := thenm W T E s q.
Local Definition target q := thenm W V E t (thenm V T E h q).
Local Definition assoc q := assoc3 W V T E t h q.
Local Definition back q := ChiRightReturnFields.back W T E s q (target q) (assoc q).
Local Abbreviation orig := (ChiRightUnrestriction.original_prefix variance side W T E u u' ell s).
Local Abbreviation rest := (ChiRightUnrestriction.restricted_prefix variance side W V T E t h u u' ell).
Local Abbreviation forward := (ChiRestrictionEquation.chi_precompose_comparison variance side W V T E t h u u' ell).
Local Abbreviation actual := (ChiRightUnrestriction.prefix_readout variance side W V T E t h u u' ell s (reflT (mapT W T) s)).

Definition inverse_right_prefix :=
  reverse_transport_readout variance side W E (source u) (source u') (target u) (target u')
    (back u) (back u') (assoc u) (assoc u') rest orig forward
    (ChiRightReturnFields.source_loop W T E s u (target u) (assoc u))
    (ChiRightReturnFields.source_loop W T E s u' (target u') (assoc u')).

Definition right_prefix_return_type :=
  eqT (moved_prefix_equality variance side W E (source u) (source u') (target u) (target u')
    (back u) (back u') orig rest) actual inverse_right_prefix.
Local Lemma right_prefix_return_type_formed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma t (mapT W V)) -> derivable Sigma (j_tm Gamma h (mapT V T)) ->
  derivable Sigma (j_tm Gamma u (mapT T E)) -> derivable Sigma (j_tm Gamma u' (mapT T E)) ->
  derivable Sigma (j_tm Gamma ell (arrv variance side T E u u')) ->
  derivable Sigma (j_ty Gamma right_prefix_return_type).
Proof.
  intros registry W_type V_type T_type E_type t_type h_type u_type u'_type ell_type.
  pose proof (thenm_typed Sigma Gamma W V T t h W_type V_type T_type t_type h_type) as s_type.
  pose proof (fun q H => thenm_typed Sigma Gamma V T E h q V_type T_type E_type h_type H) as nested.
  pose proof (fun q H => thenm_typed Sigma Gamma W V E t _ W_type V_type E_type t_type (nested q H)) as target_type.
  pose proof (fun q H => thenm_typed Sigma Gamma W T E s q W_type T_type E_type s_type H) as source_type.
  pose proof (fun q H => assoc3_typed Sigma Gamma W V T E t h q W_type V_type T_type E_type t_type h_type H)
    as assoc_type.
  pose proof (fun q H => ChiRightReturnFields.back_typed Sigma Gamma W T E s q (target q) (assoc q)
    registry W_type T_type E_type s_type H (target_type q H) (assoc_type q H)) as back_type.
  pose proof (fun q H => ChiRightReturnFields.source_loop_typed Sigma Gamma W T E s q (target q) (assoc q)
    W_type T_type E_type s_type H (target_type q H) (assoc_type q H)) as cancel_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side V T E h u u' ell
    registry V_type T_type E_type h_type u_type u'_type ell_type) as inner_type.
  pose proof (pre_lift_cell_typed Sigma Gamma variance side W V E t _ _ _
    registry W_type V_type E_type t_type (nested u u_type) (nested u' u'_type) inner_type) as rest_type.
  pose proof (ChiRightPrefixTransportTyping.right_precompose_prefix_typed Sigma Gamma variance side W V T E t h u u' ell
    W_type V_type T_type E_type t_type h_type u_type u'_type ell_type) as forward_type.
  assert (inverse_type : derivable Sigma (j_tm Gamma inverse_right_prefix
    (moved_prefix_equality variance side W E (source u) (source u') (target u) (target u')
      (back u) (back u') orig rest))).
  {
    unfold inverse_right_prefix, moved_prefix_equality.
    apply reverse_transport_readout_typed.
    - exact registry.
    - exact W_type.
    - exact E_type.
    - exact (source_type u u_type).
    - exact (source_type u' u'_type).
    - exact (target_type u u_type).
    - exact (target_type u' u'_type).
    - exact (back_type u u_type).
    - exact (back_type u' u'_type).
    - exact (assoc_type u u_type).
    - exact (assoc_type u' u'_type).
    - exact rest_type.
    - unfold ChiRestrictionEquation.precompose_type, moved_prefix_equality, ChiRestrictionEquation.move,
        ChiRestrictionEquation.pre_cell in forward_type.
      cbv beta zeta in forward_type.
      unfold ChiTriangleTransportCancellation.preimage, ChiRightUnrestriction.restricted_prefix, ChiRightUnrestriction.restricted_arrow,
        ChiRightUnrestriction.restricted, ChiRightUnrestriction.original_prefix, target, source, s, assoc.
      exact forward_type.
    - pose proof (cancel_type u u_type) as cancelled.
      unfold ChiTriangleTransportCancellation.source_return, ChiRightReturnFields.source_loop_type in *.
      exact cancelled.
    - pose proof (cancel_type u' u'_type) as cancelled.
      unfold ChiTriangleTransportCancellation.target_return, ChiRightReturnFields.source_loop_type in *.
      exact cancelled.
  }
  pose proof (ChiRightUnrestriction.prefix_readout_typed Sigma Gamma variance side W V T E t h u u' ell
    s (reflT (mapT W T) s) registry W_type V_type T_type E_type t_type h_type u_type u'_type ell_type s_type
    (unary_map_refl_typed Sigma Gamma W T s W_type T_type s_type)) as actual_type.
  exact (equality_type_formation_at_last_gap Sigma Gamma _ _ _
    (Logic.proj2 (term_presupposition _ _ _ _ registry actual_type)) actual_type inverse_type).
Qed.

End Prefix.

Local Definition parameters := ChiRestrictionEquation.precompose_parameters.
Definition right_prefix_return variance side W V T E t h u u' ell :=
  coh (tel_ctx (parameters variance side))
    (right_prefix_return_type variance side (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0))
    [ell; u'; u; h; t; E; T; V; W].

Local Definition frame variance side := tel_ctx (parameters variance side).
Local Definition result_type variance side :=
  right_prefix_return_type variance side (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Definition result_formation variance side := j_ty (frame variance side) (result_type variance side).
Local Lemma prefix_result_formed variance side : derivable [] (result_formation variance side).
Proof.
  pose proof (right_precompose_context_formed variance side) as context.
  unfold result_formation, result_type.
  apply right_prefix_return_type_formed; [constructor|..].
  all: lazymatch goal with |- derivable [] (j_tm ?G (var ?i) _) =>
    pose proof (variable_derivable [] G i _ context eq_refl) as located;
    first [exact located | destruct variance, side; exact located]
  end.
Qed.
