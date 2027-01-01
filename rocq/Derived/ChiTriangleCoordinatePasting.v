(* Paste the coordinate comparisons for a forward map and a reverse lift. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution ConeSubstitution CylinderEvaluationPostcomposition DirectedEndpointTransportLaws PasteSubstitution PostcompositionSubstitution Presupposition PullbackConeComparison RunSound
  SelfPullDataSubstitution SphereBridgeTyping SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.

Section Comparison.
Context (W P U X i b e f k j : tm).
Local Definition p0 := thenm W W X (thenm W P W i b) j.
Local Definition p1 := thenm W P X i (thenm P W X b j).
Local Definition p2 := thenm W P X i (thenm P U X e k).
Local Definition p3 := thenm W U X (thenm W P U i e) k.
Local Definition p4 := thenm W U X f k.
Local Definition coordinate_pasting beta_forward beta_reverse beta_final :=
  let right := term (postc (sphere_map_equation W U (thenm W P U i e) f beta_forward) X k) in
  glue (mH W X) [p0; p1; p2; p3; p4; j]
    [(0, 1, assoc3 W P W X i b j);
     (1, 2, wh W P X i (thenm P W X b j) (thenm P U X e k) beta_reverse);
     (3, 2, assoc3 W P U X i e k); (3, 4, right); (4, 5, beta_final)] 0 5.
End Comparison.

Local Lemma posted_equation_substitution sigma W U X a f k beta :
  sub sigma (term (postc (sphere_map_equation W U a f beta) X k)) =
  term (postc (sphere_map_equation (sub sigma W) (sub sigma U) (sub sigma a) (sub sigma f) (sub sigma beta))
    (sub sigma X) (sub sigma k)).
Proof.
  pose proof (f_equal term (postc_substitution sigma (Hm W U a f) beta X k ltac:(discriminate))) as comparison.
  now rewrite subst_hm in comparison.
Qed.

Local Lemma coordinate_pasting_substitution sigma W P U X i b e f k j bf br bj :
  sub sigma (coordinate_pasting W P U X i b e f k j bf br bj) =
  coordinate_pasting (sub sigma W) (sub sigma P) (sub sigma U) (sub sigma X)
    (sub sigma i) (sub sigma b) (sub sigma e) (sub sigma f) (sub sigma k) (sub sigma j)
    (sub sigma bf) (sub sigma br) (sub sigma bj).
Proof.
  unfold coordinate_pasting, p0, p1, p2, p3, p4. cbv zeta.
  rewrite subst_glue, subst_mH. cbn [sub_args map].
  now rewrite !subst_assoc3, !subst_wh, posted_equation_substitution, !subst_thenm.
Qed.

Local Definition frame := tel_ctx
  [star; star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 0); mapT (v 1) (v 2); mapT (v 0) (v 2);
   mapT (v 2) (v 3); mapT (v 0) (v 3);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 6)) (v 7);
   eqm (v 1) (v 3) (thenm (v 1) (v 0) (v 3) (v 5) (v 9)) (thenm (v 1) (v 2) (v 3) (v 6) (v 8));
   eqm (v 0) (v 3) (thenm (v 0) (v 2) (v 3) (v 7) (v 8)) (v 9)].
Local Definition template := coordinate_pasting (v 12) (v 11) (v 10) (v 9) (v 8) (v 7)
  (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Lemma template_typed : derivable [] (j_tm frame template
  (eqm (v 12) (v 9) (thenm (v 12) (v 12) (v 9) (thenm (v 12) (v 11) (v 12) (v 8) (v 7)) (v 3)) (v 3))).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 60 [] _ empty). vm_compute. reflexivity.
Qed.

Definition chi_triangle_coordinate_pasting W P U X i b e f k j beta_forward beta_reverse beta_final :=
  coordinate_pasting W P U X i b e f k j beta_forward beta_reverse beta_final.

Theorem chi_triangle_coordinate_pasting_typed Sigma Gamma W P U X i b e f k j beta_forward beta_reverse beta_final :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma P star) ->
  derivable Sigma (j_tm Gamma U star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma i (mapT W P)) -> derivable Sigma (j_tm Gamma b (mapT P W)) ->
  derivable Sigma (j_tm Gamma e (mapT P U)) -> derivable Sigma (j_tm Gamma f (mapT W U)) ->
  derivable Sigma (j_tm Gamma k (mapT U X)) -> derivable Sigma (j_tm Gamma j (mapT W X)) ->
  derivable Sigma (j_tm Gamma beta_forward (eqm W U (thenm W P U i e) f)) ->
  derivable Sigma (j_tm Gamma beta_reverse (eqm P X (thenm P W X b j) (thenm P U X e k))) ->
  derivable Sigma (j_tm Gamma beta_final (eqm W X (thenm W U X f k) j)) ->
  derivable Sigma (j_tm Gamma (chi_triangle_coordinate_pasting W P U X i b e f k j beta_forward beta_reverse beta_final)
    (eqm W X (thenm W W X (thenm W P W i b) j) j)).
Proof.
  intros registry W_type P_type U_type X_type i_type b_type e_type f_type k_type j_type left middle last.
  pose proof (derivable_registry_extension [] Sigma _ template_typed) as generic.
  set (args := [beta_final; beta_reverse; beta_forward; j; k; f; e; b; i; X; U; P; W]).
  assert (input : derivable Sigma (j_sub Gamma args frame)).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ generic)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input generic) as result.
  unfold template in result. rewrite coordinate_pasting_substitution, subst_eqm, !subst_thenm in result.
  exact result.
Qed.

(* The inverse of a five-edge path followed by its constituent edges. *)
Local Definition five_path W X a b c d e f p q r s t :=
  glue (mH W X) [a; b; c; d; e; f] [(0, 1, p); (1, 2, q); (3, 2, r); (3, 4, s); (4, 5, t)] 0 5.

Local Definition return_paste W X a b c d e f p q r s t back :=
  glue (mH W X) [f; a; b; c; d; e; f]
    [(0, 1, back); (1, 2, p); (2, 3, q); (4, 3, r); (4, 5, s); (5, 6, t)] 0 6.

Local Definition regrouped_paste W X a b c d e f p q r s t back :=
  let tail := glue (mH W X) [c; d; e; f] [(1, 0, r); (1, 2, s); (2, 3, t)] 0 3 in
  four_endpoint_paths W X f c b a f tail q p back.

Local Definition return_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 2) (v 3); eqm (v 0) (v 1) (v 3) (v 4); eqm (v 0) (v 1) (v 5) (v 4);
   eqm (v 0) (v 1) (v 5) (v 6); eqm (v 0) (v 1) (v 6) (v 7)].
Local Definition return_comparison_type W X a b c d e f p q r s t :=
  eqq W X f f
    (return_paste W X a b c d e f p q r s t (reverse_map_equality W X a f (five_path W X a b c d e f p q r s t)))
    (reflT (mapT W X) f).
Local Definition return_comparison W X a b c d e f p q r s t :=
  gencoh return_parameters
    (return_comparison_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12))
    [W; X; a; b; c; d; e; f; p; q; r; s; t].

Local Definition regrouping_type W X a b c d e f p q r s t :=
  let back := reverse_map_equality W X a f (five_path W X a b c d e f p q r s t) in
  eqq W X f f (regrouped_paste W X a b c d e f p q r s t back)
    (return_paste W X a b c d e f p q r s t back).
Local Definition regrouping W X a b c d e f p q r s t :=
  gencoh return_parameters
    (regrouping_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12))
    [W; X; a; b; c; d; e; f; p; q; r; s; t].

(* Both groups of four transports retain their original unit paths. *)
Local Definition operational_paste W A E f m into x0 x1 x3 x4 out l p r q s back :=
  let x2 := thenm W A E f m in
  let early := four_endpoint_paths W E into into x4 x3 x2 (reflT (mapT W E) into) l p (reverse_map_equality W E x3 x2 r) in
  let late := four_endpoint_paths W E x2 x2 x1 x0 out (wh W A E f m m (reflT (mapT A E) m)) q s back in
  cylinder_endpoint_chain W E out x2 into late early.

Local Definition operational_comparison_type W A E f m into x0 x1 x3 x4 out l p r q s back :=
  let x2 := thenm W A E f m in
  let tail := glue (mH W E) [x2; x3; x4; into] [(1, 0, r); (1, 2, p); (2, 3, l)] 0 3 in
  eqq W E out into (operational_paste W A E f m into x0 x1 x3 x4 out l p r q s back)
    (four_endpoint_paths W E into x2 x1 x0 out tail q s back).
Local Definition operational_parameters :=
  [star; star; star; mapT (v 0) (v 1); mapT (v 1) (v 2);
   mapT (v 0) (v 2); mapT (v 0) (v 2); mapT (v 0) (v 2); mapT (v 0) (v 2); mapT (v 0) (v 2); mapT (v 0) (v 2);
   eqm (v 0) (v 2) (v 9) (v 5); eqm (v 0) (v 2) (v 8) (v 9);
   eqm (v 0) (v 2) (v 8) (thenm (v 0) (v 1) (v 2) (v 3) (v 4));
   eqm (v 0) (v 2) (v 7) (thenm (v 0) (v 1) (v 2) (v 3) (v 4));
   eqm (v 0) (v 2) (v 6) (v 7); eqm (v 0) (v 2) (v 10) (v 6)].
Local Definition compare_operational W A E f m into x0 x1 x3 x4 out l p r q s back :=
  gencoh operational_parameters
    (operational_comparison_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10)
      (v 11) (v 12) (v 13) (v 14) (v 15) (v 16))
    [W; A; E; f; m; into; x0; x1; x3; x4; out; l; p; r; q; s; back].

Section Return.
Context (W P U X i b e f k j : tm).

Local Definition x0 := p0 W P X i b j.
Local Definition x1 := p1 W P X i b j.
Local Definition x2 := p2 W P U X i e k.
Local Definition x3 := p3 W P U X i e k.
Local Definition x4 := p4 W U X f k.
Local Definition step0 := assoc3 W P W X i b j.
Local Definition step1 beta_reverse := wh W P X i (thenm P W X b j) (thenm P U X e k) beta_reverse.
Local Definition step2 := assoc3 W P U X i e k.
Local Definition step3 beta_forward :=
  term (postc (sphere_map_equation W U (thenm W P U i e) f beta_forward) X k).

Definition chi_triangle_coordinate_return_paste beta_forward beta_reverse beta_final :=
  let outward := chi_triangle_coordinate_pasting W P U X i b e f k j beta_forward beta_reverse beta_final in
  return_paste W X x0 x1 x2 x3 x4 j step0 (step1 beta_reverse) step2 (step3 beta_forward) beta_final
    (reverse_map_equality W X x0 j outward).
Definition chi_triangle_coordinate_regrouped_paste beta_forward beta_reverse beta_final :=
  let outward := chi_triangle_coordinate_pasting W P U X i b e f k j beta_forward beta_reverse beta_final in
  regrouped_paste W X x0 x1 x2 x3 x4 j step0 (step1 beta_reverse) step2 (step3 beta_forward) beta_final
    (reverse_map_equality W X x0 j outward).

Local Definition coordinate_return beta_forward beta_reverse beta_final :=
  return_comparison W X x0 x1 x2 x3 x4 j step0 (step1 beta_reverse) step2 (step3 beta_forward) beta_final.
Local Definition coordinate_regrouped_return beta_forward beta_reverse beta_final :=
  PullbackConeComparison.square_chain W X j j
    (chi_triangle_coordinate_regrouped_paste beta_forward beta_reverse beta_final)
    (chi_triangle_coordinate_return_paste beta_forward beta_reverse beta_final) (reflT (mapT W X) j)
    (regrouping W X x0 x1 x2 x3 x4 j step0 (step1 beta_reverse) step2 (step3 beta_forward) beta_final)
    (coordinate_return beta_forward beta_reverse beta_final).
Definition chi_triangle_coordinate_operational_paste beta_forward beta_reverse beta_final :=
  let outward := chi_triangle_coordinate_pasting W P U X i b e f k j beta_forward beta_reverse beta_final in
  operational_paste W P X i (thenm P U X e k) j x0 x1 x3 x4 j beta_final (step3 beta_forward) step2 (step1 beta_reverse)
    step0 (reverse_map_equality W X x0 j outward).
Local Definition coordinate_operational_return beta_forward beta_reverse beta_final :=
  let outward := chi_triangle_coordinate_pasting W P U X i b e f k j beta_forward beta_reverse beta_final in
  let regroup :=
    compare_operational W P X i (thenm P U X e k) j x0 x1 x3 x4 j beta_final (step3 beta_forward) step2 (step1 beta_reverse)
      step0 (reverse_map_equality W X x0 j outward) in
  PullbackConeComparison.square_chain W X j j
    (chi_triangle_coordinate_operational_paste beta_forward beta_reverse beta_final)
    (chi_triangle_coordinate_regrouped_paste beta_forward beta_reverse beta_final) (reflT (mapT W X) j)
    regroup (coordinate_regrouped_return beta_forward beta_reverse beta_final).
End Return.

Local Definition return_type :=
  eqq (v 12) (v 9) (v 3) (v 3)
    (chi_triangle_coordinate_return_paste (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3)
      (v 2) (v 1) (v 0)) (reflT (mapT (v 12) (v 9)) (v 3)).
Local Definition return_template :=
  coordinate_return (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).

Local Definition regrouped_type :=
  eqq (v 12) (v 9) (v 3) (v 3)
    (chi_triangle_coordinate_regrouped_paste (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3)
      (v 2) (v 1) (v 0)) (reflT (mapT (v 12) (v 9)) (v 3)).
Local Definition regrouped_template :=
  coordinate_regrouped_return (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).

Local Definition operational_type :=
  eqq (v 12) (v 9) (v 3) (v 3)
    (chi_triangle_coordinate_operational_paste (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3)
      (v 2) (v 1) (v 0)) (reflT (mapT (v 12) (v 9)) (v 3)).
Local Definition operational_template :=
  coordinate_operational_return (v 12) (v 11) (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).

Local Lemma return_template_typed : derivable [] (j_tm frame return_template return_type).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 80 [] _ empty). vm_compute. reflexivity.
Qed.

Local Lemma regrouped_template_typed : derivable [] (j_tm frame regrouped_template regrouped_type).
Proof.
  pose proof (term_context _ _ _ _ return_template_typed) as frame_typed.
  unfold regrouped_type, regrouped_template, coordinate_regrouped_return.
  eapply PullbackConeComparison.square_chain_typed.
  9: exact return_template_typed.
  all: apply (run_at_sound [] 84 90 _ _ frame_typed); vm_compute; reflexivity.
Qed.

Local Lemma operational_template_typed : derivable [] (j_tm frame operational_template operational_type).
Proof.
  pose proof (term_context _ _ _ _ return_template_typed) as frame_typed.
  unfold operational_type, operational_template, coordinate_operational_return.
  eapply PullbackConeComparison.square_chain_typed.
  9: exact regrouped_template_typed.
  all: apply (run_at_sound [] 84 90 _ _ frame_typed); vm_compute; reflexivity.
Qed.

Definition chi_triangle_coordinate_return W P U X i b e f k j beta_forward beta_reverse beta_final :=
  return_template[! [beta_final; beta_reverse; beta_forward; j; k; f; e; b; i; X; U; P; W]].

Local Lemma return_type_instance W P U X i b e f k j beta_forward beta_reverse beta_final :
  return_type[^ [beta_final; beta_reverse; beta_forward; j; k; f; e; b; i; X; U; P; W]] =
  eqq W X j j (chi_triangle_coordinate_return_paste W P U X i b e f k j beta_forward beta_reverse beta_final)
    (reflT (mapT W X) j).
Proof.
  unfold return_type, chi_triangle_coordinate_return_paste, return_paste, x0, x1, x2, x3, x4,
    step0, step1, step2, step3, p0, p1, p2, p3, p4, chi_triangle_coordinate_pasting.
  cbv zeta.
  rewrite subst_eqq, subst_reflT, subst_glue, subst_mH.
  cbn [sub_args map].
  with_strategy opaque [thenm glue postc assoc3 wh]
    rewrite reverse_map_equality_substitution, coordinate_pasting_substitution,
      !subst_assoc3, !subst_wh, posted_equation_substitution, !subst_thenm.
  reflexivity.
Qed.

Definition chi_triangle_coordinate_regrouped_return W P U X i b e f k j beta_forward beta_reverse beta_final :=
  regrouped_template[! [beta_final; beta_reverse; beta_forward; j; k; f; e; b; i; X; U; P; W]].

Local Lemma regrouped_type_instance W P U X i b e f k j beta_forward beta_reverse beta_final :
  regrouped_type[^ [beta_final; beta_reverse; beta_forward; j; k; f; e; b; i; X; U; P; W]] =
  eqq W X j j (chi_triangle_coordinate_regrouped_paste W P U X i b e f k j beta_forward beta_reverse beta_final)
    (reflT (mapT W X) j).
Proof.
  unfold regrouped_type, chi_triangle_coordinate_regrouped_paste, regrouped_paste, four_endpoint_paths, x0, x1, x2, x3, x4,
    step0, step1, step2, step3, p0, p1, p2, p3, p4, chi_triangle_coordinate_pasting.
  cbv zeta.
  rewrite subst_eqq, subst_reflT, !subst_glue, !subst_mH.
  cbn [sub_args map].
  rewrite subst_glue, subst_mH.
  cbn [sub_args map].
  with_strategy opaque [thenm glue postc assoc3 wh]
    rewrite reverse_map_equality_substitution, coordinate_pasting_substitution,
      !subst_assoc3, !subst_wh, posted_equation_substitution, !subst_thenm.
  reflexivity.
Qed.

Definition chi_triangle_coordinate_operational_return W P U X i b e f k j beta_forward beta_reverse beta_final :=
  operational_template[! [beta_final; beta_reverse; beta_forward; j; k; f; e; b; i; X; U; P; W]].

Local Lemma operational_type_instance W P U X i b e f k j beta_forward beta_reverse beta_final :
  operational_type[^ [beta_final; beta_reverse; beta_forward; j; k; f; e; b; i; X; U; P; W]] =
  eqq W X j j (chi_triangle_coordinate_operational_paste W P U X i b e f k j beta_forward beta_reverse beta_final)
    (reflT (mapT W X) j).
Proof.
  unfold operational_type, chi_triangle_coordinate_operational_paste, operational_paste, cylinder_endpoint_chain,
    four_endpoint_paths, x0, x1, x3, x4, step0, step1, step2, step3, p0, p1, p3, p4, chi_triangle_coordinate_pasting.
  cbv zeta.
  rewrite subst_eqq, subst_reflT, subst_glue, subst_mH.
  cbn [sub_args map].
  rewrite !subst_glue, !subst_mH.
  cbn [sub_args map].
  with_strategy opaque [thenm glue postc assoc3 wh]
    rewrite !reverse_map_equality_substitution, coordinate_pasting_substitution,
      !subst_assoc3, !subst_wh, posted_equation_substitution, !subst_reflT, !subst_thenm.
  reflexivity.
Qed.

Theorem chi_triangle_coordinate_returns_typed Sigma Gamma W P U X i b e f k j beta_forward beta_reverse beta_final :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma P star) ->
  derivable Sigma (j_tm Gamma U star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma i (mapT W P)) -> derivable Sigma (j_tm Gamma b (mapT P W)) ->
  derivable Sigma (j_tm Gamma e (mapT P U)) -> derivable Sigma (j_tm Gamma f (mapT W U)) ->
  derivable Sigma (j_tm Gamma k (mapT U X)) -> derivable Sigma (j_tm Gamma j (mapT W X)) ->
  derivable Sigma (j_tm Gamma beta_forward (eqm W U (thenm W P U i e) f)) ->
  derivable Sigma (j_tm Gamma beta_reverse (eqm P X (thenm P W X b j) (thenm P U X e k))) ->
  derivable Sigma (j_tm Gamma beta_final (eqm W X (thenm W U X f k) j)) ->
  derivable Sigma (j_tm Gamma (chi_triangle_coordinate_return W P U X i b e f k j beta_forward beta_reverse beta_final)
    (eqq W X j j (chi_triangle_coordinate_return_paste W P U X i b e f k j beta_forward beta_reverse beta_final)
      (reflT (mapT W X) j))) /\
  derivable Sigma (j_tm Gamma (chi_triangle_coordinate_regrouped_return W P U X i b e f k j beta_forward beta_reverse beta_final)
    (eqq W X j j (chi_triangle_coordinate_regrouped_paste W P U X i b e f k j beta_forward beta_reverse beta_final)
      (reflT (mapT W X) j))) /\
  derivable Sigma (j_tm Gamma (chi_triangle_coordinate_operational_return W P U X i b e f k j beta_forward beta_reverse beta_final)
    (eqq W X j j (chi_triangle_coordinate_operational_paste W P U X i b e f k j beta_forward beta_reverse beta_final)
      (reflT (mapT W X) j))).
Proof.
  intros registry W_type P_type U_type X_type i_type b_type e_type f_type k_type j_type left middle last.
  pose proof (derivable_registry_extension [] Sigma _ return_template_typed) as generic.
  set (args := [beta_final; beta_reverse; beta_forward; j; k; f; e; b; i; X; U; P; W]).
  assert (input : derivable Sigma (j_sub Gamma args frame)).
  { apply substitution_iff. split; [exact (term_context _ _ _ _ generic)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input generic) as result.
  split.
  - unfold args in result. now rewrite return_type_instance in result.
  - split.
    + pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input
        (derivable_registry_extension [] Sigma _ regrouped_template_typed)) as regrouped.
      unfold args in regrouped. now rewrite regrouped_type_instance in regrouped.
    + pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input
        (derivable_registry_extension [] Sigma _ operational_template_typed)) as operational.
      unfold args in operational. now rewrite operational_type_instance in operational.
Qed.
