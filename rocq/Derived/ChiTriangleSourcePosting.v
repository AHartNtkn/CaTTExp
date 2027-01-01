(* Compare direct and iterated posting in the first triangle's source path. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution CoherenceSound ConeSubstitution CylinderEvaluationPostcomposition PasteSubstitution
  PullbackConeBaseNaturality PullbackConeCenterComputation PullbackConeComparison PullbackEndpointProjectionPasting
  Presupposition RunSound SelfPullDataSubstitution SubstitutionJudgment TermFormation UnaryArrowTransport.
From CaTTExp.Derived Require Import ChiLeftInverse.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.

Section Source.
Context (W V T E roundtrip t h a comma normalized : tm).
Local Definition restricted := thenm V T E h a.
Local Definition moved := thenm W W V roundtrip t.
Local Definition before := thenm W V E t restricted.
Local Definition after := thenm W W E roundtrip before.
Local Definition original := thenm W V E moved restricted.
Local Definition first := thenm W T E (thenm W V T t h) a.
Local Definition second := thenm W T E (thenm W V T moved h) a.
Local Definition direct := post W V E restricted moved t comma.
Local Definition normalize :=
  post W T E a (thenm W V T moved h) (thenm W V T t h) normalized.
Local Definition start_original :=
  cylinder_endpoint_chain W E before original after
    (reverse_map_equality W E original before direct) (assoc3 W W V E roundtrip t restricted).
Definition chi_triangle_normalized_source_path :=
  glue (mH W E) [before; first; second; original; after]
    [(1, 0, assoc3 W V T E t h a); (2, 1, normalize);
     (2, 3, assoc3 W V T E moved h a); (3, 4, assoc3 W W V E roundtrip t restricted)] 0 4.
Definition chi_triangle_source_posting_type :=
  eqq W E before after start_original chi_triangle_normalized_source_path.
End Source.

Local Definition parameters :=
  [star; star; star; star;
   mapT (v 0) (v 0); mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3);
   eqm (v 0) (v 1) (thenm (v 0) (v 0) (v 1) (v 4) (v 5)) (v 5);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (thenm (v 0) (v 0) (v 1) (v 4) (v 5)) (v 6))
     (thenm (v 0) (v 1) (v 2) (v 5) (v 6));
   eqq (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (thenm (v 0) (v 0) (v 1) (v 4) (v 5)) (v 6))
     (thenm (v 0) (v 1) (v 2) (v 5) (v 6))
     (post (v 0) (v 1) (v 2) (v 6) (thenm (v 0) (v 0) (v 1) (v 4) (v 5)) (v 5) (v 8)) (v 9)].
Local Definition template_type :=
  chi_triangle_source_posting_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1).
Local Definition direct_type W V T E f g h a edge :=
  let before := thenm W V E f (thenm V T E h a) in
  let after := thenm W V E g (thenm V T E h a) in
  let left := thenm W T E (thenm W V T f h) a in
  let right := thenm W T E (thenm W V T g h) a in
  eqq W E before after (post W V E (thenm V T E h a) f g edge)
    (glue (mH W E) [before; left; right; after]
      [(1, 0, assoc3 W V T E f h a); (1, 2, post W T E a (thenm W V T f h) (thenm W V T g h)
        (post W V T h f g edge)); (2, 3, assoc3 W V T E g h a)] 0 3).
Local Definition direct_parameters :=
  [star; star; star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3);
   eqm (v 0) (v 1) (v 4) (v 5)].
Local Definition direct_comparison W V T E f g h a edge :=
  gencoh direct_parameters (direct_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; V; T; E; f; g; h; a; edge].

Local Definition reconstruct_type W E a b c d e ba cb cd de direct :=
  eqq W E a e (cylinder_endpoint_chain W E a d e (reverse_map_equality W E d a direct) de)
    (glue (mH W E) [a; b; c; d; e] [(1, 0, ba); (2, 1, cb); (2, 3, cd); (3, 4, de)] 0 4).
Local Definition reconstruct_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 3) (v 2); eqm (v 0) (v 1) (v 4) (v 3); eqm (v 0) (v 1) (v 4) (v 5);
   eqm (v 0) (v 1) (v 5) (v 6); eqm (v 0) (v 1) (v 5) (v 2);
   eqq (v 0) (v 1) (v 5) (v 2) (v 11)
     (glue (mH (v 0) (v 1)) [v 5; v 4; v 3; v 2] [(1, 0, v 9); (1, 2, v 8); (2, 3, v 7)] 0 3)].
Local Definition reconstruct W E a b c d e ba cb cd de direct compared :=
  gencoh reconstruct_parameters
    (reconstruct_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11))
    [W; E; a; b; c; d; e; ba; cb; cd; de; direct; compared].

Local Definition middle_type W E a b c d ba cb cb' cd :=
  let path x := glue (mH W E) [d; c; b; a] [(1, 0, cd); (1, 2, x); (2, 3, ba)] 0 3 in
  eqq W E d a (path cb) (path cb').
Local Definition middle_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 0) (v 1);
   eqm (v 0) (v 1) (v 3) (v 2); eqm (v 0) (v 1) (v 4) (v 3); eqm (v 0) (v 1) (v 4) (v 3);
   eqm (v 0) (v 1) (v 4) (v 5); eqq (v 0) (v 1) (v 4) (v 3) (v 7) (v 8)].
Local Definition middle W E a b c d ba cb cb' cd compared :=
  gencoh middle_parameters (middle_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9))
    [W; E; a; b; c; d; ba; cb; cb'; cd; compared].

Section Assembly.
Context (W V T E roundtrip t h a comma normalized normalized_comparison : tm).
Local Definition assembled_moved := thenm W W V roundtrip t.
Local Definition composite := thenm V T E h a.
Local Definition ot := thenm W V T assembled_moved h.
Local Definition nt := thenm W V T t h.
Local Definition ox := thenm W V E assembled_moved composite.
Local Definition nx := thenm W V E t composite.
Local Definition old_flat := thenm W T E ot a.
Local Definition new_flat := thenm W T E nt a.
Local Definition direct_post := post W V E composite assembled_moved t comma.
Local Definition early := post W V T h assembled_moved t comma.
Local Definition assembled_before := post W T E a ot nt early.
Local Definition assembled_after := post W T E a ot nt normalized.
Local Definition early_assoc := assoc3 W V T E assembled_moved h a.
Local Definition late_assoc := assoc3 W V T E t h a.
Local Definition later_assoc := assoc3 W W V E roundtrip t composite.
Local Definition assembled_last := thenm W W E roundtrip nx.
Local Definition route e :=
  glue (mH W E) [ox; old_flat; new_flat; nx] [(1, 0, early_assoc); (1, 2, e); (2, 3, late_assoc)] 0 3.
Local Definition compared_post :=
  PullbackConeCenterComputation.post_equation W T E a ot nt early normalized normalized_comparison.
Local Definition normalized_direct :=
  PullbackConeComparison.square_chain W E ox nx direct_post (route assembled_before) (route assembled_after)
    (direct_comparison W V T E assembled_moved t h a comma)
    (middle W E nx new_flat old_flat ox late_assoc assembled_before assembled_after early_assoc compared_post).
Local Definition template_witness :=
  reconstruct W E nx new_flat old_flat ox assembled_last late_assoc assembled_after early_assoc later_assoc direct_post normalized_direct.
End Assembly.

Local Definition template :=
  template_witness (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Lemma context_typed : derivable [] (j_ctx (tel_ctx parameters)).
Proof.
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  apply (run_sound [] 40 [] _ empty). vm_compute. reflexivity.
Qed.
Local Lemma template_typed : derivable [] (j_tm (tel_ctx parameters) template template_type).
Proof. apply (run_at_sound [] 51 58 _ _ context_typed). vm_compute. reflexivity. Qed.

Definition chi_triangle_source_posting W V T E roundtrip t h a comma normalized normalized_comparison :=
  template[! [normalized_comparison; normalized; comma; a; h; t; roundtrip; E; T; V; W]].
Local Lemma template_instance W V T E roundtrip t h a comma normalized normalized_comparison :
  template_type[^ [normalized_comparison; normalized; comma; a; h; t; roundtrip; E; T; V; W]] =
  chi_triangle_source_posting_type W V T E roundtrip t h a comma normalized.
Proof. lazymatch goal with |- ?left = ?right => exact (eq_refl right <: left = right) end. Qed.

Theorem chi_triangle_source_posting_typed Sigma Gamma W V T E roundtrip t h a comma normalized normalized_comparison :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma E star) ->
  derivable Sigma (j_tm Gamma roundtrip (mapT W W)) -> derivable Sigma (j_tm Gamma t (mapT W V)) ->
  derivable Sigma (j_tm Gamma h (mapT V T)) -> derivable Sigma (j_tm Gamma a (mapT T E)) ->
  derivable Sigma (j_tm Gamma comma (eqm W V (thenm W W V roundtrip t) t)) ->
  derivable Sigma (j_tm Gamma normalized (eqm W T (thenm W V T (thenm W W V roundtrip t) h) (thenm W V T t h))) ->
  derivable Sigma (j_tm Gamma normalized_comparison (eqq W T (thenm W V T (thenm W W V roundtrip t) h)
    (thenm W V T t h) (post W V T h (thenm W W V roundtrip t) t comma) normalized)) ->
  derivable Sigma (j_tm Gamma (chi_triangle_source_posting W V T E roundtrip t h a comma normalized normalized_comparison)
    (chi_triangle_source_posting_type W V T E roundtrip t h a comma normalized)).
Proof.
  intros registry W_type V_type T_type E_type roundtrip_type t_type h_type a_type comma_type normalized_type comparison_type.
  set (args := [normalized_comparison; normalized; comma; a; h; t; roundtrip; E; T; V; W]).
  assert (input : derivable Sigma (j_sub Gamma args (tel_ctx parameters))).
  { apply substitution_iff. split; [exact (derivable_registry_extension [] Sigma _ context_typed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type). }
  pose proof (substitute_complete_term Sigma registry _ _ _ _ _ input
    (derivable_registry_extension [] Sigma _ template_typed)) as checked.
  unfold args in checked. now rewrite template_instance in checked.
Qed.
