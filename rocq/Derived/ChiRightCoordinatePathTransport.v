(* Transport a coordinate witness along either endpoint and compute its unit cases. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition PullbackEndpointProjectionPasting RunSound SubstitutionJudgment TermFormation UnaryArrowTransport.
Import ListNotations.
Local Abbreviation v := var.
Local Abbreviation chain := cylinder_endpoint_chain.
Local Abbreviation post := PullbackEndpointProjectionPasting.post_path.

Definition move_right_coordinate_left W V T h x y z coordinate path :=
  let p t := thenm W V T t h in
  chain W T (p y) (p x) z
    (reverse_map_equality W T (p x) (p y) (post W V T h x y path)) coordinate.
Definition move_right_coordinate_right W R T pi x y z coordinate path :=
  let p t := thenm W R T t pi in
  chain W T z (p x) (p y) coordinate (post W R T pi x y path).
Local Definition transport_parameters (left : bool) :=
  [star;star;star;mapT (v 1) (v 2);mapT (v 0) (v 1);mapT (v 0) (v 2);
   if left then eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 3)) (v 5)
   else eqm (v 0) (v 2) (v 5) (thenm (v 0) (v 1) (v 2) (v 4) (v 3))].
Local Definition unit_type (left : bool) W P T q x z coordinate :=
  let y := thenm W P T x q in
  let same := reflT (mapT W P) x in
  if left then eqq W T y z coordinate (move_right_coordinate_left W P T q x x z coordinate same)
  else eqq W T z y coordinate (move_right_coordinate_right W P T q x x z coordinate same).
Local Definition template left :=
  lower_ty 7 (unit_type left (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)).
Local Lemma coherent left : side_holds (s_coherent (tel_ctx (transport_parameters left)) (template left)).
Proof. apply (coherent_b_sound 85). destruct left; vm_compute; reflexivity. Qed.
Local Lemma formed left : derivable [] (j_ty (tel_ctx (transport_parameters left)) (template left)).
Proof.
  apply (run_sound [] 70 []).
  - eapply derive; [apply r_empty|constructor].
  - destruct left; vm_compute; reflexivity.
Qed.
Definition move_right_coordinate_unit left W P T q x z coordinate :=
  coh (tel_ctx (transport_parameters left)) (template left) [coordinate;z;x;q;T;P;W].
Theorem move_right_coordinate_unit_typed Sigma Gamma (left : bool) W P T q x z coordinate :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma P star) ->
  derivable Sigma (j_tm Gamma T star) -> derivable Sigma (j_tm Gamma q (mapT P T)) ->
  derivable Sigma (j_tm Gamma x (mapT W P)) -> derivable Sigma (j_tm Gamma z (mapT W T)) ->
  derivable Sigma (j_tm Gamma coordinate (if left then eqm W T (thenm W P T x q) z else eqm W T z (thenm W P T x q))) ->
  derivable Sigma (j_tm Gamma (move_right_coordinate_unit left W P T q x z coordinate) (unit_type left W P T q x z coordinate)).
Proof.
  intros W_type P_type T_type q_type x_type z_type coordinate_type.
  set (args := [coordinate;z;x;q;T;P;W]).
  assert (instance : (template left)[^ args] = unit_type left W P T q x z coordinate).
  { unfold template, args. destruct left; reflexivity. }
  rewrite <- instance. unfold move_right_coordinate_unit. fold args.
  pose proof (derivable_registry_extension [] Sigma _ (formed left)) as typed_template.
  apply reflexivity_apply_coherence; [exact typed_template|apply coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ typed_template)|].
  unfold transport_parameters, args. destruct left;
    repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ W_type).
Qed.
