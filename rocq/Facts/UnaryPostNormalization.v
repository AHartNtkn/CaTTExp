(* Naturality of the right normalization for postcomposition of unary maps. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CoherenceSound ContractionReflexivityTyping CylinderEvaluationPostcomposition
  Presupposition ProductProjectionTyping PullbackEndpointCommutationPasting RunSound SelfPullCellCoherences SelfPullProjectionCoherences SelfPullSupportingCoherences SphereBridgeTyping SubstitutionJudgment TermFormation UnaryArrowTransport UnaryPathPasting.
Import ListNotations.
Local Abbreviation v := var.
Local Definition post W X B a b p z :=
  term (postc (Cel (Hm W X a b) z) B p).
Local Definition chain := cylinder_endpoint_chain.
Local Definition parameters :=
  [star; star; star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3);
    mapT (v 1) (v 3); eqm (v 0) (v 1) (v 4) (v 5);
    eqm (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 6) (v 7)) (v 8)].
Definition unary_post_normalization W X Y Z a g f p r :=
  let w := thenm X Y Z g f in
  chain W Z (thenm W Y Z (thenm W X Y a g) f) (thenm W X Z a w) (thenm W X Z a p)
    (assoc3 W X Y Z a g f) (wh W X Z a w p r).
Definition unary_post_normalization_naturality_type W X Y Z a b g f p h r :=
  let ag := thenm W X Y a g in
  let bg := thenm W X Y b g in
  let agf := thenm W Y Z ag f in
  let bgf := thenm W Y Z bg f in
  let ap := thenm W X Z a p in
  let bp := thenm W X Z b p in
  eqq W Z agf bp
    (chain W Z agf bgf bp (post W Y Z ag bg f (post W X Y a b g h))
      (unary_post_normalization W X Y Z b g f p r))
    (chain W Z agf ap bp (unary_post_normalization W X Y Z a g f p r) (post W X Z a b p h)).
Definition unary_post_normalization_naturality W X Y Z a b g f p h r :=
  gencoh parameters
    (unary_post_normalization_naturality_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10))
    [W;X;Y;Z;a;b;g;f;p;h;r].

Local Ltac template Σ Γ D C args Wt :=
  let formed := fresh in
  assert (formed : derivable Σ (j_ty D C)) by
    (change Σ with ([] ++ Σ); apply derivable_registry_extension;
      apply (run_sound [] 35 []); [eapply derive; [apply r_empty|apply Forall_nil]|vm_compute; reflexivity]);
  let goal_type := lazymatch goal with |- ?goal_type => goal_type end in
  replace goal_type with (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))) by (lazy; reflexivity);
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 27); vm_compute; reflexivity|];
  apply substitution_iff; split; [exact (@type_context _ _ _ formed)|];
  repeat (apply arguments_ext_iff; split; [|assumption]);
  apply arguments_empty_iff; exact (@term_context _ _ _ _ Wt).

Theorem unary_post_normalization_naturality_typed Σ Γ W X Y Z a b g f p h r :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ Z star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ g (mapT X Y)) -> derivable Σ (j_tm Γ f (mapT Y Z)) ->
  derivable Σ (j_tm Γ p (mapT X Z)) ->
  derivable Σ (j_tm Γ h (eqm W X a b)) ->
  derivable Σ (j_tm Γ r (eqm X Z (thenm X Y Z g f) p)) ->
  derivable Σ (j_tm Γ (unary_post_normalization_naturality W X Y Z a b g f p h r)
    (unary_post_normalization_naturality_type W X Y Z a b g f p h r)).
Proof.
  intros Wt Xt Yt Zt atype btype gt ft pt ht rt.
  set (D := tel_ctx parameters).
  set (C := unary_post_normalization_naturality_type (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [r;h;p;f;g;b;a;Z;Y;X;W]).
  template Σ Γ D C args Wt.
Qed.

Local Definition unit_parameters :=
  [star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); eqm (v 0) (v 1) (v 2) (v 3)].
Local Definition unit_naturality_type W X a b h :=
  let I := id_ob X in
  let aI := thenm W X X a I in
  let bI := thenm W X X b I in
  eqq W X aI b
    (chain W X aI bI b (post W X X a b I h) (unit_r W X b))
    (chain W X aI a b (unit_r W X a) h).
Local Definition unit_naturality W X a b h :=
  gencoh unit_parameters (unit_naturality_type (v 0) (v 1) (v 2) (v 3) (v 4)) [W;X;a;b;h].

Local Lemma unit_naturality_typed Σ Γ W X a b h :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ h (eqm W X a b)) ->
  derivable Σ (j_tm Γ (unit_naturality W X a b h) (unit_naturality_type W X a b h)).
Proof.
  intros Wt Xt atype btype ht.
  set (D := tel_ctx unit_parameters).
  set (C := unit_naturality_type (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [h;b;a;X;W]).
  template Σ Γ D C args Wt.
Qed.

Section Retraction.
Context (W X Y g f r : tm).
Local Definition f_g := thenm X Y X g f.
Local Definition I := id_ob X.
Local Definition after_g a := thenm W X Y a g.
Local Definition after_f a := thenm W Y X (after_g a) f.
Local Definition at_I a := thenm W X X a I.
Local Definition first a := unary_post_normalization W X Y X a g f I r.
Definition unary_post_retraction a := chain W X (after_f a) (at_I a) a (first a) (unit_r W X a).

Theorem unary_post_retraction_typed Σ Γ a :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ g (mapT X Y)) ->
  derivable Σ (j_tm Γ f (mapT Y X)) -> derivable Σ (j_tm Γ r (eqm X X f_g I)) ->
  derivable Σ (j_tm Γ (unary_post_retraction a) (eqm W X (after_f a) a)).
Proof.
  intros reg Wt Xt Yt atype gt ft rt.
  pose proof (object_identity_typed _ _ _ Xt) as It.
  pose proof (thenm_typed _ _ _ _ _ _ _ Xt Yt Xt gt ft) as f_gt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Xt Yt atype gt) as agt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Yt Xt agt ft) as agft.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Xt Xt atype f_gt) as aft.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Xt Xt atype It) as aIt.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Wt Xt Yt Xt atype gt ft) as step1.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ reg Wt Xt Xt atype f_gt It rt) as step2.
  pose proof (cylinder_endpoint_chain_typed _ _ W X _ _ _ _ _ Wt Xt agft aft aIt step1 step2) as first_t.
  exact (cylinder_endpoint_chain_typed _ _ W X _ _ _ _ _ Wt Xt agft aIt atype first_t
    (unit_r_typed _ _ _ _ _ Wt Xt atype)).
Qed.

Local Definition lifted a b h := post W Y X (after_g a) (after_g b) f (post W X Y a b g h).
Definition unary_post_retraction_naturality a b h :=
  unary_path_square_paste W X (after_f a) (after_f b) (at_I a) (at_I b) a b
    (lifted a b h) (first b) (first a) (post W X X a b I h) (unit_r W X a) (unit_r W X b) h
    (unary_post_normalization_naturality W X Y X a b g f I h r) (unit_naturality W X a b h).

Theorem unary_post_retraction_naturality_typed Σ Γ a b h :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ g (mapT X Y)) -> derivable Σ (j_tm Γ f (mapT Y X)) ->
  derivable Σ (j_tm Γ h (eqm W X a b)) -> derivable Σ (j_tm Γ r (eqm X X f_g I)) ->
  derivable Σ (j_tm Γ (unary_post_retraction_naturality a b h)
    (eqq W X (after_f a) b (chain W X (after_f a) (after_f b) b (lifted a b h) (unary_post_retraction b))
      (chain W X (after_f a) a b (unary_post_retraction a) h))).
Proof.
  intros reg Wt Xt Yt atype btype gt ft ht rt.
  pose proof (object_identity_typed _ _ _ Xt) as It.
  pose proof (thenm_typed _ _ _ _ _ _ _ Xt Yt Xt gt ft) as f_gt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Xt Yt atype gt) as agt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Xt Yt btype gt) as bgt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Yt Xt agt ft) as agft.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Yt Xt bgt ft) as bgft.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Xt Xt atype f_gt) as aft.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Xt Xt btype f_gt) as bft.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Xt Xt atype It) as aIt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Xt Xt btype It) as bIt.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Wt Xt Yt Xt atype gt ft) as a_step.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Wt Xt Yt Xt btype gt ft) as b_step.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ reg Wt Xt Xt atype f_gt It rt) as a_wh.
  pose proof (wh_typed _ _ _ _ _ _ _ _ _ reg Wt Xt Xt btype f_gt It rt) as b_wh.
  pose proof (cylinder_endpoint_chain_typed _ _ W X _ _ _ _ _ Wt Xt agft aft aIt a_step a_wh) as first_a.
  pose proof (cylinder_endpoint_chain_typed _ _ W X _ _ _ _ _ Wt Xt bgft bft bIt b_step b_wh) as first_b.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ reg Wt Xt Yt atype btype ht gt) as gh.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ reg Wt Yt Xt agt bgt gh ft) as lift_t.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ reg Wt Xt Xt atype btype ht It) as Ih.
  exact (unary_path_square_paste_typed W X _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Σ Γ Wt Xt
    agft bgft aIt bIt atype btype lift_t first_b first_a Ih
    (unit_r_typed _ _ _ _ _ Wt Xt atype) (unit_r_typed _ _ _ _ _ Wt Xt btype) ht
    (unary_post_normalization_naturality_typed _ _ W X Y X a b g f I h r Wt Xt Yt Xt atype btype gt ft It ht rt)
    (unit_naturality_typed _ _ W X a b h Wt Xt atype btype ht)).
Qed.
End Retraction.
