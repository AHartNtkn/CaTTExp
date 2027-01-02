(* Naturality of reassociating two postcompositions of a unary path. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CoherenceSound
  ContractionReflexivityTyping CylinderEvaluationPostcomposition Presupposition ProductProjectionTyping
  PullbackConeComparison RunSound SelfPullSupportingCoherences SphereBridgeTyping SubstitutionJudgment TermFormation
  UnaryPathAlgebra UnaryPathUnrebase UnaryWhiskPathCongruence.
Import ListNotations.
Local Abbreviation v := var.
Local Definition post W X B a b p z :=
  term (postc (Cel (Hm W X a b) z) B p).
Local Definition chain := cylinder_endpoint_chain.
Local Definition parameters :=
  [star; star; star; star; mapT (v 0) (v 1); mapT (v 0) (v 1); mapT (v 1) (v 2); mapT (v 2) (v 3);
    eqm (v 0) (v 1) (v 4) (v 5)].
Definition unary_post_association_type W X Y Z a b g f h :=
  let ag := thenm W X Y a g in
  let bg := thenm W X Y b g in
  let agf := thenm W Y Z ag f in
  let bgf := thenm W Y Z bg f in
  let gf := thenm X Y Z g f in
  let ap := thenm W X Z a gf in
  let bp := thenm W X Z b gf in
  eqq W Z agf bp
    (chain W Z agf bgf bp (post W Y Z ag bg f (post W X Y a b g h)) (assoc3 W X Y Z b g f))
    (chain W Z agf ap bp (assoc3 W X Y Z a g f) (post W X Z a b gf h)).
Definition unary_post_association W X Y Z a b g f h :=
  gencoh parameters
    (unary_post_association_type (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W;X;Y;Z;a;b;g;f;h].

Theorem unary_post_association_typed Σ Γ W X Y Z a b g f h :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ Z star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ g (mapT X Y)) -> derivable Σ (j_tm Γ f (mapT Y Z)) ->
  derivable Σ (j_tm Γ h (eqm W X a b)) ->
  derivable Σ (j_tm Γ (unary_post_association W X Y Z a b g f h)
    (unary_post_association_type W X Y Z a b g f h)).
Proof.
  intros Wt Xt Yt Zt atype btype gt ft ht.
  set (D := tel_ctx parameters).
  set (C := unary_post_association_type (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0)).
  set (args := [h;f;g;b;a;Z;Y;X;W]).
  assert (formed : derivable Σ (j_ty D C)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    apply (run_sound [] 35 []); [eapply derive; [apply r_empty|apply Forall_nil]|].
    vm_compute. reflexivity. }
  let goal_type := lazymatch goal with |- ?goal_type => goal_type end in
  replace goal_type with (derivable Σ (j_tm Γ (coh D C args) (C[^ args]))) by (lazy; reflexivity).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 27); vm_compute; reflexivity|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.

Section Replacement.
Context (W X Y Z a b g f h q same : tm).
Local Definition ag := thenm W X Y a g.
Local Definition bg := thenm W X Y b g.
Local Definition n := thenm W Y Z ag f.
Local Definition intermediate := thenm W Y Z bg f.
Local Definition gf := thenm X Y Z g f.
Local Definition from := thenm W X Z a gf.
Local Definition into := thenm W X Z b gf.
Local Definition first := assoc3 W X Y Z a g f.
Local Definition last := assoc3 W X Y Z b g f.
Local Definition old := post W X Y a b g h.
Local Definition actual := post W X Z a b gf h.
Local Definition image p := post W Y Z ag bg f p.
Local Definition by_first := chain W Z n from into first actual.
Local Definition by_old := chain W Z n intermediate into (image old) last.
Local Definition by_new := chain W Z n intermediate into (image q) last.
Local Definition association :=
  unary_path_comparison_reverse W Z n into by_old by_first (unary_post_association W X Y Z a b g f h).
Local Definition changed :=
  unary_path_head_congruence W Z n intermediate into (image old) (image q) last
    (unary_post_path_congruence W Y Z ag bg f old q same).
Local Definition square :=
  PullbackConeComparison.square_chain W Z n into by_first by_old by_new association changed.
Definition unary_post_association_replacement :=
  unary_path_unrebase W Z n from intermediate into first actual (image q) last square.
Definition unary_post_association_replacement_route :=
  unary_path_unrebase_route W Z n from intermediate into first (image q) last.
Definition unary_post_association_replacement_type :=
  unary_path_unrebase_type W Z n from intermediate into first actual (image q) last.

Theorem unary_post_association_replacement_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ Y star) ->
  derivable Σ (j_tm Γ Z star) ->
  derivable Σ (j_tm Γ a (mapT W X)) -> derivable Σ (j_tm Γ b (mapT W X)) ->
  derivable Σ (j_tm Γ g (mapT X Y)) -> derivable Σ (j_tm Γ f (mapT Y Z)) ->
  derivable Σ (j_tm Γ h (eqm W X a b)) ->
  derivable Σ (j_tm Γ q (eqm W Y ag bg)) ->
  derivable Σ (j_tm Γ same (eqq W Y ag bg old q)) ->
  derivable Σ (j_tm Γ unary_post_association_replacement unary_post_association_replacement_type).
Proof.
  intros registry Wt Xt Yt Zt atype btype gt ft ht qt samet.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Xt Yt atype gt) as agt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Xt Yt btype gt) as bgt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Yt Zt agt ft) as nt.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Yt Zt bgt ft) as interm_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Xt Yt Zt gt ft) as gft.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Xt Zt atype gft) as from_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Xt Zt btype gft) as into_t.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Wt Xt Yt Zt atype gt ft) as first_t.
  pose proof (assoc3_typed _ _ _ _ _ _ _ _ _ Wt Xt Yt Zt btype gt ft) as last_t.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ registry Wt Xt Yt atype btype ht gt) as old_t.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ registry Wt Xt Zt atype btype ht gft) as actual_t.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ registry Wt Yt Zt agt bgt old_t ft) as image_old_t.
  pose proof (sphere_post_equation_typed _ _ _ _ _ _ _ _ _ registry Wt Yt Zt agt bgt qt ft) as image_new_t.
  pose proof (cylinder_endpoint_chain_typed _ _ _ _ _ _ _ _ _ Wt Zt nt from_t into_t first_t actual_t) as by_first_t.
  pose proof (cylinder_endpoint_chain_typed _ _ _ _ _ _ _ _ _ Wt Zt nt interm_t into_t image_old_t last_t) as by_old_t.
  pose proof (cylinder_endpoint_chain_typed _ _ _ _ _ _ _ _ _ Wt Zt nt interm_t into_t image_new_t last_t) as by_new_t.
  pose proof (unary_post_association_typed _ _ _ _ _ _ _ _ _ _ _ Wt Xt Yt Zt atype btype gt ft ht) as assoc_t.
  pose proof (unary_path_comparison_reverse_typed _ _ _ _ _ _ _ _ _ Wt Zt nt into_t by_old_t by_first_t assoc_t) as backwards.
  pose proof (unary_post_path_congruence_typed _ _ _ _ _ _ _ _ _ _ _ Wt Yt Zt agt bgt ft old_t qt samet) as image_t.
  pose proof (unary_path_head_congruence_typed _ _ _ _ _ _ _ _ _ _ _ Wt Zt nt interm_t into_t
    image_old_t image_new_t last_t image_t) as changed_t.
  pose proof (PullbackConeComparison.square_chain_typed _ _ _ _ _ _ _ _ _ _ _
    Wt Zt nt into_t by_first_t by_old_t by_new_t backwards changed_t) as square_t.
  exact (unary_path_unrebase_typed _ _ _ _ _ _ _ _ _ _ _ _ _ Wt Zt nt from_t interm_t into_t
    first_t actual_t image_new_t last_t square_t).
Qed.

End Replacement.
