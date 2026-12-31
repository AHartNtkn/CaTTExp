(* The identity case of naturality for a relative map equation. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CompleteSubstitution CoherenceSound ConeSubstitution ContractionReflexivityTyping CylinderEvaluationPostcomposition EndpointPathNormalForms
  GenericTemplateInstantiation MorphismTelescopeFormation OrdinaryMorphismFormation PasteSubstitution PullbackConeBaseNaturality
  PullbackEndpointProjectionPasting Presupposition
  ResultTypeFormation RunSound SelfPullDataSubstitution SourceSubstitution SubstitutionJudgment TermFormation TypedRenaming.
From CaTTExp.Derived Require Import LastMapNaturality LastMorphismFrameComputation.
Import ListNotations.
Local Abbreviation v := var.

Section Comparison.
Context (W V R X k p f0 f1 g0 g1 e0 e1 nf ng : tm).
Local Definition on_R m := thenm W V R k m.
Local Definition on_X m := thenm W V X k m.
Local Definition posted m := thenm W R X m p.
Local Definition relative m := thenm V R X m p.
Local Definition start := posted (on_R f1).
Local Definition finish := g0.

Definition relative_map_equation_left :=
  cylinder_endpoint_chain W X start (posted f0) finish
    (PullbackEndpointProjectionPasting.post_path W R X p (on_R f1) f0 nf) e0.
Definition relative_map_equation_right :=
  three_endpoint_paths W X finish (on_X g1) (on_X (relative f1)) start ng
    (wh W V X k (relative f1) g1 e1) (assoc3 W V R X k f1 p).
Definition relative_map_equation_naturality_type :=
  eqq W X start finish relative_map_equation_left relative_map_equation_right.
End Comparison.

Section Identity.
Context (W R X p f g e nf ng bf bg : tm).
Local Definition at_unit m := thenm W W R (id_ob W) m.
Local Definition at_unit_X m := thenm W W X (id_ob W) m.
Local Definition unit_motive := relative_map_equation_naturality_type W W R X (id_ob W) p f f g g e e nf ng.
End Identity.

Local Definition parameters :=
  [star; star; star; mapT (v 1) (v 2); mapT (v 0) (v 1); mapT (v 0) (v 2);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 3)) (v 5);
   eqm (v 0) (v 1) (thenm (v 0) (v 0) (v 1) (id_ob (v 0)) (v 4)) (v 4);
   eqm (v 0) (v 2) (thenm (v 0) (v 0) (v 2) (id_ob (v 0)) (v 5)) (v 5);
   eqq (v 0) (v 1) (thenm (v 0) (v 0) (v 1) (id_ob (v 0)) (v 4)) (v 4) (v 7) (unit_l (v 0) (v 1) (v 4));
   eqq (v 0) (v 2) (thenm (v 0) (v 0) (v 2) (id_ob (v 0)) (v 5)) (v 5) (v 8) (unit_l (v 0) (v 2) (v 5))].
Local Definition unit_witness W R X p f g e nf ng bf bg :=
  gencoh parameters
    (unit_motive (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    [W; R; X; p; f; g; e; nf; ng; bf; bg].
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Theorem unit_witness_typed Sigma Gamma W R X p f g e nf ng bf bg :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma R star) ->
  derivable Sigma (j_tm Gamma X star) -> derivable Sigma (j_tm Gamma p (mapT R X)) ->
  derivable Sigma (j_tm Gamma f (mapT W R)) -> derivable Sigma (j_tm Gamma g (mapT W X)) ->
  derivable Sigma (j_tm Gamma e (eqm W X (thenm W R X f p) g)) ->
  derivable Sigma (j_tm Gamma nf (eqm W R (at_unit W R f) f)) ->
  derivable Sigma (j_tm Gamma ng (eqm W X (at_unit_X W X g) g)) ->
  derivable Sigma (j_tm Gamma bf (eqq W R (at_unit W R f) f nf (unit_l W R f))) ->
  derivable Sigma (j_tm Gamma bg (eqq W X (at_unit_X W X g) g ng (unit_l W X g))) ->
  derivable Sigma (j_tm Gamma (unit_witness W R X p f g e nf ng bf bg) (unit_motive W R X p f g e nf ng)).
Proof.
  intros W_type R_type X_type p_type f_type g_type e_type nf_type ng_type bf_type bg_type.
  set (D := tel_ctx parameters).
  set (C := unit_motive (v 10) (v 9) (v 8) (v 7) (v 6) (v 5) (v 4) (v 3) (v 2)).
  set (args := [bg; bf; ng; nf; e; g; f; p; X; R; W]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    assert (context : derivable [] (j_ctx D)) by
      (apply (run_sound [] 40 [] _ empty_context); vm_compute; reflexivity).
    apply (run_sound [] 40 _ _ context). vm_compute. reflexivity. }
  let current := lazymatch goal with |- ?current => current end in
  replace current with (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args])))
    by (lazy; reflexivity).
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 27). vm_compute. reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type).
Qed.

Definition natural_last_map_equation_identity P sigma R X p F G e :=
  let W := LastMapNaturality.first_structure P sigma in
  unit_witness W R X p (F[! sigma]) (G[! sigma]) e
    (natural_last_map_identity P sigma R F) (natural_last_map_identity P sigma X G)
    (natural_last_map_identity_computation P sigma R F) (natural_last_map_identity_computation P sigma X G).

Theorem natural_last_map_equation_identity_typed Sigma Gamma P sigma R X p F G e :
  definitions_ok Sigma ->
  0 < sg_size P -> 0 < sg_mor P ->
  telescope_contracts Sigma Gamma (eMor P sigma) (morphism_frame P sigma) (morphism_point P sigma) ->
  length sigma = sg_size P ->
  let W := LastMapNaturality.first_structure P sigma in
  LastMapNaturality.first_morphism P (one_mor (dir_of P) (entries P) sigma) = id_ob W ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma R star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma p (mapT R X)) ->
  derivable Sigma (j_tm Gamma (F[! sigma]) (mapT W R)) ->
  derivable Sigma (j_tm Gamma (G[! sigma]) (mapT W X)) ->
  derivable Sigma (j_tm Gamma e (eqm W X (thenm W R X (F[! sigma]) p) (G[! sigma]))) ->
  let Delta := morphism_frame P sigma ++ Gamma in let k := LastMapNaturality.natural_width P in
  derivable Sigma (j_tm Delta (v (k - 1)) star) ->
  derivable Sigma (j_tm Delta (v (sg_mor P - 1)) (mapT (wk k W) (v (k - 1)))) ->
  derivable Sigma (j_tm Delta (wk (sg_mor P) F) (mapT (v (k - 1)) (wk k R))) ->
  derivable Sigma (j_tm Delta (wk (sg_mor P) G) (mapT (v (k - 1)) (wk k X))) ->
  derivable Sigma (j_tm Gamma (natural_last_map_equation_identity P sigma R X p F G e)
    (relative_map_equation_naturality_type W W R X (id_ob W) p (F[! sigma]) (F[! sigma]) (G[! sigma]) (G[! sigma])
      e e (natural_last_map_identity P sigma R F) (natural_last_map_identity P sigma X G))).
Proof.
  intros checked size_pos mor_pos contract width W first_morphism W_type R_type X_type p_type f_type g_type e_type
    Delta k target_carrier morphism_carrier F_type G_type.
  pose proof (natural_last_map_identity_computation_typed Sigma Gamma P sigma R F checked size_pos mor_pos contract
    width first_morphism W_type R_type f_type target_carrier morphism_carrier F_type) as beta_F.
  pose proof (natural_last_map_identity_computation_typed Sigma Gamma P sigma X G checked size_pos mor_pos contract
    width first_morphism W_type X_type g_type target_carrier morphism_carrier G_type) as beta_G.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked beta_F)) as formed_F.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked beta_G)) as formed_G.
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ formed_F) as (_ & nf_type & _ & _).
  destruct (reflexivity_cell_premises _ _ Eq 1 _ _ _ formed_G) as (_ & ng_type & _ & _).
  exact (unit_witness_typed Sigma Gamma W R X p (F[! sigma]) (G[! sigma]) e
    (natural_last_map_identity P sigma R F) (natural_last_map_identity P sigma X G)
    (natural_last_map_identity_computation P sigma R F) (natural_last_map_identity_computation P sigma X G)
    W_type R_type X_type p_type f_type g_type e_type nf_type ng_type beta_F beta_G).
Qed.

Local Lemma relative_map_equation_type_substitution sigma W V R X k p f0 f1 g0 g1 e0 e1 nf ng :
  sub_ty sigma (relative_map_equation_naturality_type W V R X k p f0 f1 g0 g1 e0 e1 nf ng) =
  relative_map_equation_naturality_type (sub sigma W) (sub sigma V) (sub sigma R) (sub sigma X) (sub sigma k)
    (sub sigma p) (sub sigma f0) (sub sigma f1) (sub sigma g0) (sub sigma g1) (sub sigma e0) (sub sigma e1)
    (sub sigma nf) (sub sigma ng).
Proof.
  unfold relative_map_equation_naturality_type, relative_map_equation_left, relative_map_equation_right, start, finish,
    cylinder_endpoint_chain, three_endpoint_paths, on_R, on_X, posted, relative, PullbackEndpointProjectionPasting.post_path.
  rewrite subst_eqq, !subst_glue, !subst_mH. cbn [sub_args map].
  now rewrite PullbackConeBaseNaturality.unary_post_path_substitution, !subst_thenm, subst_wh, subst_assoc3, !subst_thenm.
Qed.

Local Definition equation_parameters :=
  [star; star; star; star; mapT (v 0) (v 1); mapT (v 2) (v 3);
   mapT (v 0) (v 2); mapT (v 1) (v 2); mapT (v 0) (v 3); mapT (v 1) (v 3);
   eqm (v 0) (v 3) (thenm (v 0) (v 2) (v 3) (v 6) (v 5)) (v 8);
   eqm (v 1) (v 3) (thenm (v 1) (v 2) (v 3) (v 7) (v 5)) (v 9);
   eqm (v 0) (v 2) (thenm (v 0) (v 1) (v 2) (v 4) (v 7)) (v 6);
   eqm (v 0) (v 3) (thenm (v 0) (v 1) (v 3) (v 4) (v 9)) (v 8)].

Local Lemma relative_map_equation_type_formed Sigma Gamma W V R X k p f0 f1 g0 g1 e0 e1 nf ng :
  derivable Sigma (j_tm Gamma W star) -> derivable Sigma (j_tm Gamma V star) ->
  derivable Sigma (j_tm Gamma R star) -> derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma k (mapT W V)) -> derivable Sigma (j_tm Gamma p (mapT R X)) ->
  derivable Sigma (j_tm Gamma f0 (mapT W R)) -> derivable Sigma (j_tm Gamma f1 (mapT V R)) ->
  derivable Sigma (j_tm Gamma g0 (mapT W X)) -> derivable Sigma (j_tm Gamma g1 (mapT V X)) ->
  derivable Sigma (j_tm Gamma e0 (eqm W X (thenm W R X f0 p) g0)) ->
  derivable Sigma (j_tm Gamma e1 (eqm V X (thenm V R X f1 p) g1)) ->
  derivable Sigma (j_tm Gamma nf (eqm W R (thenm W V R k f1) f0)) ->
  derivable Sigma (j_tm Gamma ng (eqm W X (thenm W V X k g1) g0)) ->
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma (relative_map_equation_naturality_type W V R X k p f0 f1 g0 g1 e0 e1 nf ng)).
Proof.
  intros W_type V_type R_type X_type k_type p_type f0_type f1_type g0_type g1_type e0_type e1_type nf_type ng_type registry.
  set (D := tel_ctx equation_parameters).
  set (args := [W; V; R; X; k; p; f0; f1; g0; g1; e0; e1; nf; ng]).
  set (C := lower_ty (length args) (relative_map_equation_naturality_type (v 0) (v 1) (v 2) (v 3)
    (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13))).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 55 [] _ empty_context). vm_compute. reflexivity. }
  assert (input : derivable Sigma (j_args Gamma (rev args) D)).
  { repeat (apply arguments_ext_iff; split; [|assumption]).
    apply arguments_empty_iff. exact (term_context _ _ _ _ W_type). }
  assert (substitution : derivable Sigma (j_sub Gamma (rev args) D)).
  { apply substitution_iff. exact (conj (type_context _ _ _ formed) input). }
  pose proof (substitute_complete_type Sigma registry D Gamma (rev args) C substitution formed) as instance.
  unfold C in instance. rewrite template_lower_instance, relative_map_equation_type_substitution in instance.
  exact instance.
Qed.
