(* Factoring commutes with reading three directed arrows along one source comparison. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DirectedArrowEquality DirectedArrowPrecomposition DirectedPrecompositionEquality
  FibrationUnaryWhiskering RunSound UnaryWhiskeringEquations.
From CaTTExp.Facts Require Import CoherenceSound ConeSubstitution ContractionReflexivityTyping
  DiagonalPathSubstitution DirectedPostcompositionEquality NamedTermSubstitution
  PasteSubstitution Presupposition ProductProjectionTyping ResultTypeFormation SphereBridgeTyping TypedRenaming
  EqualityTelescopeFormation SubstitutionJudgment TermFormation.
From CaTTExp.Derived Require Import ChiRestrictionEquation ChiRightConeRebase.
From CaTTExp.Derived Require Import DirectedPairTransportFusion.
Import ListNotations.
Local Abbreviation v := var.

Section Factoring.
Context (variance : sign) (side : side) (W U X f g path a b c m l k r : tm).
Local Definition point x y := thenm W U X x y.
Local Definition arrow h x y z := pre_lift_cell variance side W U X h x y z.
Local Definition endpoint x := term (postc (Cel (Hm W U f g) path) X x).
Local Definition readout := directed_precomposition_equality variance side W U X f g path.
Local Definition composite := DirectedArrowPrecomposition.seq_ variance side U X a b c l k.
Local Definition given h :=
  directed_arrow_equality_chain variance side W X (point h a) (point h c)
    (arrow h a c m) (arrow h a c composite)
    (DirectedArrowPrecomposition.seq_ variance side W X (point h a) (point h b) (point h c)
      (arrow h a b l) (arrow h b c k))
    (pre_lift_arrow_equation variance side W U X h a c m composite r)
    (precompose_directed_pair variance side W U X h a b c l k).
Local Definition transported :=
  directed_pair_transport variance side W X (point g a) (point g b) (point g c)
    (point f a) (point f b) (point f c) (endpoint a) (endpoint b) (endpoint c)
    (arrow g a c m) (arrow g a b l) (arrow g b c k)
    (arrow f a c m) (arrow f a b l) (arrow f b c k)
    (given g) (readout a c m) (readout a b l) (readout b c k).
Definition directed_factoring_precomposition_naturality_type :=
  eqT (eqT (arrv variance side W X (point f a) (point f c)) (arrow f a c m)
    (DirectedArrowPrecomposition.seq_ variance side W X (point f a) (point f b) (point f c)
      (arrow f a b l) (arrow f b c k))) (given f) transported.
End Factoring.

Local Definition params variance s :=
  [star;star;star;mapT (v 0) (v 1);mapT (v 0) (v 1);eqm (v 0) (v 1) (v 3) (v 4);
   mapT (v 1) (v 2);mapT (v 1) (v 2);mapT (v 1) (v 2);arrv variance s (v 1) (v 2) (v 6) (v 8);
   arrv variance s (v 1) (v 2) (v 6) (v 7);arrv variance s (v 1) (v 2) (v 7) (v 8);
   eqT (arrv variance s (v 1) (v 2) (v 6) (v 8)) (v 9)
     (DirectedArrowPrecomposition.seq_ variance s (v 1) (v 2) (v 6) (v 7) (v 8) (v 10) (v 11))].
Local Definition template variance s :=
  directed_factoring_precomposition_naturality_type variance s (v 12) (v 11) (v 10) (v 9) (v 8)
    (v 7) (v 6) (v 5) (v 4) (v 3) (v 2) (v 1) (v 0).
Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma chain_substitution rho variance side W X a b z w u l r :
  sub rho (directed_arrow_equality_chain variance side W X a b z w u l r) =
  directed_arrow_equality_chain variance side (sub rho W) (sub rho X) (sub rho a) (sub rho b)
    (sub rho z) (sub rho w) (sub rho u) (sub rho l) (sub rho r).
Proof.
  unfold directed_arrow_equality_chain, directed_arrow_equality_reverse, LaxCommaProjectionTransport.chain.
  rewrite !subst_gencoh. cbn [sub_args List.map].
  rewrite subst_gencoh. cbn [sub_args List.map]. rewrite subst_reflT. now destruct variance.
Qed.

Local Lemma pre_equation_substitution rho variance side W U X f a b z w r :
  sub rho (pre_lift_arrow_equation variance side W U X f a b z w r) =
  pre_lift_arrow_equation variance side (sub rho W) (sub rho U) (sub rho X)
    (sub rho f) (sub rho a) (sub rho b) (sub rho z) (sub rho w) (sub rho r).
Proof. unfold pre_lift_arrow_equation. now rewrite subst_gencoh. Qed.

Local Lemma readout_substitution rho variance side W U X f g path a b z :
  sub rho (directed_precomposition_equality variance side W U X f g path a b z) =
  directed_precomposition_equality variance side (sub rho W) (sub rho U) (sub rho X)
    (sub rho f) (sub rho g) (sub rho path) (sub rho a) (sub rho b) (sub rho z).
Proof. reflexivity. Qed.

Local Lemma arrow_type_substitution rho variance side W X a b :
  sub_ty rho (arrv variance side W X a b) =
  arrv variance side (sub rho W) (sub rho X) (sub rho a) (sub rho b).
Proof. now destruct variance. Qed.

Local Lemma seq_substitution rho variance side W X a b c m k :
  sub rho (DirectedArrowPrecomposition.seq_ variance side W X a b c m k) =
  DirectedArrowPrecomposition.seq_ variance side (sub rho W) (sub rho X)
    (sub rho a) (sub rho b) (sub rho c) (sub rho m) (sub rho k).
Proof. exact (ChiRightConeRebase.prefix_compose_substitution rho variance side W X a b c m k). Qed.

Local Lemma reverse_substitution rho variance side W X a b z w l :
  sub rho (directed_arrow_equality_reverse variance side W X a b z w l) =
  directed_arrow_equality_reverse variance side (sub rho W) (sub rho X) (sub rho a) (sub rho b)
    (sub rho z) (sub rho w) (sub rho l).
Proof.
  unfold directed_arrow_equality_reverse, LaxCommaProjectionTransport.chain.
  rewrite subst_gencoh. cbn [sub_args List.map]. rewrite subst_reflT.
  now rewrite arrow_type_substitution.
Qed.

Local Lemma transport_substitution rho v s W X a b c A B C l m n x p k y q j r hx hp hk :
  sub rho (directed_pair_transport v s W X a b c A B C l m n x p k y q j r hx hp hk) =
  directed_pair_transport v s (sub rho W) (sub rho X) (sub rho a) (sub rho b) (sub rho c)
    (sub rho A) (sub rho B) (sub rho C) (sub rho l) (sub rho m) (sub rho n)
    (sub rho x) (sub rho p) (sub rho k) (sub rho y) (sub rho q) (sub rho j)
    (sub rho r) (sub rho hx) (sub rho hp) (sub rho hk).
Proof.
  unfold directed_pair_transport, DirectedPairTransportFusion.aligned, DirectedPairTransportFusion.adjust,
    DirectedPairTransportFusion.seq, DirectedPairTransportFusion.moved_k, DirectedPairTransportFusion.back.
  change DirectedPostcompositionPair.seq_ with DirectedArrowPrecomposition.seq_.
  rewrite chain_substitution, !seq_substitution.
  unfold precompose_directed_transport, ChiRightConeRebase.change_outgoing, ChiRestrictionEquation.chi_compose_comparison.
  rewrite subst_gencoh. cbn [sub_args List.map].
  now rewrite reverse_substitution, !DirectedPostcompositionEquality.move_lift_leg_substitution.
Qed.

Local Lemma pre_pair_substitution rho variance side W U X h a b c l k :
  sub rho (precompose_directed_pair variance side W U X h a b c l k) =
  precompose_directed_pair variance side (sub rho W) (sub rho U) (sub rho X)
    (sub rho h) (sub rho a) (sub rho b) (sub rho c) (sub rho l) (sub rho k).
Proof. reflexivity. Qed.

Local Lemma type_substitution rho variance side W U X f g path a b c m l k r :
  sub_ty rho (directed_factoring_precomposition_naturality_type variance side W U X f g path a b c m l k r) =
  directed_factoring_precomposition_naturality_type variance side (sub rho W) (sub rho U) (sub rho X)
    (sub rho f) (sub rho g) (sub rho path) (sub rho a) (sub rho b) (sub rho c) (sub rho m) (sub rho l) (sub rho k) (sub rho r).
Proof.
  unfold directed_factoring_precomposition_naturality_type, transported, given, arrow, endpoint, readout,
    composite, point.
  rewrite !subst_eqT, transport_substitution.
  unfold given. rewrite !chain_substitution, !pre_pair_substitution, !pre_equation_substitution, !readout_substitution.
  unfold point, arrow, composite.
  now rewrite !arrow_type_substitution, !seq_substitution, !UnaryWhiskeringEquations.pre_lift_cell_substitution,
    !seq_substitution, !DiagonalPathSubstitution.post_equation_substitution, !subst_thenm.
Qed.

Local Lemma factoring_type_formed Σ Γ variance side W U X f g path a b c m l k r :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ f (mapT W U)) -> derivable Σ (j_tm Γ g (mapT W U)) ->
  derivable Σ (j_tm Γ path (eqm W U f g)) ->
  derivable Σ (j_tm Γ a (mapT U X)) -> derivable Σ (j_tm Γ b (mapT U X)) -> derivable Σ (j_tm Γ c (mapT U X)) ->
  derivable Σ (j_tm Γ m (arrv variance side U X a c)) -> derivable Σ (j_tm Γ l (arrv variance side U X a b)) ->
  derivable Σ (j_tm Γ k (arrv variance side U X b c)) ->
  derivable Σ (j_tm Γ r (eqT (arrv variance side U X a c) m
    (DirectedArrowPrecomposition.seq_ variance side U X a b c l k))) ->
  derivable Σ (j_ty Γ (directed_factoring_precomposition_naturality_type variance side W U X f g path a b c m l k r)).
Proof.
  intros registry Wt Ut Xt ft gt path_t atype bt ct mt lt kt rt.
  pose proof (fun j jt y yt => thenm_typed Σ Γ W U X j y Wt Ut Xt jt yt) as at_map.
  pose proof (fun j jt a b atype bt z zt =>
    pre_lift_cell_typed Σ Γ variance side W U X j a b z registry Wt Ut Xt jt atype bt zt) as at_arrow.
  assert (pair_type : forall j, derivable Σ (j_tm Γ j (mapT W U)) ->
    derivable Σ (j_tm Γ (given variance side W U X a b c m l k r j)
      (eqT (arrv variance side W X (point W U X j a) (point W U X j c))
        (arrow variance side W U X j a c m)
        (DirectedArrowPrecomposition.seq_ variance side W X (point W U X j a) (point W U X j b) (point W U X j c)
          (arrow variance side W U X j a b l) (arrow variance side W U X j b c k))))).
  { intros j jt.
    pose proof (precompose_directed_pair_typed Σ Γ variance side W U X j a b c l k Wt Ut Xt jt atype bt ct lt kt)
      as dist.
    destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ variance side W X
      (point W U X j a) (point W U X j c) _ _ _ registry dist) as [m_composed m_split].
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry rt)) as rt_type.
    destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ variance side U X a c _ _ _ registry rt)
      as [_ composed_t].
    pose proof (pre_lift_arrow_equation_typed Σ Γ variance side W U X j a c m _ r
      Wt Ut Xt jt atype ct mt composed_t rt) as posted_t.
    exact (directed_arrow_equality_chain_typed Σ Γ variance side W X
      (point W U X j a) (point W U X j c) _ _ _ _ _ registry Wt Xt
      (at_map j jt a atype) (at_map j jt c ct) (at_arrow j jt a c atype ct m mt) m_composed m_split posted_t dist). }
  pose proof (fun x y xt yt z zt => directed_precomposition_equality_typed Σ Γ variance side
    W U X f g path x y z Wt Ut Xt ft gt path_t xt yt zt) as read.
  pose proof (fun x xt => SphereBridgeTyping.sphere_post_equation_typed Σ Γ W U X f g path x registry Wt Ut Xt ft gt path_t xt) as end_t.
  pose proof (directed_pair_transport_typed variance side W X
    (point W U X g a) (point W U X g b) (point W U X g c)
    (point W U X f a) (point W U X f b) (point W U X f c)
    (endpoint W U X f g path a) (endpoint W U X f g path b) (endpoint W U X f g path c)
    (arrow variance side W U X g a c m) (arrow variance side W U X g a b l) (arrow variance side W U X g b c k)
    (arrow variance side W U X f a c m) (arrow variance side W U X f a b l) (arrow variance side W U X f b c k)
    (given variance side W U X a b c m l k r g) _ _ _ Σ Γ
    registry Wt Xt (at_map g gt a atype) (at_map g gt b bt) (at_map g gt c ct)
    (at_map f ft a atype) (at_map f ft b bt) (at_map f ft c ct) (end_t a atype) (end_t b bt) (end_t c ct)
    (at_arrow g gt a c atype ct m mt) (at_arrow g gt a b atype bt l lt) (at_arrow g gt b c bt ct k kt)
    (at_arrow f ft a c atype ct m mt) (at_arrow f ft a b atype bt l lt) (at_arrow f ft b c bt ct k kt)
    (pair_type g gt) (read a c atype ct m mt) (read a b atype bt l lt) (read b c bt ct k kt)) as transported_t.
  pose proof (pair_type f ft) as given_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry given_t)) as given_type.
  exact (equality_type_formation_at_last_gap _ _ _ _ _ given_type given_t transported_t).
Qed.

Definition directed_factoring_precomposition_naturality variance side W U X f g path a b c m l k r :=
  coh (tel_ctx (params variance side)) (template variance side) [r;k;l;m;c;b;a;path;g;f;X;U;W].

Theorem directed_factoring_precomposition_naturality_typed Σ Γ variance side W U X f g path a b c m l k r :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ f (mapT W U)) -> derivable Σ (j_tm Γ g (mapT W U)) ->
  derivable Σ (j_tm Γ path (eqm W U f g)) ->
  derivable Σ (j_tm Γ a (mapT U X)) -> derivable Σ (j_tm Γ b (mapT U X)) -> derivable Σ (j_tm Γ c (mapT U X)) ->
  derivable Σ (j_tm Γ m (arrv variance side U X a c)) -> derivable Σ (j_tm Γ l (arrv variance side U X a b)) ->
  derivable Σ (j_tm Γ k (arrv variance side U X b c)) ->
  derivable Σ (j_tm Γ r (eqT (arrv variance side U X a c) m
    (DirectedArrowPrecomposition.seq_ variance side U X a b c l k))) ->
  derivable Σ (j_tm Γ (directed_factoring_precomposition_naturality variance side W U X f g path a b c m l k r)
    (directed_factoring_precomposition_naturality_type variance side W U X f g path a b c m l k r)).
Proof.
  intros Wt Ut Xt ft gt path_t atype bt ct mt lt kt rt.
  set (D := tel_ctx (params variance side)).
  set (T := template variance side).
  set (args := [r;k;l;m;c;b;a;path;g;f;X;U;W]).
  assert (context : derivable [] (j_ctx D)).
  { apply (run_sound [] 25 [] _ empty_context).
    destruct variance, side; vm_compute; reflexivity. }
  assert (formed : derivable Σ (j_ty D T)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension.
    unfold T, template.
    apply factoring_type_formed; [constructor|..].
    all: apply (run_sound [] 10 _ _ context); destruct variance, side; vm_compute; reflexivity. }
  replace (directed_factoring_precomposition_naturality_type variance side W U X f g path a b c m l k r)
    with (T[^ args]) by (unfold T, template, args; now rewrite type_substitution).
  unfold directed_factoring_precomposition_naturality.
  apply reflexivity_apply_coherence; [exact formed| |].
  - apply (coherent_b_sound 65). destruct variance, side; vm_compute; reflexivity.
  - apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
    destruct variance, side; repeat (apply arguments_ext_iff; split; [|assumption]);
      apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.
