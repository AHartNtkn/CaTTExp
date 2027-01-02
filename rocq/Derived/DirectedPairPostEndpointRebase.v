(* Double posting after changing total-object endpoints and the chosen prefix. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivityTyping Presupposition ResultTypeFormation SubstitutionJudgment TermFormation DirectedArrowEquality DirectedArrowPrecomposition DirectedPostcompositionPair
  DirectedArrowRebasePasting DirectedEquationChain EqualityTelescopeFormation FibrationUnaryWhiskering LaxCommaProjectionTransport
  LiftArrowTransformEquations ProductProjectionTyping PullbackLiftTotalArrow RestrictedLiftProjection RunSound
  SphereBridgeTyping TypedRenaming UnaryMapEquations UnaryWhiskeringEquations.
From CaTTExp.Derived Require Import DirectedPairChangePosting DirectedPairDoublePosting DirectedPairTransportFusion.
Import ListNotations.

Local Opaque thenm postc pre directed_pair_transport arrv.

Section Distribution.
Context (v : sign) (s : side) (W U E X e p a b c A B C l m n prefix w prefix' cmp : tm).
Local Definition on f := thenm W E X f p.
Local Definition img f := thenm W U E f e.
Local Definition raw_post a b z := post_lift_cell v s W U E a b z e.
Local Definition post a b z := post_lift_cell v s W E X a b z p.
Local Definition seq_ := DirectedPostcompositionPair.seq_ v s W.
Local Definition move_E := PullbackLiftTotalArrow.move_lift_leg v s W E.
Local Definition move_X := PullbackLiftTotalArrow.move_lift_leg v s W X.
Local Definition path a b h := term (postc (Cel (Hm W E a b) h) X p).
Local Definition raw := seq_ U a b c prefix w.
Local Definition raw_m := raw_post a c raw.
Local Definition raw_prefix := raw_post a b prefix.
Local Definition raw_w := raw_post b c w.
Local Definition moved := move_E (img a) (img c) A C l n raw_m.
Local Definition moved_prefix := move_E (img a) (img b) A B l m raw_prefix.
Local Definition w' := move_E (img b) (img c) B C m n raw_w.
Local Definition expected := seq_ E A B C prefix' w'.
Local Definition prefix_back := directed_arrow_equality_reverse v s W E A B moved_prefix prefix' cmp.
Local Definition m_path := precompose_directed_transport v s W E (img a) (img b) (img c) A B C l m n
  raw_m raw_prefix raw_w moved prefix' (postcompose_directed_pair v s W U E e a b c prefix w)
  (reflT (arrv v s W E A C) moved) prefix_back.
Local Definition initial := DirectedPairDoublePosting.double v s W U E X a b c prefix w e p.
Local Definition goal := distr v s W E A B prefix' C w' X p.
Local Definition raw_move a b A B l r z := lift_moved_arrow_postcomposition v s W E X a b A B l r z p.
Local Definition m_compare := directed_arrow_equality_chain v s W X (on A) (on C)
  (post A C expected) (post A C moved) (move_X (on (img a)) (on (img c)) (on A) (on C) (path A (img a) l) (path C (img c) n)
    (post (img a) (img c) raw_m))
  (directed_arrow_equality_reverse v s W X (on A) (on C) (post A C moved) (post A C expected)
    (post_lift_arrow_equation v s W E X p A C moved expected m_path))
  (raw_move (img a) (img c) A C l n raw_m).
Local Definition p_compare := directed_arrow_equality_chain v s W X (on A) (on B)
  (post A B prefix') (post A B moved_prefix) (move_X (on (img a)) (on (img b)) (on A) (on B) (path A (img a) l) (path B (img b) m)
    (post (img a) (img b) raw_prefix))
  (directed_arrow_equality_reverse v s W X (on A) (on B) (post A B moved_prefix) (post A B prefix')
    (post_lift_arrow_equation v s W E X p A B moved_prefix prefix' cmp))
  (raw_move (img a) (img b) A B l m raw_prefix).
Local Definition normalized :=
  directed_pair_transport v s W X (on (img a)) (on (img b)) (on (img c)) (on A) (on B) (on C)
    (path A (img a) l) (path B (img b) m) (path C (img c) n)
    (post (img a) (img c) raw_m) (post (img a) (img b) raw_prefix) (post (img b) (img c) raw_w)
    (post A C expected) (post A B prefix') (post B C w') initial m_compare p_compare (raw_move (img b) (img c) B C m n raw_w).
Definition directed_pair_post_endpoint_rebase_type :=
  eqT (eqT (arrv v s W X (on A) (on C)) (post A C expected) (seq_ X (on A) (on B) (on C) (post A B prefix') (post B C w'))) normalized goal.
Local Lemma rebase_type_formed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ e (mapT U E)) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ a (mapT W U)) -> derivable Σ (j_tm Γ b (mapT W U)) -> derivable Σ (j_tm Γ c (mapT W U)) ->
  derivable Σ (j_tm Γ A (mapT W E)) -> derivable Σ (j_tm Γ B (mapT W E)) -> derivable Σ (j_tm Γ C (mapT W E)) ->
  derivable Σ (j_tm Γ l (eqm W E A (img a))) ->
  derivable Σ (j_tm Γ m (eqm W E B (img b))) ->
  derivable Σ (j_tm Γ n (eqm W E C (img c))) ->
  derivable Σ (j_tm Γ prefix (arrv v s W U a b)) -> derivable Σ (j_tm Γ w (arrv v s W U b c)) ->
  derivable Σ (j_tm Γ prefix' (arrv v s W E A B)) ->
  derivable Σ (j_tm Γ cmp (eqT (arrv v s W E A B) (moved_prefix) prefix')) ->
  derivable Σ (j_ty Γ directed_pair_post_endpoint_rebase_type).
Proof.
  intros registry Wt Ut Et Xt et pt atype btype ctype At Bt Ct lt mt nt pref wt pref' cmpt.
  pose proof (fun x xt => thenm_typed Σ Γ W U E x e Wt Ut Et xt et) as img_t.
  pose proof (fun x xt => thenm_typed Σ Γ W E X x p Wt Et Xt xt pt) as on_t.
  pose proof (img_t a atype) as aE. pose proof (img_t b btype) as bE. pose proof (img_t c ctype) as cE.
  pose proof (on_t (img a) aE) as ax. pose proof (on_t (img b) bE) as bx. pose proof (on_t (img c) cE) as cx.
  pose proof (on_t A At) as AX. pose proof (on_t B Bt) as BX. pose proof (on_t C Ct) as CX.
  pose proof (fun a0 b0 z0 at0 bt0 zt0 => post_lift_cell_typed Σ Γ v s W U E a0 b0 z0 e
    registry Wt Ut Et at0 bt0 zt0 et) as raw_post_t.
  pose proof (raw_post_t a b prefix atype btype pref) as raw_pref_t.
  pose proof (raw_post_t b c w btype ctype wt) as raw_w_t.
  pose proof (postcompose_directed_pair_typed Σ Γ v s W U E e a b c prefix w Wt Ut Et et atype btype ctype pref wt) as post_pair.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W E (img a) (img c) raw_m _ _ registry post_pair)
    as [raw_m_t _].
  pose proof (fun x y X0 Y0 hx hy z0 xt yt Xt0 Yt0 hxt hyt zt0 =>
    PullbackLiftTotalArrow.move_lift_leg_typed Σ Γ v s W E x y X0 Y0 hx hy z0
      Wt Et xt yt Xt0 Yt0 hxt hyt zt0) as lift_t.
  pose proof (lift_t (img a) (img c) A C l n raw_m aE cE At Ct lt nt raw_m_t) as moved_t.
  pose proof (lift_t (img b) (img c) B C m n raw_w bE cE Bt Ct mt nt raw_w_t) as w'_t.
  pose proof (lift_t (img a) (img b) A B l m raw_prefix aE bE At Bt lt mt raw_pref_t) as moved_pref_t.
  pose proof (directed_arrow_reverse_typed Σ Γ v s W E A B moved_prefix prefix' cmp registry Wt Et At Bt cmpt) as back_t.
  pose proof (directed_arrow_refl_typed Σ Γ v s W E A C moved registry moved_t) as id.
  pose proof (precompose_directed_transport_typed Σ Γ v s W E (img a) (img b) (img c) A B C
    l m n raw_m raw_prefix raw_w moved prefix' _ _ prefix_back Wt Et aE bE cE At Bt Ct lt mt nt
    raw_m_t raw_pref_t raw_w_t moved_t pref' post_pair id back_t) as m_path_t.
  destruct (LaxCommaProjectionTransport.directed_equality_endpoints Σ Γ v s W E A C moved expected m_path registry m_path_t)
    as [_ expected_t].
  pose proof (fun x y z0 xt yt zt0 =>
    post_lift_cell_typed Σ Γ v s W E X x y z0 p registry Wt Et Xt xt yt zt0 pt) as post_t.
  pose proof (post_t (img a) (img c) raw_m aE cE raw_m_t) as raw_mX.
  pose proof (post_t (img a) (img b) raw_prefix aE bE raw_pref_t) as raw_pX.
  pose proof (post_t (img b) (img c) raw_w bE cE raw_w_t) as raw_wX.
  pose proof (post_t A C expected At Ct expected_t) as expectedX.
  pose proof (post_t A B prefix' At Bt pref') as prefixX.
  pose proof (post_t B C w' Bt Ct w'_t) as w'X.
  pose proof (sphere_post_equation_typed Σ Γ W E X A (img a) l p registry Wt Et Xt At aE lt pt) as lX.
  pose proof (sphere_post_equation_typed Σ Γ W E X B (img b) m p registry Wt Et Xt Bt bE mt pt) as mX.
  pose proof (sphere_post_equation_typed Σ Γ W E X C (img c) n p registry Wt Et Xt Ct cE nt pt) as nX.
  pose proof (fun x y X0 Y0 lx ly z0 xt yt Xt0 Yt0 lxt lyt zt0 =>
    lift_moved_arrow_postcomposition_typed Σ Γ v s W E X x y X0 Y0 lx ly z0 p
      Wt Et Xt xt yt Xt0 Yt0 lxt lyt zt0 pt) as commute_t.
  pose proof (commute_t (img a) (img c) A C l n raw_m aE cE At Ct lt nt raw_m_t) as mx1.
  pose proof (commute_t (img a) (img b) A B l m raw_prefix aE bE At Bt lt mt raw_pref_t) as px1.
  pose proof (commute_t (img b) (img c) B C m n raw_w bE cE Bt Ct mt nt raw_w_t) as kx1.
  pose proof (post_lift_arrow_equation_typed Σ Γ v s W E X p A C moved expected m_path
    Wt Et Xt pt At Ct moved_t expected_t m_path_t) as mx0.
  pose proof (post_lift_arrow_equation_typed Σ Γ v s W E X p A B moved_prefix prefix' cmp
    Wt Et Xt pt At Bt moved_pref_t pref' cmpt) as px0.
  pose proof (directed_arrow_reverse_typed Σ Γ v s W X (on A) (on C) (post A C moved) (post A C expected) _
    registry Wt Xt AX CX mx0) as mx0_back.
  pose proof (directed_arrow_reverse_typed Σ Γ v s W X (on A) (on B) (post A B moved_prefix) (post A B prefix') _
    registry Wt Xt AX BX px0) as px0_back.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ X (on A) (on C)
    (post A C expected) (post A C moved) _ _ _ registry Wt Xt AX CX mx0_back mx1) as mx.
  pose proof (RestrictedLiftProjection.chain_typed_from_equations v s W Σ Γ X (on A) (on B)
    (post A B prefix') (post A B moved_prefix) _ _ _ registry Wt Xt AX BX px0_back px1) as px.
  pose proof (directed_pair_double_posting_typed Σ Γ v s W U E X a b c prefix w e p
    Wt Ut Et Xt atype btype ctype pref wt et pt) as initial_edge.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry initial_edge)) as initial_type.
  apply directed_equation_path_endpoints in initial_type as [_ initial_t].
  pose proof (directed_pair_transport_typed v s W X (on (img a)) (on (img b)) (on (img c)) (on A) (on B) (on C)
    (path A (img a) l) (path B (img b) m) (path C (img c) n)
    (post (img a) (img c) raw_m) (post (img a) (img b) raw_prefix) (post (img b) (img c) raw_w)
    (post A C expected) (post A B prefix') (post B C w') initial m_compare p_compare _ Σ Γ
    registry Wt Xt ax bx cx AX BX CX lX mX nX raw_mX raw_pX raw_wX expectedX prefixX w'X initial_t mx px kx1)
    as normalized_t.
  pose proof (unary_map_refl_typed _ _ _ _ _ Et Xt pt) as p_refl.
  pose proof (directed_pair_change_posting_typed Σ Γ v s W E X A B C prefix' w' p p _
    Wt Et Xt At Bt Ct pref' w'_t pt pt p_refl) as goal_edge.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry goal_edge)) as goal_type.
  apply directed_equation_path_endpoints in goal_type as [_ goal_t].
  unfold directed_pair_post_endpoint_rebase_type.
  apply equality_type_formation_at_last_gap.
  - exact (Logic.proj2 (term_presupposition _ _ _ _ registry normalized_t)).
  - exact normalized_t.
  - exact goal_t.
Qed.
End Distribution.

Local Definition parameters v s :=
  let img x := thenm (var 0) (var 1) (var 2) (var x) (var 4) in
  [star; star; star; star; mapT (var 1) (var 2); mapT (var 2) (var 3);
   mapT (var 0) (var 1); mapT (var 0) (var 1); mapT (var 0) (var 1);
   mapT (var 0) (var 2); mapT (var 0) (var 2); mapT (var 0) (var 2);
   eqm (var 0) (var 2) (var 9) (img 6);
   eqm (var 0) (var 2) (var 10) (img 7);
   eqm (var 0) (var 2) (var 11) (img 8);
   arrv v s (var 0) (var 1) (var 6) (var 7);
   arrv v s (var 0) (var 1) (var 7) (var 8);
   arrv v s (var 0) (var 2) (var 9) (var 10);
   eqT (arrv v s (var 0) (var 2) (var 9) (var 10))
     (PullbackLiftTotalArrow.move_lift_leg v s (var 0) (var 2) (img 6) (img 7) (var 9) (var 10) (var 12) (var 13)
      (post_lift_cell v s (var 0) (var 1) (var 2) (var 6) (var 7) (var 15) (var 4))) (var 17)].
Local Definition template v s :=
  directed_pair_post_endpoint_rebase_type v s (var 18) (var 17) (var 16) (var 15) (var 14)
    (var 13) (var 12) (var 11) (var 10) (var 9) (var 8) (var 7) (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0).
Local Lemma model_coherent v s :
  side_holds (s_coherent (tel_ctx (parameters v s)) (template v s)).
Proof. apply (coherent_b_sound 150). destruct v, s; vm_compute; reflexivity. Qed.

Local Lemma empty_context : derivable [] (j_ctx []).
Proof. eapply derive; [apply r_empty|constructor]. Qed.

Local Lemma model_typed v s : derivable [] (j_ty (tel_ctx (parameters v s)) (template v s)).
Proof.
  assert (formed : derivable [] (j_ctx (tel_ctx (parameters v s)))).
  { apply (run_sound [] 100 [] _ empty_context). destruct v, s; vm_compute; reflexivity. }
  unfold template.
  apply rebase_type_formed; [constructor|..].
  all: lazymatch goal with |- derivable [] (j_tm ?Γ (var ?i) _) =>
    pose proof (variable_derivable [] Γ i _ formed eq_refl) as input;
    first [exact input | destruct v, s; exact input]
  end.
Qed.

Definition directed_pair_post_endpoint_rebase v s W U E X e p a b c A B C l m n prefix w prefix' cmp :=
  coh (tel_ctx (parameters v s)) (template v s)
    [cmp;prefix';w;prefix;n;m;l;C;B;A;c;b;a;p;e;X;E;U;W].

Theorem directed_pair_post_endpoint_rebase_typed Σ Γ v s W U E X e p a b c A B C l m n prefix w prefix' cmp :
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ e (mapT U E)) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ a (mapT W U)) -> derivable Σ (j_tm Γ b (mapT W U)) -> derivable Σ (j_tm Γ c (mapT W U)) ->
  derivable Σ (j_tm Γ A (mapT W E)) -> derivable Σ (j_tm Γ B (mapT W E)) -> derivable Σ (j_tm Γ C (mapT W E)) ->
  derivable Σ (j_tm Γ l (eqm W E A (img W U E e a))) ->
  derivable Σ (j_tm Γ m (eqm W E B (img W U E e b))) ->
  derivable Σ (j_tm Γ n (eqm W E C (img W U E e c))) ->
  derivable Σ (j_tm Γ prefix (arrv v s W U a b)) -> derivable Σ (j_tm Γ w (arrv v s W U b c)) ->
  derivable Σ (j_tm Γ prefix' (arrv v s W E A B)) ->
  derivable Σ (j_tm Γ cmp (eqT (arrv v s W E A B) (moved_prefix v s W U E e a b A B l m prefix) prefix')) ->
  derivable Σ (j_tm Γ (directed_pair_post_endpoint_rebase v s W U E X e p a b c A B C l m n prefix w prefix' cmp)
    (directed_pair_post_endpoint_rebase_type v s W U E X e p a b c A B C l m n prefix w prefix' cmp)).
Proof.
  intros Wt Ut Et Xt et pt atype btype ctype At Bt Ct lt mt nt pref wt pref' cmpt.
  set (Θ := tel_ctx (parameters v s)).
  set (T := template v s).
  set (args := [cmp;prefix';w;prefix;n;m;l;C;B;A;c;b;a;p;e;X;E;U;W]).
  assert (formed : derivable Σ (j_ty Θ T)).
  { change Σ with ([] ++ Σ). apply derivable_registry_extension, model_typed. }
  replace (directed_pair_post_endpoint_rebase_type v s W U E X e p a b c A B C l m n prefix w prefix' cmp) with (T[^ args]).
  2: { destruct v, s; lazymatch goal with |- ?lhs = ?rhs => exact (eq_refl lhs <: lhs = rhs) end. }
  unfold directed_pair_post_endpoint_rebase.
  apply reflexivity_apply_coherence; [exact formed|apply model_coherent|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  destruct v, s; repeat (apply arguments_ext_iff; split; [|assumption]);
    apply arguments_empty_iff; exact (term_context _ _ _ _ Wt).
Qed.
