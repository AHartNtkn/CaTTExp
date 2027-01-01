(* The chosen square-chain coherence agrees with equality-point transport. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CoherenceSound ContractionReflexivity ContractionReflexivityTyping
  ConeSubstitution EqualityDifferenceReadback EqualityPathTransport EqualityPointElimination
  EqualityTargetTransportLaws EqualityTelescopeFormation NamedTermSubstitution PasteSubstitution Presupposition PullbackConeComparison
  RenamingInduction RenamingSound RenamingSyntax RenamingSubstitution ResultTypeFormation RunSound SourceSubstitution
  SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.

Local Definition combine := PullbackConeComparison.square_chain.
Local Definition T W X a b := eqm W X a b.
Local Definition type W X a b u w r :=
  eqT (eqq W X a b u w) (combine W X a b u u w (reflT (T W X a b) u) r) r.
Local Definition boundary :=
  [star;star;mapT (var 0) (var 1);mapT (var 0) (var 1);
   T (var 0) (var 1) (var 2) (var 3); T (var 0) (var 1) (var 2) (var 3);
   eqq (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)].
Local Definition square_chain_unit W X a b u w r :=
  gencoh boundary (type (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)) [W;X;a;b;u;w;r].

Local Lemma square_chain_unit_typed Sigma Gamma W X a b u w r :
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma u (T W X a b)) ->
  derivable Sigma (j_tm Gamma w (T W X a b)) ->
  derivable Sigma (j_tm Gamma r (eqq W X a b u w)) ->
  derivable Sigma (j_tm Gamma (square_chain_unit W X a b u w r) (type W X a b u w r)).
Proof.
  intros Wt Xt at' bt ut wt rt.
  set (D := tel_ctx boundary).
  set (C := type (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)).
  set (args := [r;w;u;b;a;X;W]).
  assert (empty : derivable [] (j_ctx [])) by (eapply derive; [apply r_empty|constructor]).
  assert (formed : derivable Sigma (j_ty D C)).
  { change Sigma with ([] ++ Sigma). apply derivable_registry_extension.
    apply (run_sound [] 30 [] _ empty). vm_compute. reflexivity. }
  change (derivable Sigma (j_tm Gamma (coh D C args) (C[^ args]))).
  apply reflexivity_apply_coherence; [exact formed|apply (coherent_b_sound 24); vm_compute; reflexivity|].
  apply substitution_iff. split; [exact (type_context _ _ _ formed)|].
  repeat (apply arguments_ext_iff; split; [|assumption]).
  apply arguments_empty_iff. exact (term_context _ _ _ _ Wt).
Qed.

Local Lemma combine_substitution rho W X a b u v w r s :
  sub rho (combine W X a b u v w r s) =
  combine (sub rho W) (sub rho X) (sub rho a) (sub rho b) (sub rho u) (sub rho v) (sub rho w) (sub rho r) (sub rho s).
Proof. unfold combine,PullbackConeComparison.square_chain. now rewrite subst_gencoh. Qed.

Section Transport.
Context (W X a b v w s : tm).
Local Definition U := T W X a b.
Local Definition E := [eq_point_type false 1 U v;U].
Local Definition result u r :=
  eqT (eqq W X a b u w) (target_transport 1 U u v w r s) (combine W X a b u v w r s).
Local Definition center :=
  equality_path_rebase false 1 (eqq W X a b v w)
    (target_transport 1 U v v w (reflT U v) s) s (combine W X a b v v w (reflT U v) s)
    (target_transport_reflexivity 1 U v w s) (square_chain_unit W X a b v w s).
Local Definition motive :=
  eqT (eqq (wk 2 W) (wk 2 X) (wk 2 a) (wk 2 b) (var 1) (wk 2 w))
    (target_transport 1 (wk_ty 2 U) (var 1) (wk 2 v) (wk 2 w) (var 0) (wk 2 s))
    (combine (wk 2 W) (wk 2 X) (wk 2 a) (wk 2 b) (var 1) (wk 2 v) (wk 2 w) (var 0) (wk 2 s)).
Definition square_chain_transport u r :=
  con (ordinary_motive (ePt false 1 U v)) motive center [r;u].

Local Lemma motive_at u r : motive[^ [r;u]] = result u r.
Proof.
  unfold motive,result.
  rewrite subst_eqT,subst_eqq,target_transport_substitution,combine_substitution.
  assert (drop : (wk_ty 2 U)[^ [r;u]] = U).
  { unfold wk_ty. rewrite ren_ty_as_sub.
    transitivity (sub_ty var U).
    - apply sub_ty_comp. intro i. exact (SourceSubstitution.subst_args_cancel_wk [r;u] (var i)).
    - apply sub_ty_identity. intros i; reflexivity. }
  now rewrite drop,!(SourceSubstitution.subst_args_cancel_wk [r;u]).
Qed.

Theorem square_chain_transport_typed Sigma Gamma u r :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma u U) ->
  derivable Sigma (j_tm Gamma v U) ->
  derivable Sigma (j_tm Gamma w U) ->
  derivable Sigma (j_tm Gamma r (eqq W X a b u v)) ->
  derivable Sigma (j_tm Gamma s (eqq W X a b v w)) ->
  derivable Sigma (j_tm Gamma (square_chain_transport u r) (result u r)).
Proof.
  intros checked Wt Xt at' bt ut vt wt rt st.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked vt)) as U_type.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 U)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (equality_point_argument_action Sigma Gamma false 1 U v u r checked U_type vt gap ut rt)
    as [frame _].
  change (derivable Sigma (j_ctx (E ++ Gamma))) in frame.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame Wt) as W'.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame Xt) as X'.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame at') as a'.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame bt) as b'.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame vt) as v'.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame wt) as w'.
  pose proof (weaken_typed_term_aligned _ _ E _ _ checked frame st) as s'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 1 U frame eq_refl) as u'.
  pose proof (variable_derivable Sigma (E ++ Gamma) 0 (eq_point_type false 1 U v) frame eq_refl) as r'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 1) (wk_ty 2 U))) in u'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 0)
    (cell Eq 1 (wk_ty 1 (wk_ty 1 U)) (var 1) (wk 1 (wk 1 v))))) in r'.
  rewrite wk_ty_plus,wk_add in r'.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 0)
    (cell Eq 1 (wk_ty 2 U) (var 1) (wk 2 v)))) in r'.
  cbn [E length] in W',X',a',b',v',w',s'.
  assert (U_shift : wk_ty 2 U = eqm (wk 2 W) (wk 2 X) (wk 2 a) (wk 2 b)).
  { unfold U,T,wk_ty. rewrite ren_ty_as_sub, subst_eqm. now rewrite <- !wk_as_sub. }
  assert (map_shift : forall u v, wk_ty 2 (mapT u v) = mapT (wk 2 u) (wk 2 v)).
  { intros x y. unfold wk_ty. rewrite ren_ty_as_sub.
    change (mapT (sub (fun i => var (2+i)) x) (sub (fun i => var (2+i)) y) = mapT (wk 2 x) (wk 2 y)).
    now rewrite <- !wk_as_sub. }
  rewrite map_shift in a',b'. rewrite U_shift in u',v',w',r'.
  unfold wk_ty in s'. rewrite ren_ty_as_sub,subst_eqq, <- !wk_as_sub in s'.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked u')) as U'.
  assert (gap' : derivable Sigma (j_side (s_gap Eq 1 (eqm (wk 2 W) (wk 2 X) (wk 2 a) (wk 2 b)))))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (target_transport_typed Sigma (E ++ Gamma) 1 _ (var 1) (wk 2 v) (wk 2 w) (var 0) (wk 2 s)
    checked U' gap' u' v' w' r' s') as left'.
  pose proof (PullbackConeComparison.square_chain_typed Sigma (E ++ Gamma) (wk 2 W) (wk 2 X) (wk 2 a) (wk 2 b)
    (var 1) (wk 2 v) (wk 2 w) (var 0) (wk 2 s) W' X' a' b' u' v' w' r' s') as right'.
  assert (motive_type : derivable Sigma (j_ty (E ++ Gamma) motive)).
  { unfold motive. rewrite U_shift. apply equality_type_formation_at_last_gap; [|exact left'|exact right'].
    exact (Logic.proj2 (term_presupposition _ _ _ _ checked left')). }
  assert (guard : derivable Sigma (j_side (s_cells motive)))
    by (eapply derive; [apply r_side|constructor]; discriminate).
  assert (point : derivable Sigma (j_tm Gamma center (motive[^ eq_point_data 1 U v]))).
  { unfold eq_point_data. rewrite motive_at.
    pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ U_type vt) as id_type.
    pose proof (target_transport_typed Sigma Gamma 1 U v v w (reflT U v) s
      checked U_type gap vt vt wt id_type st) as left0.
    pose proof (PullbackConeComparison.square_chain_typed Sigma Gamma W X a b v v w (reflT U v) s
      Wt Xt at' bt vt vt wt id_type st) as right0.
    pose proof (target_transport_reflexivity_typed 1 U v w s Sigma Gamma checked U_type gap vt wt st) as left_unit.
    pose proof (square_chain_unit_typed Sigma Gamma W X a b v w s Wt Xt at' bt vt wt st) as right_unit.
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked st)) as span_type.
    assert (span_gap : derivable Sigma (j_side (s_gap Eq 1 (eqq W X a b v w))))
      by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
    unfold center,result.
    exact (equality_path_rebase_typed Sigma Gamma false 1 _ _ _ _ _ _
      checked span_type span_gap left0 st right0 left_unit right_unit). }
  unfold square_chain_transport. rewrite <- motive_at.
  now apply equality_point_elimination_typed.
Qed.
End Transport.
