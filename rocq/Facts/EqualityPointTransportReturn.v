(* Round trip of endpoint transport in a dependent family of cells. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import AbsolutePositiveDiagonalComparison CompleteSubstitution ConeSubstitution
  ContractionReflexivityTyping DependentCellPairContext EqualityCongruenceTyping EqualityPathTransport
  EqualityPointElimination EqualityTelescopeFormation MorphismTelescopeFormation Presupposition
  RenamingInduction RenamingSound RenamingSyntax ResultTypeFormation SignatureContextSubstitution
  SimultaneousWhiskDiskTyping ContractionReflexivity SourceSubstitution SquareResultCongruence SubstitutionJudgment TypedRenaming.
Import ListNotations.

Local Definition weaken_family k C :=
  sub_ty (up_sub 1 (shift_variables k)) C.

Local Lemma weaken_family_instance k C u :
  (weaken_family k C)[^ [wk k u]] = wk_ty k (C[^ [u]]).
Proof.
  unfold weaken_family,wk_ty. rewrite ren_ty_as_sub.
  pose proof (ConeSubstitution.subst_instantiated_type (shift_variables k) [u] C) as action.
  cbn [length] in action.
  unfold shift_variables in action.
  change (sub_args (fun i => var (k+i)) [u]) with ([sub (fun i => var (k+i)) u]) in action.
  rewrite <- wk_as_sub in action. exact (eq_sym action).
Qed.

Local Lemma weaken_family_formed Sigma Gamma F A C :
  definitions_ok Sigma -> derivable Sigma (j_ctx (F++Gamma)) -> derivable Sigma (j_ty (A::Gamma) C) ->
  derivable Sigma (j_ty (wk_ty (length F) A :: F ++ Gamma) (weaken_family (length F) C)).
Proof.
  intros checked ctx Ct.
  assert (full : derivable Sigma (j_ctx ([C;A]++Gamma))) by now apply reflexivity_context_extend.
  pose proof (weaken_relative_context Sigma Gamma F [C;A] checked ctx full) as image.
  cbn [sub_ctx length app] in image.
  rewrite (RenamingSyntax.sub_ty_ext A _ _ (SignatureContextSubstitution.up_sub_zero _)) in image.
  unfold weaken_family,wk_ty. rewrite ren_ty_as_sub.
  change (derivable Sigma (j_ctx (sub_ty (up_sub 1 (shift_variables (length F))) C ::
    sub_ty (shift_variables (length F)) A :: F ++ Gamma))) in image.
  exact (TypedRenaming.context_head _ _ _ image).
Qed.

Local Lemma weaken_family_cancel k C s :
  length s = k ->
  sub_ty (up_sub 1 (at_ s)) (weaken_family k C) = C.
Proof.
  intro width. unfold weaken_family.
  transitivity (sub_ty var C).
  - apply sub_ty_comp. intros [|i]; [reflexivity|].
    change (sub (up_sub 1 (at_ s)) (up_sub 1 (shift_variables k) (1+i)) = var (S i)).
    rewrite up_sub_shift. change (up_sub 1 (at_ s) (1+(k+i)) = var (S i)).
    rewrite up_sub_shift.
    unfold at_. rewrite nth_overflow by lia. rewrite width.
    replace (k+i-k) with i by lia. reflexivity.
  - apply sub_ty_identity. intro i. reflexivity.
Qed.

Section Return.
Context (left : bool) (g : nat) (A C : ty) (u c : tm).

Local Definition B := C[^ [u]].
Local Definition path0 := refl (inverse_hom g A) u.
Local Definition going v p := equality_point_transport left g A u v p C c.
Local Definition returning v p :=
  equality_point_transport (negb left) g A v u p C (going v p).

Local Definition at_return x :=
  equality_point_transport (negb left) g (wk_ty 1 A) (wk 1 u) (wk 1 u) (wk 1 path0)
    (weaken_family 1 C) x.

Local Definition return_beta := equality_point_transport_beta (negb left) g A u C c.
Local Definition going_beta := equality_point_transport_beta left g A u C c.

Local Lemma at_return_instance x :
  (at_return (var 0))[! [x]] = equality_point_transport (negb left) g A u u path0 C x.
Proof.
  unfold at_return.
  rewrite equality_point_transport_substitution.
  pose proof (EqualityCongruenceTyping.cancel_type_weakening A [x]) as cancel.
  cbn [length] in cancel. rewrite cancel, weaken_family_cancel by reflexivity.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [x]).
Qed.

Local Definition return_gap := gap_of (last_gap (view B)).

Local Definition center_comparison :=
  square_result_congruence return_gap B B (at_return (var 0)) (going u path0) c going_beta.

Local Definition return_seed :=
  equality_path_rebase true return_gap B (returning u path0)
    (equality_point_transport (negb left) g A u u path0 C c) c center_comparison return_beta.

Local Definition return_motive :=
  let A' := wk_ty 2 A in let C' := weaken_family 2 C in
  let u' := wk 2 u in let y := var 1 in let p := var 0 in
  let c' := wk 2 c in
  eqT (wk_ty 2 B)
    (equality_point_transport (negb left) g A' y u' p C'
      (equality_point_transport left g A' u' y p C' c')) c'.

Definition equality_point_transport_return v p :=
  con (ordinary_motive (ePt left g A u)) return_motive return_seed [p;v].

Local Lemma return_motive_instance v p :
  return_motive[^ [p;v]] = eqT B (returning v p) c.
Proof.
  unfold return_motive,returning,going. cbv zeta.
  rewrite subst_eqT, !equality_point_transport_substitution.
  pose proof (EqualityCongruenceTyping.cancel_type_weakening A [p;v]) as cancel_A.
  pose proof (EqualityCongruenceTyping.cancel_type_weakening B [p;v]) as cancel_B.
  cbn [length] in cancel_A,cancel_B. rewrite cancel_A,cancel_B, weaken_family_cancel by reflexivity.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [p;v]).
Qed.

Local Lemma return_operation_formed Sigma Gamma :
  definitions_ok Sigma -> derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma u A) -> derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_ty (A::Gamma) C) -> C <> star ->
  derivable Sigma (j_ty Gamma B) ->
  derivable Sigma (j_tm (B::Gamma) (at_return (var 0)) (wk_ty 1 B)).
Proof.
  intros checked At ut gap Ct cells Bt.
  assert (ctx : derivable Sigma (j_ctx (B::Gamma))) by now apply reflexivity_context_extend.
  pose proof (SimultaneousWhiskDiskTyping.weaken_type_checked Sigma Gamma [B] A checked ctx At) as weak_A.
  pose proof (weaken_family_formed Sigma Gamma [B] A C checked ctx Ct) as weak_C.
  pose proof (weaken_typed_term_aligned Sigma Gamma [B] _ _ checked ctx ut) as weak_u.
  pose proof (variable_derivable Sigma (B::Gamma) 0 B ctx eq_refl) as var_t.
  assert (weak_gap : derivable Sigma (j_side (s_gap Eq g (wk_ty 1 A)))).
  { eapply derive; [apply r_side|constructor]. unfold wk_ty. apply rename_gap. now apply derivable_side_holds in gap. }
  assert (path_t : derivable Sigma (j_tm Gamma path0 (cell Eq g A u u))).
  { unfold path0. apply (refl_at_typed Sigma Gamma g A u u).
    apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in gap. }
  pose proof (weaken_typed_term_aligned Sigma Gamma [B] _ _ checked ctx path_t) as weak_path.
  assert (return_path_t : derivable Sigma (j_tm (B::Gamma) (wk 1 path0)
    (if negb left then cell Eq g (wk_ty 1 A) (wk 1 u) (wk 1 u) else cell Eq g (wk_ty 1 A) (wk 1 u) (wk 1 u))))
    by (destruct left; exact weak_path).
  unfold at_return.
  assert (instance : (weaken_family 1 C)[^[wk 1 u]] = wk_ty 1 B) by apply weaken_family_instance.
  rewrite <- instance.
  eapply (equality_point_transport_typed _ _ (negb left)); try eassumption.
  - eapply derive; [apply r_side|constructor].
    unfold weaken_family,wk_ty. destruct C; [contradiction|discriminate|discriminate].
  - now rewrite instance.
Qed.

Theorem equality_point_transport_return_typed Sigma Gamma v p :
  definitions_ok Sigma -> derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma u A) -> derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_ty (A::Gamma) C) -> C <> star ->
  derivable Sigma (j_tm Gamma c B) -> derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_tm Gamma p (if left then cell Eq g A u v else cell Eq g A v u)) ->
  derivable Sigma (j_tm Gamma (equality_point_transport_return v p) (eqT B (returning v p) c)).
Proof.
  intros checked At ut gap Ct cells ct vt pt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ct)) as Bt.
  assert (C_guard : derivable Sigma (j_side (s_cells (wk_ty 1 C)))).
  { eapply derive; [apply r_side|constructor]. destruct C; [contradiction|discriminate|discriminate]. }
  assert (path0_t : derivable Sigma (j_tm Gamma path0 (cell Eq g A u u))).
  { unfold path0. apply (refl_at_typed Sigma Gamma g A u u).
    apply reflexivity_cell_formation; try assumption. now apply derivable_side_holds in gap. }
  assert (go_path : derivable Sigma (j_tm Gamma path0 (if left then cell Eq g A u u else cell Eq g A u u)))
    by (destruct left; exact path0_t).
  assert (back_path : derivable Sigma (j_tm Gamma path0 (if negb left then cell Eq g A u u else cell Eq g A u u)))
    by (destruct left; exact path0_t).
  pose proof (equality_point_transport_typed Sigma Gamma left g A u u path0 C c
    checked At ut gap Ct C_guard ct ut go_path) as there0.
  pose proof (equality_point_transport_typed Sigma Gamma (negb left) g A u u path0 C (going u path0)
    checked At ut gap Ct C_guard there0 ut back_path) as back0.
  pose proof (equality_point_transport_typed Sigma Gamma (negb left) g A u u path0 C c
    checked At ut gap Ct C_guard ct ut back_path) as return0.
  fold B going in there0,back0,return0. fold returning in back0.
  pose proof (equality_point_transport_beta_typed Sigma Gamma left g A u C c checked At ut gap Ct C_guard ct) as e_go.
  pose proof (equality_point_transport_beta_typed Sigma Gamma (negb left) g A u C c checked At ut gap Ct C_guard ct) as e_back.
  fold path0 B going_beta going in e_go. fold path0 B return_beta in e_back.
  assert (shape : forall x y, eqT B x y = cell Eq return_gap B x y).
  { intros x y. exact (Logic.proj2 (DependentCellPairContext.equality_kind_at_last_gap _ _ _ x y Bt)). }
  assert (valid : derivable Sigma (j_side (s_gap Eq return_gap B))).
  { eapply derive; [apply r_side|constructor].
    exact (Logic.proj1 (DependentCellPairContext.equality_kind_at_last_gap _ _ _ c c Bt)). }
  assert (refl_closed : forall r, derivable Sigma (j_tm Gamma r B) ->
    derivable Sigma (j_tm Gamma (reflT B r) (eqT B r r))).
  { intros r rt. unfold reflT.
    apply AbsolutePositiveDiagonalComparison.reflexive_observation_from_type.
    exact (equality_type_formation_at_last_gap _ _ _ _ _ Bt rt rt). }
  rewrite shape in e_go,e_back.
  pose proof (constant_result_congruence_typed Sigma Gamma return_gap B B (at_return (var 0))
    (going u path0) c going_beta checked Bt Bt valid refl_closed
    (return_operation_formed Sigma Gamma checked At ut gap Ct cells Bt) there0 ct e_go) as center.
  rewrite !at_return_instance,shape in center. fold returning center_comparison in center.
  assert (seed : derivable Sigma (j_tm Gamma return_seed (eqT B (returning u path0) c))).
  { rewrite shape. unfold return_seed.
    eapply equality_path_rebase_typed; eassumption. }
  pose proof (equality_point_argument_action Sigma Gamma left g A u v p checked At ut gap vt pt) as [frame _].
  set (F := [eq_point_type left g A u;A]).
  change (derivable Sigma (j_ctx (F++Gamma))) in frame.
  set (D := F++Gamma).
  fold D in frame.
  pose proof (weaken_family_formed Sigma Gamma F A C checked frame Ct) as weak_C.
  pose proof (SimultaneousWhiskDiskTyping.weaken_type_checked Sigma Gamma F A checked frame At) as weak_A.
  pose proof (SimultaneousWhiskDiskTyping.weaken_type_checked Sigma Gamma F B checked frame Bt) as weak_B.
  pose proof (weaken_typed_term_aligned Sigma Gamma F _ _ checked frame ut) as weak_u.
  pose proof (weaken_typed_term_aligned Sigma Gamma F _ _ checked frame ct) as weak_c.
  change (length F) with 2 in weak_A,weak_B,weak_C,weak_u,weak_c.
  assert (weak_gap : derivable Sigma (j_side (s_gap Eq g (wk_ty 2 A)))).
  { eapply derive; [apply r_side|constructor]. unfold wk_ty. apply rename_gap. now apply derivable_side_holds in gap. }
  assert (variable : derivable Sigma (j_tm D (var 1) (wk_ty 2 A))).
  { exact (variable_derivable Sigma D 1 A frame eq_refl). }
  assert (edge : derivable Sigma (j_tm D (var 0)
    (if left then cell Eq g (wk_ty 2 A) (wk 2 u) (var 1) else cell Eq g (wk_ty 2 A) (var 1) (wk 2 u)))).
  { pose proof (variable_derivable Sigma D 0 (eq_point_type left g A u) frame eq_refl) as edge.
    destruct left.
    - change (derivable Sigma (j_tm D (var 0) (cell Eq g (wk_ty 1 (wk_ty 1 A)) (wk 1 (wk 1 u)) (var 1)))) in edge.
      now rewrite wk_ty_plus,wk_add in edge.
    - change (derivable Sigma (j_tm D (var 0) (cell Eq g (wk_ty 1 (wk_ty 1 A)) (var 1) (wk 1 (wk 1 u))))) in edge.
      now rewrite wk_ty_plus,wk_add in edge. }
  set (C' := weaken_family 2 C).
  set (A' := wk_ty 2 A).
  set (u' := wk 2 u).
  set (c' := wk 2 c).
  fold D C' A' u' c' in weak_A,weak_B,weak_C,weak_u,weak_c,variable,edge,weak_gap.
  assert (cells' : derivable Sigma (j_side (s_cells (wk_ty 1 C')))).
  { eapply derive; [apply r_side|constructor]. unfold C',weaken_family,wk_ty.
    destruct C; [contradiction|discriminate|discriminate]. }
  assert (instance_u : C'[^ [u']] = wk_ty 2 B) by apply weaken_family_instance.
  pose proof weak_c as c'_t. rewrite <- instance_u in c'_t.
  pose proof (equality_point_transport_typed Sigma D left g A' u' (var 1) (var 0) C' c'
    checked weak_A weak_u weak_gap weak_C cells' c'_t variable edge) as there.
  assert (back_edge : derivable Sigma (j_tm D (var 0)
    (if negb left then cell Eq g A' (var 1) u' else cell Eq g A' u' (var 1)))) by (destruct left; exact edge).
  pose proof (equality_point_transport_typed Sigma D (negb left) g A' (var 1) u' (var 0) C' _
    checked weak_A variable weak_gap weak_C cells' there weak_u back_edge) as back.
  rewrite instance_u in back.
  assert (M : derivable Sigma (j_ty (F++Gamma) return_motive)).
  { unfold return_motive. fold A' C' u' c'. apply equality_type_formation_at_last_gap; assumption. }
  assert (M_guard : derivable Sigma (j_side (s_cells return_motive))).
  { eapply derive; [apply r_side|constructor]. discriminate. }
  assert (point : derivable Sigma (j_tm Gamma return_seed (return_motive[^ eq_point_data g A u]))).
  { unfold eq_point_data. rewrite return_motive_instance. exact seed. }
  pose proof (equality_point_elimination_typed Sigma Gamma left g A u v p return_motive return_seed
    At ut gap M M_guard point vt pt) as result.
  rewrite return_motive_instance in result. exact result.
Qed.
End Return.

Section Congruence.
Context (left : bool) (g : nat) (A C : ty) (u v p : tm).

Local Definition from_type := C[^ [u]].
Local Definition to_type := C[^ [v]].
Local Definition op z := equality_point_transport left g A u v p C z.
Local Definition under_operation :=
  equality_point_transport left g (wk_ty 1 A) (wk 1 u) (wk 1 v) (wk 1 p)
    (weaken_family 1 C) (var 0).

Definition equality_point_transport_congruence x y k :=
  square_result_congruence (gap_of (last_gap (view from_type))) from_type to_type under_operation x y k.

Local Lemma under_operation_instance x : under_operation[![x]] = op x.
Proof.
  unfold under_operation,op.
  rewrite equality_point_transport_substitution.
  pose proof (EqualityCongruenceTyping.cancel_type_weakening A [x]) as cancel.
  cbn [length] in cancel.
  rewrite cancel, weaken_family_cancel by reflexivity.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [x]).
Qed.

Theorem equality_point_transport_congruence_typed Sigma Gamma x y k :
  definitions_ok Sigma -> derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_tm Gamma u A) -> derivable Sigma (j_tm Gamma v A) ->
  derivable Sigma (j_side (s_gap Eq g A)) ->
  derivable Sigma (j_tm Gamma p (if left then cell Eq g A u v else cell Eq g A v u)) ->
  derivable Sigma (j_ty (A::Gamma) C) -> C <> star ->
  derivable Sigma (j_tm Gamma x from_type) -> derivable Sigma (j_tm Gamma y from_type) ->
  derivable Sigma (j_tm Gamma k (eqT from_type x y)) ->
  derivable Sigma (j_tm Gamma (equality_point_transport_congruence x y k) (eqT to_type (op x) (op y))).
Proof.
  intros checked At ut vt gap pt Ct cells xt yt kt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked xt)) as Bt.
  assert (ctx : derivable Sigma (j_ctx (from_type::Gamma))) by now apply reflexivity_context_extend.
  pose proof (SimultaneousWhiskDiskTyping.weaken_type_checked Sigma Gamma [from_type] A checked ctx At) as weak_A.
  pose proof (weaken_family_formed Sigma Gamma [from_type] A C checked ctx Ct) as weak_C.
  pose proof (weaken_typed_term_aligned Sigma Gamma [from_type] _ _ checked ctx ut) as weak_u.
  pose proof (weaken_typed_term_aligned Sigma Gamma [from_type] _ _ checked ctx vt) as weak_v.
  pose proof (weaken_typed_term_aligned Sigma Gamma [from_type] _ _ checked ctx pt) as weak_p.
  pose proof (variable_derivable Sigma (from_type::Gamma) 0 from_type ctx eq_refl) as var_t.
  assert (weak_gap : derivable Sigma (j_side (s_gap Eq g (wk_ty 1 A)))).
  { eapply derive; [apply r_side|constructor]. unfold wk_ty. apply rename_gap. now apply derivable_side_holds in gap. }
  assert (weak_path : derivable Sigma (j_tm (from_type::Gamma) (wk 1 p)
    (if left then cell Eq g (wk_ty 1 A) (wk 1 u) (wk 1 v) else cell Eq g (wk_ty 1 A) (wk 1 v) (wk 1 u))))
    by (destruct left; exact weak_p).
  assert (under_typed : derivable Sigma (j_tm (from_type::Gamma) under_operation (wk_ty 1 to_type))).
  { unfold under_operation,to_type. rewrite <- (weaken_family_instance 1 C v).
    eapply equality_point_transport_typed; try eassumption.
    - eapply derive; [apply r_side|constructor].
      unfold weaken_family,wk_ty. destruct C; [contradiction|discriminate|discriminate].
    - now rewrite weaken_family_instance. }
  assert (C_guard : derivable Sigma (j_side (s_cells (wk_ty 1 C)))).
  { eapply derive; [apply r_side|constructor]. destruct C; [contradiction|discriminate|discriminate]. }
  pose proof (equality_point_transport_typed Sigma Gamma left g A u v p C x
    checked At ut gap Ct C_guard xt vt pt) as ox.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked ox)) as to_t.
  destruct (DependentCellPairContext.equality_kind_at_last_gap _ _ _ x y Bt) as [raw_gap shape].
  cbv zeta in raw_gap,shape. rewrite shape in kt.
  assert (from_gap : derivable Sigma (j_side (s_gap Eq (gap_of (last_gap (view from_type))) from_type)))
    by (eapply derive; [apply r_side|constructor]; exact raw_gap).
  assert (result_refl : forall r, derivable Sigma (j_tm Gamma r to_type) ->
    derivable Sigma (j_tm Gamma (reflT to_type r) (eqT to_type r r))).
  { intros r rtype. unfold reflT. apply AbsolutePositiveDiagonalComparison.reflexive_observation_from_type.
    exact (equality_type_formation_at_last_gap _ _ _ _ _ to_t rtype rtype). }
  pose proof (constant_result_congruence_typed Sigma Gamma _ from_type to_type under_operation x y k
    checked Bt to_t from_gap result_refl under_typed xt yt kt) as typed.
  now rewrite !under_operation_instance in typed.
Qed.
End Congruence.
