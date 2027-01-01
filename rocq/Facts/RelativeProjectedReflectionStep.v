(* Preserve the open retraction unit and evaluated field comparison by one successor. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ConstantResultComposition ContractionReflexivityTyping
  DiagonalComparedFields Presupposition EqualityPointElimination EqualityPathTransport RelativeProjectedReflectionWeakening
  RelativeOnePairSubstitution RelativeProjectedTowerCenter RelativeProjectedTowerInstance RelativeProjectedTowerJudgments RelativeProjectedTowerOpen
  RelativeProjectedTowerReflect RelativeProjectedTowerSubstitution RelativeProjectedTowerSuccessor RelativeProjectedTowerSyntax
  RelativeProjectedTowerWeakening RenamingSound RenamingSyntax ResultTypeFormation SourceSubstitution
  TypedRenaming UnaryPostCongruence UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.

Local Lemma open_body_under_one t h :
  (sub (up_sub 1 (fun i => var (1+i))) t)[! [h]] = compose_open_terms t h.
Proof.
  unfold compose_open_terms. apply sub_tm_comp.
  intros [|i]; [reflexivity|].
  change (sub (at_ [h]) (up_sub 1 (fun j => var (1+j)) (1+i)) = var (1+i)).
  rewrite up_sub_shift. change (at_ [h] (2+i) = var (1+i)).
  destruct i; reflexivity.
Qed.

Local Lemma open_body_at_comparison t :
  (sub (up_sub 1 (fun i => var (3+i))) t)[! [var 2]] = wk 2 t.
Proof.
  rewrite wk_as_sub. apply sub_tm_comp.
  intros [|i]; [reflexivity|].
  change (sub (at_ [var 2]) (up_sub 1 (fun j => var (3+j)) (1+i)) = var (3+i)).
  rewrite up_sub_shift. change (at_ [var 2] (4+i) = var (3+i)).
  destruct i; reflexivity.
Qed.

Section Successor.
Context (Sigma : list opaque) (Gamma : list ty).
Context (W X B p D d x y : tm) (level : relative_projected_level).
Local Definition H := relative_raw_hom level.
Local Definition Raw := ty_of H.
Local Definition A := RelativeProjectedTowerSyntax.A D d level.
Local Definition next := relative_projected_successor_level W X B p D d x y level.
Local Definition P := ty_of (relative_raw_hom next).
Local Definition Q := RelativeProjectedTowerSyntax.A D d next.
Local Definition C := RelativeProjectedTowerSyntax.C W X next.
Local Definition R := RelativeProjectedTowerSyntax.R W X B p next.
Local Definition F := UnaryPostCongruence.F W X D d (faces (relative_raw_hom next)).
Local Definition post := relative_projected_successor_native D d level x y.
Local Definition g_open := relative_projected_successor_recover W X D d level x y.

Local Lemma shifted_open_fields (based : base_of H <> None) (positive : faces H <> []) :
  let rho3 := fun i => var (3+i) in
  let L3 := relative_projected_level_substitution level rho3 in
  let J3 := relative_projected_successor_hom (wk 3 W) (wk 3 X) (wk 3 B) (wk 3 p) (wk 3 D) (wk 3 d)
    L3 (wk 3 x) (wk 3 y) (var 2) in
  let b3 := relative_projected_successor_base (wk 3 W) (wk 3 X) (wk 3 B) (wk 3 p) (wk 3 D) (wk 3 d)
    L3 (wk 3 x) (wk 3 y) (var 2) in
  sub_hom (fun i => var (2+i)) (relative_open_hom W X next) = J3 /\
  wk 2 (relative_open_base next) = b3.
Proof.
  intros rho3 L3 J3 b3.
  assert (open_shape : relative_open_hom W X next = relative_projected_successor_open_hom W X B p D d x y level).
  { symmetry. apply relative_projected_successor_open_shape. }
  rewrite open_shape. unfold next,relative_projected_successor_level. cbn [relative_open_base].
  unfold relative_projected_successor_open_hom,relative_projected_successor_open_base,RelativeProjectedTowerSyntax.open_level.
  set (L1 := relative_projected_level_substitution level (fun i => var (1+i))).
  assert (L1_based : base_of (relative_raw_hom L1) <> None).
  { unfold H in based. unfold L1,relative_projected_level_substitution,RelativeProjectedTowerSyntax.H.
    cbn [relative_raw_hom]. destruct (relative_raw_hom level) as [[domain|] g fs]; [discriminate|contradiction]. }
  assert (L1_positive : faces (relative_raw_hom L1) <> []).
  { unfold H in positive. unfold L1,relative_projected_level_substitution,RelativeProjectedTowerSyntax.H.
    cbn [relative_raw_hom sub_hom faces]. intro empty. apply positive. now apply map_eq_nil in empty. }
  assert (level_move : relative_projected_level_substitution L1 (fun i => var (2+i)) = L3).
  { unfold L1,L3,rho3. apply relative_projected_level_substitution_comp. intro i. reflexivity. }
  destruct (relative_projected_successor_fields_substitution (fun i => var (2+i)) (wk 1 W) (wk 1 X)
    (wk 1 B) (wk 1 p) (wk 1 D) (wk 1 d) L1 (wk 1 x) (wk 1 y) (var 0) L1_based L1_positive) as [C_at base_at].
  unfold RelativeProjectedTowerSubstitution.changed in C_at,base_at.
  rewrite level_move in C_at,base_at.
  rewrite <- !wk_as_sub, !wk_add in C_at,base_at.
  exact (conj C_at base_at).
Qed.

Theorem relative_projected_successor_reflection :
  definitions_ok Sigma ->
  relative_projected_level_typed Sigma Gamma W X B p D d level ->
  relative_projected_level_reflection Sigma Gamma W X B p D d level ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma D star) ->
  derivable Sigma (j_tm Gamma d (mapT X D)) ->
  derivable Sigma (j_tm Gamma x Raw) ->
  derivable Sigma (j_tm Gamma y Raw) ->
  relative_projected_level_reflection Sigma Gamma W X B p D d next.
Proof.
  intros checked typed (G & unit & eta & G_t & unit_t & eta_t) Wt Xt Bt pt Dt dt xt yt.
  pose proof (relative_projected_successor_typed Sigma Gamma W X B p D d x y level
    checked typed Wt Xt Bt pt Dt dt xt yt) as next_t.
  pose proof (relative_level_raw_formed _ _ _ _ _ _ _ _ _ next_t) as Pt.
  pose proof (relative_level_posted_formed _ _ _ _ _ _ _ _ _ next_t) as Qt.
  pose proof (relative_level_open_over_formed _ _ _ _ _ _ _ _ _ next_t) as Rt.
  change (derivable Sigma (j_ty Gamma P)) in Pt.
  change (derivable Sigma (j_ty Gamma Q)) in Qt.
  change (derivable Sigma (j_ty (C :: Q :: Gamma) R)) in Rt.
  pose proof (relative_level_raw_shape _ _ _ _ _ _ _ _ _ typed) as H_shape.
  assert (based : base_of H <> None) by (unfold H; rewrite H_shape at 1; discriminate).
  assert (positive : faces H <> []) by exact (relative_level_raw_nonempty _ _ _ _ _ _ _ _ _ typed).
  assert (raw_gap : gap_of H = 1) by (unfold H; rewrite H_shape at 1; reflexivity).
  assert (post_gap : unary_post_gap H = 1) by (unfold H,unary_post_gap; rewrite H_shape at 1 2; reflexivity).
  assert (P_shape : P = cell Eq 1 Raw x y).
  { unfold P,next,relative_projected_successor_level. cbn [relative_raw_hom].
    rewrite ReflexivityTemplate.reflexivity_type_add_face. fold H Raw. now rewrite raw_gap. }
  assert (Q_shape : Q = cell Eq 1 A (RelativeProjectedTowerSyntax.native D d level x)
    (RelativeProjectedTowerSyntax.native D d level y)).
  { unfold Q,RelativeProjectedTowerSyntax.A,next,relative_projected_successor_level,RelativeProjectedTowerSyntax.H.
    cbn [relative_raw_hom]. rewrite unary_post_result_type_snoc. fold H. now rewrite post_gap. }
  assert (Fnative : RelativeProjectedTowerJudgments.open_native D d next = F).
  { apply relative_projected_open_native_body. exact (relative_level_raw_shape _ _ _ _ _ _ _ _ _ next_t). }
  assert (G'_t : derivable Sigma (j_tm (Q :: Gamma) (g_open G unit) (wk_ty 1 P))).
  { rewrite P_shape,Q_shape. exact (relative_projected_successor_recover_typed Sigma Gamma W X B p D d level x y G unit
      checked typed G_t unit_t Wt Xt Dt dt xt yt). }
  set (raw_frame := [P]).
  pose proof (reflexivity_context_extend _ _ _ Pt) as Pctx.
  set (rho1 := fun i => var (1+i)).
  set (L1 := relative_projected_level_substitution level rho1).
  pose proof (relative_projected_level_weaken Sigma Gamma raw_frame W X B p D d level checked Pctx typed) as L1_t.
  change (relative_projected_level_typed Sigma (P :: Gamma) (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 D) (wk 1 d) L1) in L1_t.
  destruct (relative_projected_level_reflection_weaken Sigma Gamma raw_frame W X B p D d level G unit eta
    checked Pctx typed L1_t G_t unit_t eta_t) as [G1 [U1 _]].
  pose proof (fun t T tt => weaken_typed_term_aligned Sigma Gamma [P] t T checked Pctx tt) as weak1.
  assert (S1 : wk_ty 1 Raw = ty_of (relative_raw_hom L1)).
  { unfold wk_ty,Raw,H,L1,rho1. now rewrite ren_ty_as_sub, <- ty_of_substitution. }
  assert (x1 : derivable Sigma (j_tm (P :: Gamma) (wk 1 x) (ty_of (relative_raw_hom L1))))
    by (rewrite <- S1; exact (weak1 _ _ xt)).
  assert (y1 : derivable Sigma (j_tm (P :: Gamma) (wk 1 y) (ty_of (relative_raw_hom L1))))
    by (rewrite <- S1; exact (weak1 _ _ yt)).
  pose proof (variable_derivable Sigma (P :: Gamma) 0 P Pctx eq_refl) as one_var.
  change (derivable Sigma (j_tm (P :: Gamma) (var 0) (wk_ty 1 P))) in one_var.
  assert (P1_shape : wk_ty 1 P = cell Eq 1 (ty_of (relative_raw_hom L1)) (wk 1 x) (wk 1 y)).
  { rewrite P_shape, <- S1. unfold wk_ty. rewrite !ren_ty_as_sub, !wk_as_sub. reflexivity. }
  rewrite P1_shape in one_var.
  destruct (relative_projected_successor_recover_unit_at Sigma (P :: Gamma) (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p)
    (wk 1 D) (wk 1 d) L1 (wk 1 x) (wk 1 y) _ _ (var 0) checked L1_t G1 U1
    (weak1 _ _ Wt) (weak1 _ _ Xt) (weak1 _ _ Dt) (weak1 _ _ dt) x1 y1 one_var) as [unit' unit'_t].
  pose proof (relative_projected_successor_recover_substitution Sigma Gamma W X B p D d level x y rho1 G unit
    typed) as recover1.
  unfold rho1 in recover1. rewrite <- (wk_as_sub 1 W), <- (wk_as_sub 1 X),
    <- (wk_as_sub 1 D), <- (wk_as_sub 1 d), <- (wk_as_sub 1 x), <- (wk_as_sub 1 y) in recover1.
  assert (post1 : relative_projected_successor_native (wk 1 D) (wk 1 d) L1 (wk 1 x) (wk 1 y) (var 0) = F).
  { rewrite <- Fnative. symmetry. apply RelativeProjectedTowerSuccessor.reindex_native. }
  change (derivable Sigma (j_tm (P :: Gamma) unit'
    (eqT (cell Eq 1 (ty_of (relative_raw_hom L1)) (wk 1 x) (wk 1 y))
      ((relative_projected_successor_recover (wk 1 W) (wk 1 X) (wk 1 D) (wk 1 d) L1
        (wk 1 x) (wk 1 y) (sub (up_sub 1 rho1) G) (sub (up_sub 1 rho1) unit))[! [
        relative_projected_successor_native (wk 1 D) (wk 1 d) L1 (wk 1 x) (wk 1 y) (var 0)]]) (var 0)))) in unit'_t.
  rewrite post1, <- S1 in unit'_t. unfold L1,rho1 in unit'_t.
  rewrite <- recover1,open_body_under_one in unit'_t.
  assert (unit_out : derivable Sigma (j_tm (P :: Gamma) unit'
    (RelativeProjectedTowerJudgments.returns W X D d next (g_open G unit)))).
  { change (derivable Sigma (j_tm (P :: Gamma) unit'
      (eqT (wk_ty 1 P) (compose_open_terms (g_open G unit) F) (var 0)))).
    rewrite P1_shape, <- S1. exact unit'_t. }
  set (E := [R;C;Q]).
  pose proof (reflexivity_context_extend _ _ _ Rt) as E_t.
  change (derivable Sigma (j_ctx (E ++ Gamma))) in E_t.
  set (rho3 := fun i => var (3+i)).
  set (L3 := relative_projected_level_substitution level rho3).
  pose proof (relative_projected_level_weaken Sigma Gamma E W X B p D d level checked E_t typed) as L3_t.
  change (relative_projected_level_typed Sigma (E ++ Gamma) (wk 3 W) (wk 3 X) (wk 3 B) (wk 3 p) (wk 3 D) (wk 3 d) L3) in L3_t.
  destruct (relative_projected_level_reflection_weaken Sigma Gamma E W X B p D d level G unit eta
    checked E_t typed L3_t G_t unit_t eta_t) as [G3 [U3 eta3]].
  pose proof (fun t T tt => weaken_typed_term_aligned Sigma Gamma [R;C;Q] t T checked E_t tt) as weak3.
  assert (S3 : wk_ty 3 Raw = ty_of (relative_raw_hom L3)).
  { unfold wk_ty,Raw,H,L3,rho3. now rewrite ren_ty_as_sub, <- ty_of_substitution. }
  assert (x3 : derivable Sigma (j_tm (E ++ Gamma) (wk 3 x) (ty_of (relative_raw_hom L3))))
    by (rewrite <- S3; exact (weak3 _ _ xt)).
  assert (y3 : derivable Sigma (j_tm (E ++ Gamma) (wk 3 y) (ty_of (relative_raw_hom L3))))
    by (rewrite <- S3; exact (weak3 _ _ yt)).
  set (J3 := relative_projected_successor_hom (wk 3 W) (wk 3 X) (wk 3 B) (wk 3 p) (wk 3 D) (wk 3 d)
    L3 (wk 3 x) (wk 3 y) (var 2)).
  set (b3 := relative_projected_successor_base (wk 3 W) (wk 3 X) (wk 3 B) (wk 3 p) (wk 3 D) (wk 3 d)
    L3 (wk 3 x) (wk 3 y) (var 2)).
  pose proof (variable_derivable Sigma (E ++ Gamma) 2 Q E_t eq_refl) as q3.
  pose proof (variable_derivable Sigma (E ++ Gamma) 1 C E_t eq_refl) as e3.
  pose proof (variable_derivable Sigma (E ++ Gamma) 0 R E_t eq_refl) as r3.
  pose proof (shifted_open_fields based positive) as [J3_shape b3_shape].
  fold rho3 L3 J3 b3 in J3_shape,b3_shape.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 1) (wk_ty 2 C))) in e3.
  unfold wk_ty,C,RelativeProjectedTowerSyntax.C in e3.
  rewrite ren_ty_as_sub, <- ty_of_substitution,J3_shape in e3.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 0) (wk_ty 1 R))) in r3.
  unfold wk_ty,R,RelativeProjectedTowerSyntax.R in r3.
  rewrite ren_ty_as_sub,diagonal_compared_over_substitution in r3.
  2: unfold relative_open_hom; discriminate.
  2: unfold relative_open_hom; cbn [with_face faces sub_hom]; intro empty;
    apply map_eq_nil in empty; apply app_eq_nil in empty; destruct empty as [_ impossible]; discriminate.
  rewrite (RelativeOnePairSubstitution.sub_hom_comp _ _ _ (fun i => var (2+i))) in r3 by reflexivity.
  rewrite J3_shape in r3.
  rewrite <- (wk_as_sub 1 (wk 2 B)), <- (wk_as_sub 1 (wk 2 p)),
    <- (wk_as_sub 1 (wk 1 (relative_open_base next))), !wk_add in r3.
  cbn [Nat.add] in r3. rewrite b3_shape in r3.
  change (derivable Sigma (j_tm (E ++ Gamma) (var 2) (wk_ty 3 Q))) in q3.
  assert (Q3 : wk_ty 3 Q = cell Eq 1 (RelativeProjectedTowerSyntax.A (wk 3 D) (wk 3 d) L3)
    (RelativeProjectedTowerSyntax.native (wk 3 D) (wk 3 d) L3 (wk 3 x))
    (RelativeProjectedTowerSyntax.native (wk 3 D) (wk 3 d) L3 (wk 3 y))).
  { rewrite Q_shape. unfold wk_ty. rewrite ren_ty_as_sub.
    change (cell Eq 1 (sub_ty rho3 A) (sub rho3 (RelativeProjectedTowerSyntax.native D d level x))
      (sub rho3 (RelativeProjectedTowerSyntax.native D d level y)) =
      cell Eq 1 (RelativeProjectedTowerSyntax.A (wk 3 D) (wk 3 d) L3)
        (RelativeProjectedTowerSyntax.native (wk 3 D) (wk 3 d) L3 (wk 3 x))
        (RelativeProjectedTowerSyntax.native (wk 3 D) (wk 3 d) L3 (wk 3 y))).
    unfold A. rewrite RelativeProjectedTowerSubstitution.A_substitution,
      !RelativeProjectedTowerSubstitution.native_substitution by assumption.
    unfold rho3. now rewrite <- !wk_as_sub. }
  rewrite Q3 in q3.
  destruct (relative_projected_successor_reflects Sigma (E ++ Gamma) (wk 3 W) (wk 3 X) (wk 3 B) (wk 3 p)
    (wk 3 D) (wk 3 d) L3 (wk 3 x) (wk 3 y) (var 2) (var 1) (var 0) _ _ _
    checked L3_t G3 U3 eta3 (weak3 _ _ Wt) (weak3 _ _ Xt) (weak3 _ _ Bt) (weak3 _ _ pt)
    (weak3 _ _ Dt) (weak3 _ _ dt) x3 y3 q3 e3 r3) as [chosen_t [inverse inverse_t]].
  set (chosen := wk 2 (g_open G unit)).
  pose proof (relative_projected_successor_recover_substitution Sigma Gamma W X B p D d level x y rho3 G unit
    typed) as recover3.
  unfold rho3 in recover3. rewrite <- (wk_as_sub 3 W), <- (wk_as_sub 3 X),
    <- (wk_as_sub 3 D), <- (wk_as_sub 3 d), <- (wk_as_sub 3 x), <- (wk_as_sub 3 y) in recover3.

  set (open3 := relative_projected_successor_recover (wk 3 W) (wk 3 X) (wk 3 D) (wk 3 d) L3
    (wk 3 x) (wk 3 y) (sub (up_sub 1 rho3) G) (sub (up_sub 1 rho3) unit)).
  change (sub (up_sub 1 rho3) (g_open G unit) = open3) in recover3.
  set (image3 := relative_projected_successor_native (wk 3 D) (wk 3 d) L3 (wk 3 x) (wk 3 y)).
  change (derivable Sigma (j_tm (E ++ Gamma) (open3[! [var 2]])
    (cell Eq 1 (ty_of (relative_raw_hom L3)) (wk 3 x) (wk 3 y)))) in chosen_t.
  change (derivable Sigma (j_tm (E ++ Gamma) inverse
    (eqT (cell Eq 1 (RelativeProjectedTowerSyntax.A (wk 3 D) (wk 3 d) L3)
      (RelativeProjectedTowerSyntax.native (wk 3 D) (wk 3 d) L3 (wk 3 x))
      (RelativeProjectedTowerSyntax.native (wk 3 D) (wk 3 d) L3 (wk 3 y)))
    (image3 (open3[! [var 2]])) (var 2)))) in inverse_t.
  assert (choice : open3[! [var 2]] = chosen).
  { rewrite <- recover3. unfold rho3,chosen. apply open_body_at_comparison. }
  rewrite choice in chosen_t,inverse_t.
  pose proof (relative_level_raw_shape _ _ _ _ _ _ _ _ _ next_t) as next_shape.
  assert (next_based : base_of (relative_raw_hom next) <> None) by (rewrite next_shape at 1; discriminate).
  assert (native_chosen :
    relative_projected_successor_native (wk 3 D) (wk 3 d) L3 (wk 3 x) (wk 3 y) chosen =
    wk 2 (compose_open_terms F (g_open G unit))).
  { assert (F3 : sub (up_sub 1 rho3) F =
      RelativeProjectedTowerJudgments.open_native (wk 3 D) (wk 3 d) (relative_projected_level_substitution next rho3)).
    { rewrite <- Fnative,relative_projected_native_open_substitution by exact next_based.
      unfold rho3. now rewrite <- !wk_as_sub. }
    assert (app3 :
      (RelativeProjectedTowerJudgments.open_native (wk 3 D) (wk 3 d)
        (relative_projected_level_substitution next rho3))[! [chosen]] =
      relative_projected_successor_native (wk 3 D) (wk 3 d) L3 (wk 3 x) (wk 3 y) chosen).
    {
      (* Drop the newly inserted raw-variable binder on the native term. *)
      rewrite RelativeProjectedTowerInstance.native_open_at.
      - cbv beta delta [RelativeProjectedTowerInstance.native RelativeProjectedTowerSyntax.native
          relative_projected_successor_native RelativeProjectedTowerSyntax.H next L3
          relative_projected_level_substitution relative_projected_successor_level].
        cbn [relative_raw_hom]. rewrite NamedTermSubstitution.subst_hom_with_face.
        unfold rho3. now rewrite <- !wk_as_sub.
      - unfold relative_projected_level_substitution,RelativeProjectedTowerSyntax.H. cbn [relative_raw_hom].
        destruct (relative_raw_hom next) as [[domain|] gap chain]; [discriminate|contradiction]. }
    rewrite <- app3, <- F3.
    unfold chosen. rewrite <- open_body_at_comparison, <- compose_open_terms_instance, <- compose_open_terms_substitution.
    unfold rho3. apply open_body_at_comparison. }
  set (Qlift := wk_ty 3 Q).
  assert (q3_form : derivable Sigma (j_ty (E ++ Gamma) Qlift)).
  { exact (SimultaneousWhiskDiskTyping.weaken_type_checked Sigma Gamma E Q checked E_t Qt). }
  assert (qlift_shape : exists T u v, Qlift = cell Eq 1 T u v).
  { unfold Qlift. rewrite Q_shape. do 3 eexists; reflexivity. }
  assert (q_equality : forall u v, eqT Qlift u v = cell Eq 1 Qlift u v).
  { destruct qlift_shape as (T & u & v & ->). intros.
    exact (formed_higher_equality_type _ _ _ _ _ _ _ _ q3_form). }
  assert (q_gap : derivable Sigma (j_side (s_gap Eq 1 Qlift))).
  { destruct qlift_shape as (T & u & v & ->). eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  change (derivable Sigma (j_tm (E ++ Gamma) inverse (eqT
    (cell Eq 1 (RelativeProjectedTowerSyntax.A (wk 3 D) (wk 3 d) L3)
      (RelativeProjectedTowerSyntax.native (wk 3 D) (wk 3 d) L3 (wk 3 x))
      (RelativeProjectedTowerSyntax.native (wk 3 D) (wk 3 d) L3 (wk 3 y)))
    (relative_projected_successor_native (wk 3 D) (wk 3 d) L3 (wk 3 x) (wk 3 y) chosen) (var 2)))) in inverse_t.
  rewrite <- Q3,native_chosen in inverse_t. rewrite <- Q3 in q3. fold Qlift in inverse_t,q3.
  assert (id : derivable Sigma (j_tm (E ++ Gamma) (reflT Qlift (var 2)) (eqT Qlift (var 2) (var 2)))).
  { destruct qlift_shape as (T & u & v & ->).
    exact (formed_higher_reflexivity_typed _ _ _ _ _ _ _ q3_form q3). }
  rewrite q_equality in inverse_t,id.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2
    (term_presupposition _ _ _ _ checked inverse_t))) as [Fchosen_t _].
  pose proof (equality_path_rebase_typed Sigma (E ++ Gamma) false 1 Qlift
    (var 2) (var 2) (wk 2 (compose_open_terms F (g_open G unit))) _ _
    checked q3_form q_gap q3 q3 Fchosen_t id inverse_t) as eta_out.
  rewrite <- q_equality in eta_out.
  assert (cover_shape : wk_ty 2 (RelativeProjectedTowerJudgments.covers W X D d next (g_open G unit)) =
    eqT Qlift (var 2) (wk 2 (compose_open_terms F (g_open G unit)))).
  { change (wk_ty 2 (eqT (wk_ty 1 Q) (var 0) (compose_open_terms F (g_open G unit))) =
      eqT Qlift (var 2) (wk 2 (compose_open_terms F (g_open G unit)))).
    unfold wk_ty at 1. rewrite ren_ty_as_sub,subst_eqT, <- !wk_as_sub.
    replace (sub_ty (fun i => var (2+i)) (wk_ty 1 Q)) with (wk_ty 2 (wk_ty 1 Q)).
    - now rewrite wk_ty_plus.
    - unfold wk_ty at 1. now rewrite ren_ty_as_sub. }
  exists (g_open G unit),unit'. eexists. split; [exact G'_t|]. split; [exact unit_out|].
  rewrite cover_shape. exact eta_out.
Qed.
End Successor.
