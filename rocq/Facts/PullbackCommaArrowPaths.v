(* The endpoint transports in the pullback comparison of the universal arrow. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeProjectionFormation FamilyPullbackCommaTyping FamilyPullbackLifts FibrationCommaFormation
  FibrationUnaryWhiskering LaxCommaCellComponent LaxCommaProjectionTransport LaxCommaTransport ProductProjectionTyping
  PullbackCommaProjectionTransport PullbackFormation PullbackLiftTotalArrow PullbackSourcePathCancellation
  SelfPullPasteFormation SourceSubstitution UnaryArrowTransport.
Import ListNotations.

(* Resolve the displayed endpoint names before expanding the raw maps. *)
Local Opaque thenm postc.

Local Lemma lax_comma_first_beta_span variance side E X p W e x z :
  let R := comma_sg variance side E X p in let args := [z; x; e; W] in
  let T := gen R 0 in let h := lft R args 0 in let h1 := lft R args 1 in
  let D := part_at R args 1 in let f := [h; T] in
  cone_beta R args 1 = span (mH W E) (carried_ D f) (thenm W T E h (gen R 1)) e h1 (drop_ D f).
Proof.
  intros R args T h h1 D f.
  assert (H : type_ D = mH W E).
  { change (mH W ((wk (length [W]) E)[! [W]]) = mH W E).
    now rewrite SourceSubstitution.subst_args_cancel_wk. }
  change (glue (type_ D) [carried_ D f; thenm W T (output (type_ D)) h (gen R 1); e]
    [(0, 1, h1); (0, 2, drop_ D f)] 1 2 =
    span (mH W E) (carried_ D f) (thenm W T E h (gen R 1)) e h1 (drop_ D f)).
  now rewrite H.
Qed.

Local Lemma lax_comma_second_beta_span variance side E X p W e x z :
  let R := comma_sg variance side E X p in let args := [z; x; e; W] in
  let T := gen R 0 in let h := lft R args 0 in let h1 := lft R args 1 in let h2 := lft R args 2 in
  let D := part_at R args 2 in let f := [h1; h; gen R 1; T] in
  cone_beta R args 2 = span (mH W X) (carried_ D f) (thenm W T X h (gen R 2)) x h2 (drop_ D f).
Proof.
  intros R args T h h1 h2 D f.
  assert (H : type_ D = mH W X).
  { change (mH W ((wk (length [e; W]) X)[! [e; W]]) = mH W X).
    now rewrite SourceSubstitution.subst_args_cancel_wk. }
  change (glue (type_ D) [carried_ D f; thenm W T (output (type_ D)) h (gen R 2); x]
    [(0, 1, h2); (0, 2, drop_ D f)] 1 2 =
    span (mH W X) (carried_ D f) (thenm W T X h (gen R 2)) x h2 (drop_ D f)).
  now rewrite H.
Qed.

Local Definition comma_source_cancellation_type variance side E X p W e x z :=
  let R := comma_sg variance side E X p in let args := [z; x; e; W] in
  let T := gen R 0 in let h := lft R args 0 in let h1 := lft R args 1 in
  let D := part_at R args 1 in let f := [h; T] in
  pullback_source_path_cancellation_type W T E X h (gen R 1) p (carried_ D f) e h1 (drop_ D f).

Local Definition comma_source_cancellation variance side E X p W e x z :=
  let R := comma_sg variance side E X p in let args := [z; x; e; W] in
  let T := gen R 0 in let h := lft R args 0 in let h1 := lft R args 1 in
  let D := part_at R args 1 in let f := [h; T] in
  pullback_source_path_cancellation W T E X h (gen R 1) p (carried_ D f) e h1 (drop_ D f).

Local Lemma comma_source_cancellation_typed Σ Γ variance side E X p W e x z :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ p (mapT E X)) ->
  derivable Σ (j_tm Γ W star) -> derivable Σ (j_tm Γ e (mapT W E)) ->
  derivable Σ (j_tm Γ (lft (comma_sg variance side E X p) [z; x; e; W] 0)
    (mapT W (gen (comma_sg variance side E X p) 0))) ->
  derivable Σ (j_tm Γ (comma_source_cancellation variance side E X p W e x z)
    (comma_source_cancellation_type variance side E X p W e x z)).
Proof.
  intros registry E_type X_type p_type W_type e_type h_type.
  destruct (fibration_comma_typed Σ Γ variance side E X p registry E_type X_type p_type)
    as (T_type & a_type & _).
  set (R := comma_sg variance side E X p).
  set (args := [z; x; e; W]).
  set (T := gen R 0).
  set (h := lft R args 0).
  destruct (lax_comma_map_components_typed variance side E X p W e x z Σ Γ h_type) as [h1_type _].
  destruct (pull_first_part_drop_typed Σ Γ E X (var 0) W e x (var 0) T h
    registry E_type W_type e_type T_type h_type) as [carried_type drop_type].
  exact (pullback_source_path_cancellation_typed Σ Γ W T E X h (gen R 1) p
    (carried_ (part_at R args 1) [h; T]) e (lft R args 1) (drop_ (part_at R args 1) [h; T])
    W_type T_type E_type X_type h_type a_type p_type carried_type e_type h1_type drop_type).
Qed.

Section CommaPaths.
Context (variance : sign) (side : side) (E S X p t : tm).
Local Definition P := pull_sg E S X p t.
Local Definition B := gen P 0.
Local Definition e := gen P 1.
Local Definition q := gen P 2.
Local Definition Q := comma_sg variance side B S q.
Local Definition R := comma_sg variance side E X p.
Local Definition W := gen Q 0.
Local Definition T := gen R 0.
Local Definition a := gen R 1.
Local Definition b := gen R 2.
Local Definition g := gen Q 1.
Local Definition f := gen Q 2.
Local Definition g_E := thenm W B E g e.
Local Definition f_X := thenm W S X f t.
Local Definition phi := pullback_comma_cell variance side W B E S X g e q p t (gen P 3) f (gen Q 3).
Local Definition args := pullback_comma_args variance side E S X p t.
Local Definition h := pullback_comma_map variance side E S X p t.
Local Definition h1 := lft R args 1.
Local Definition h2 := lft R args 2.
Local Definition d1 := part_at R args 1.
Local Definition d2 := part_at R args 2.
Local Definition hargs1 := [h; T].
Local Definition hargs2 := [h1; h; a; T].
Local Definition beta1 := cone_beta R args 1.
Local Definition beta2 := cone_beta R args 2.
Local Definition first := thenm W T E h a.
Local Definition source := thenm W E X g_E p.
Local Definition prefixed := thenm W T X h (thenm T E X a p).
Local Definition prefix_end := thenm W T X h b.

Definition pullback_comma_source_path := Lc W T E X h a p (carried_ d1 hargs1) g_E h1 (drop_ d1 hargs1).

Definition pullback_comma_prefixed_arrow_normalization_type :=
  eqT (arrv variance side W X prefixed prefix_end)
    (pre_lift_cell variance side W T X h (thenm T E X a p) b (gen R 3))
    (PullbackLiftTotalArrow.move_lift_leg variance side W X source f_X prefixed prefix_end pullback_comma_source_path beta2 phi).

Local Lemma beta1_shape :
  beta1 = span (mH W E) (carried_ d1 hargs1) first g_E h1 (drop_ d1 hargs1).
Proof. exact (lax_comma_first_beta_span variance side E X p W g_E f_X phi). Qed.

Local Lemma beta2_shape :
  beta2 = span (mH W X) (carried_ d2 hargs2) prefix_end f_X h2 (drop_ d2 hargs2).
Proof. exact (lax_comma_second_beta_span variance side E X p W g_E f_X phi). Qed.

Local Lemma normalization_shape :
  pullback_comma_projection_transport_type variance side E S X p t = pullback_comma_prefixed_arrow_normalization_type.
Proof.
  unfold pullback_comma_prefixed_arrow_normalization_type. rewrite beta2_shape.
  unfold pullback_comma_projection_transport_type, lax_comma_projection_transport_type.
  cbv [LaxCommaProjectionTransport.restricted lax_comma_restricted_arrow
    PullbackCommaProjectionTransport.adjusted PullbackCommaProjectionTransport.g_E
    PullbackCommaProjectionTransport.f_X PullbackCommaProjectionTransport.W PullbackCommaProjectionTransport.B
    PullbackCommaProjectionTransport.e PullbackCommaProjectionTransport.g PullbackCommaProjectionTransport.P
    PullbackCommaProjectionTransport.Q PullbackCommaProjectionTransport.q PullbackCommaProjectionTransport.f
    LaxCommaCellComponent.Q LaxCommaCellComponent.args LaxCommaCellComponent.T LaxCommaCellComponent.a
    LaxCommaCellComponent.b LaxCommaCellComponent.k
    LaxCommaProjectionTransport.A LaxCommaProjectionTransport.B LaxCommaProjectionTransport.moved
    LaxCommaProjectionTransport.T LaxCommaProjectionTransport.a LaxCommaProjectionTransport.b
    LaxCommaProjectionTransport.k LaxCommaProjectionTransport.i LaxCommaProjectionTransport.j
    LaxCommaProjectionTransport.args LaxCommaProjectionTransport.Q lax_comma_moved_arrow LaxCommaTransport.part
    pre_lift_cell h args d1 d2 hargs1 hargs2 g_E f_X phi h1 h2 pullback_comma_source_path
    prefix_end prefixed source R T a b W B e q g f P Q pullback_comma_map pullback_comma_args
    PullbackLiftTotalArrow.move_lift_leg LaxCommaTransport.move_lax].
  destruct variance; reflexivity.
Qed.

Theorem pullback_comma_prefixed_arrow_normalization_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ (pullback_comma_projection_transport variance side E S X p t)
    pullback_comma_prefixed_arrow_normalization_type).
Proof.
  intros registry E_type S_type X_type p_type t_type.
  rewrite <- normalization_shape. now apply pullback_comma_projection_transport_typed.
Qed.

Definition pullback_comma_source_cancellation_type :=
  comma_source_cancellation_type variance side E X p W g_E f_X phi.

Lemma pullback_comma_source_cancellation_shape :
  pullback_comma_source_cancellation_type =
  let A_X := thenm W E X first p in
  let step := term (postc (Cel (Hm W E g_E first) (reverse_map_equality W E first g_E beta1)) X p) in
  eqq W X source source
    (glue (mH W X) [source; A_X; prefixed; source]
      [(0, 1, step); (1, 2, assoc3 W T E X h a p); (2, 3, pullback_comma_source_path)] 0 3)
    (reflT (mapT W X) source).
Proof.
  cbv zeta. rewrite beta1_shape.
  cbv [pullback_comma_source_cancellation_type comma_source_cancellation_type pullback_source_path_cancellation_type pullback_source_path
    pullback_comma_source_path source prefixed first].
  reflexivity.
Qed.

Definition pullback_comma_source_cancellation :=
  comma_source_cancellation variance side E X p W g_E f_X phi.

Theorem pullback_comma_source_cancellation_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ p (mapT E X)) -> derivable Σ (j_tm Γ t (mapT S X)) ->
  derivable Σ (j_tm Γ pullback_comma_source_cancellation pullback_comma_source_cancellation_type).
Proof.
  intros registry E_type S_type X_type p_type t_type.
  pose proof (pull_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type) as B_type.
  pose proof (pull_first_projection_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type) as e_type.
  destruct (pull_second_projection_and_cell_typed Σ Γ E S X p t registry E_type S_type X_type p_type t_type)
    as [q_type _].
  destruct (fibration_comma_typed Σ Γ variance side B S q registry B_type S_type q_type)
    as (W_type & g_type & _ & _).
  destruct (fibration_comma_typed Σ Γ variance side E X p registry E_type X_type p_type)
    as (T_type & a_type & _).
  destruct (family_pullback_comma_typed Σ Γ variance side E S X p t registry E_type S_type X_type p_type t_type)
    as (_ & _ & _ & _ & h_type & _).
  pose proof (thenm_typed Σ Γ W B E g e W_type B_type E_type g_type e_type) as g_E_type.
  exact (comma_source_cancellation_typed Σ Γ variance side E X p W g_E f_X phi registry
    E_type X_type p_type W_type g_E_type h_type).
Qed.
End CommaPaths.
