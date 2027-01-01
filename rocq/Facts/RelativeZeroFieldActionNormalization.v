(* Compare actions on transported first fields after normalizing their endpoints. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ConstantResultActionComparison ContractionReflexivityTyping
  EqualityActionComputation EqualityPathTransport PasteSubstitution Presupposition PullbackFormation RelativeOneObservationCongruence.
From CaTTExp.Facts Require Import
  RelativeZeroBaseComparison RelativeZeroFieldTransport RelativeZeroOverTransport RelativeZeroTransportNormalization RenamingSound RenamingSyntax
  ResultTypeFormation SimultaneousWhiskDiskTyping SourceSubstitution SquareResultCongruence TypedRenaming.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Normalize.
Context (W X B p a b z0 z field x y delta other cap : tm).
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition T := RelativeOneObservationCongruence.carrier W X B p a b.
Local Definition A := eqq W D (thenm W X D a d) (thenm W X D b d) z0 z.
Local Definition C0 := eqm W X a b.
Local Definition l := relative_zero_first_path W X B p a b z.
Local Definition r := relative_zero_second_path W X B p a b z.
Local Definition C := relative_zero_field_type W X B p a b z.
Local Definition actual t := relative_zero_field_transport W X B p a b z0 z t field.
Local Definition normalized t := normalized_field_transport W X B p a b z0 field z t.
Local Definition open_actual :=
  relative_zero_field_transport (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 a) (wk 1 b)
    (wk 1 z0) (wk 1 z) (var 0) (wk 1 field).
Local Definition open_normalized :=
  normalized_field_transport (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 a) (wk 1 b)
    (wk 1 z0) (wk 1 field) (wk 1 z) (var 0).
Local Definition normalize :=
  relative_zero_transport_normalization (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 a) (wk 1 b)
    (wk 1 z0) (wk 1 field) (wk 1 z) (var 0).
Local Definition inverse :=
  equality_path_rebase false 1 (wk_ty 1 C) open_normalized open_normalized open_actual
    (reflT (wk_ty 1 C) open_normalized) normalize.
Local Definition actual_action :=
  square_result_congruence 1 A C open_actual x y.
Definition relative_zero_normalized_field_action :=
  square_result_congruence 1 A C open_normalized x y.
Definition relative_zero_field_action_normalization :=
  constant_result_action_comparison 1 T C0 z0 z l r open_normalized open_actual inverse x y delta other cap.

Local Lemma actual_at t : open_actual[! [t]] = actual t.
Proof.
  unfold open_actual, actual. rewrite relative_zero_field_transport_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [t]).
Qed.
Local Lemma normalized_at t : open_normalized[! [t]] = normalized t.
Proof.
  unfold open_normalized, normalized. rewrite normalized_field_transport_substitution.
  now rewrite !(SourceSubstitution.subst_args_cancel_wk [t]).
Qed.

Lemma relative_zero_open_field_normalization_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 T) ->
  derivable Sigma (j_tm Gamma z T) ->
  derivable Sigma (j_tm Gamma field (relative_zero_field_type W X B p a b z0)) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm (A :: Gamma) open_normalized (wk_ty 1 C)) /\
  derivable Sigma (j_tm (A :: Gamma) open_actual (wk_ty 1 C)) /\
  derivable Sigma (j_tm (A :: Gamma) inverse (eqT (wk_ty 1 C) open_normalized open_actual)).
Proof.
  intros checked Wt Xt Bt pt at' bt z0t zt field_t xt.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked xt)) as At.
  pose proof (formed_higher_equality_type _ _ _ _ _ _ z0 z
    (Logic.proj2 (term_presupposition _ _ _ _ checked z0t))) as A_shape.
  change (eqT T z0 z = A) in A_shape.
  assert (xt' : derivable Sigma (j_tm Gamma x (eqT T z0 z))) by now rewrite A_shape.
  pose proof (normalized_field_transport_typed W X B p a b z0 field Sigma Gamma z x
    checked Wt Xt Bt pt at' bt z0t zt xt' field_t) as value_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked value_t)) as Ct.
  pose proof (reflexivity_context_extend _ _ _ At) as frame.
  pose proof (fun t U typed => weaken_typed_term_aligned Sigma Gamma [A] t U checked frame typed) as shift.
  pose proof (shift _ _ z0t) as z0_open.
  pose proof (shift _ _ zt) as z_open.
  pose proof (shift _ _ field_t) as field_open.
  pose proof (variable_derivable Sigma (A :: Gamma) 0 A frame eq_refl) as var_t.
  cbn [length] in z0_open, z_open, field_open.
  unfold wk_ty in z0_open, z_open, field_open, var_t.
  rewrite !ren_ty_as_sub in z0_open, z_open, field_open, var_t.
  unfold T, RelativeOneObservationCongruence.carrier in z0_open, z_open.
  rewrite !subst_eqm, !subst_thenm, !diagonal_substitution, !pull_substitution, <- !wk_as_sub in z0_open, z_open.
  rewrite relative_zero_field_type_substitution, <- !wk_as_sub in field_open.
  unfold A, D, d in var_t.
  rewrite subst_eqq, !subst_thenm, !diagonal_substitution, !pull_substitution, <- !wk_as_sub in var_t.
  assert (arg : derivable Sigma (j_tm (A :: Gamma) (var 0)
    (eqT (RelativeOneObservationCongruence.carrier (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 a) (wk 1 b))
      (wk 1 z0) (wk 1 z)))).
  { unfold RelativeOneObservationCongruence.carrier.
    exact (eq_rect _ (fun ty => derivable Sigma (j_tm (A :: Gamma) (var 0) ty)) var_t _
      (eq_sym (formed_higher_equality_type _ _ _ _ _ _ (wk 1 z0) (wk 1 z)
      (Logic.proj2 (term_presupposition _ _ _ _ checked z0_open))))). }
  pose proof (relative_zero_transport_normalization_typed (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 a) (wk 1 b)
    (wk 1 z0) (wk 1 field) Sigma (A :: Gamma) (wk 1 z) (var 0) checked
    (shift _ _ Wt) (shift _ _ Xt) (shift _ _ Bt) (shift _ _ pt) (shift _ _ at') (shift _ _ bt)
    z0_open z_open arg field_open) as eta_t.
  assert (C_shift : wk_ty 1 C =
    relative_zero_field_type (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p) (wk 1 a) (wk 1 b) (wk 1 z)).
  { unfold wk_ty, C. rewrite ren_ty_as_sub, relative_zero_field_type_substitution. now rewrite <- !wk_as_sub. }
  assert (C_open_shape : wk_ty 1 C = cell Eq 1 (wk_ty 1 C0) (wk 1 l) (wk 1 r)).
  { unfold wk_ty, C, C0, relative_zero_field_type, l, r.
    rewrite !ren_ty_as_sub, subst_eqq, subst_eqm, !wk_as_sub. reflexivity. }
  unfold RelativeZeroTransportNormalization.result in eta_t.
  fold normalize open_actual open_normalized in eta_t.
  rewrite <- C_shift in eta_t.
  assert (edge_shape : forall u v, eqT (wk_ty 1 C) u v = cell Eq 1 (wk_ty 1 C) u v).
  { pose proof (SimultaneousWhiskDiskTyping.weaken_type_checked Sigma Gamma [A] C checked frame Ct) as formed.
    change (derivable Sigma (j_ty (A :: Gamma) (wk_ty 1 C))) in formed.
    intros u v. rewrite C_open_shape in formed |- *. exact (formed_higher_equality_type _ _ _ _ _ _ u v formed). }
  rewrite edge_shape in eta_t.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked eta_t)))
    as [actual_t normalized_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked actual_t)) as C_open_t.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 (wk_ty 1 C)))).
  { rewrite C_open_shape. eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  assert (reflexivity_t : derivable Sigma (j_tm (A :: Gamma) (reflT (wk_ty 1 C) open_normalized)
    (cell Eq 1 (wk_ty 1 C) open_normalized open_normalized))).
  { rewrite <- edge_shape. rewrite C_open_shape in normalized_t, C_open_t |- *.
    exact (formed_higher_reflexivity_typed _ _ _ _ _ _ _ C_open_t normalized_t). }
  pose proof (equality_path_rebase_typed Sigma (A :: Gamma) false 1 (wk_ty 1 C)
    open_normalized open_normalized open_actual (reflT (wk_ty 1 C) open_normalized) normalize
    checked C_open_t gap normalized_t normalized_t actual_t reflexivity_t eta_t) as inverse_t.
  rewrite <- edge_shape in inverse_t.
  exact (conj normalized_t (conj actual_t inverse_t)).
Qed.

Theorem relative_zero_field_action_normalization_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 T) ->
  derivable Sigma (j_tm Gamma z T) ->
  derivable Sigma (j_tm Gamma field (relative_zero_field_type W X B p a b z0)) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma delta (cell Eq 1 A x y)) ->
  derivable Sigma (j_tm Gamma other (cell Eq 1 A x y)) ->
  derivable Sigma (j_tm Gamma cap (eqT (eqT C (actual x) (actual y)) (actual_action delta) (actual_action other))) ->
  derivable Sigma (j_tm Gamma relative_zero_field_action_normalization
    (eqT (eqT C (normalized x) (normalized y))
      (relative_zero_normalized_field_action delta) (relative_zero_normalized_field_action other))).
Proof.
  intros checked Wt Xt Bt pt at' bt z0t zt field_t xt yt dt ot ct.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked xt)) as At.
  destruct (relative_zero_open_field_normalization_typed Sigma Gamma checked Wt Xt Bt pt at' bt z0t zt field_t xt)
    as (normalized_t & actual_t & inverse_t).
  pose proof (formed_higher_equality_type _ _ _ _ _ _ z0 z
    (Logic.proj2 (term_presupposition _ _ _ _ checked z0t))) as A_shape.
  change (eqT T z0 z = A) in A_shape.
  assert (xt' : derivable Sigma (j_tm Gamma x (eqT T z0 z))) by now rewrite A_shape.
  pose proof (normalized_field_transport_typed W X B p a b z0 field Sigma Gamma z x
    checked Wt Xt Bt pt at' bt z0t zt xt' field_t) as value_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked value_t)) as Ct.
  assert (cap_t : derivable Sigma (j_tm Gamma cap
    (eqT (eqT C (open_actual[! [x]]) (open_actual[! [y]])) (actual_action delta) (actual_action other)))).
  { now rewrite !actual_at. }
  pose proof (constant_result_action_comparison_typed 1 T C0 z0 z l r open_normalized open_actual inverse
    x y delta other cap Sigma Gamma checked At Ct normalized_t actual_t inverse_t xt yt dt ot cap_t) as out.
  fold relative_zero_field_action_normalization relative_zero_normalized_field_action in out.
  change (derivable Sigma (j_tm Gamma relative_zero_field_action_normalization
    (eqT (eqT C (open_normalized[! [x]]) (open_normalized[! [y]]))
      (relative_zero_normalized_field_action delta) (relative_zero_normalized_field_action other)))) in out.
  now rewrite !normalized_at in out.
Qed.
Theorem relative_zero_normalized_field_action_typed Sigma Gamma edge :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma z0 T) ->
  derivable Sigma (j_tm Gamma z T) ->
  derivable Sigma (j_tm Gamma field (relative_zero_field_type W X B p a b z0)) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma edge (eqT A x y)) ->
  derivable Sigma (j_tm Gamma (relative_zero_normalized_field_action edge)
    (eqT C (normalized x) (normalized y))) /\
  derivable Sigma (j_tm Gamma (constant_result_congruence_beta 1 A C open_normalized x)
    (eqT (eqT C (normalized x) (normalized x)) (square_result_congruence 1 A C open_normalized x x (reflT A x))
      (reflT C (normalized x)))).
Proof.
  intros checked Wt Xt Bt pt at' bt z0t zt field_t xt yt edge_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked xt)) as At.
  destruct (relative_zero_open_field_normalization_typed Sigma Gamma checked Wt Xt Bt pt at' bt z0t zt field_t xt)
    as (normalized_t & _).
  pose proof (formed_higher_equality_type _ _ _ _ _ _ z0 z
    (Logic.proj2 (term_presupposition _ _ _ _ checked z0t))) as A_shape.
  change (eqT T z0 z = A) in A_shape.
  assert (xt' : derivable Sigma (j_tm Gamma x (eqT T z0 z))) by now rewrite A_shape.
  pose proof (normalized_field_transport_typed W X B p a b z0 field Sigma Gamma z x
    checked Wt Xt Bt pt at' bt z0t zt xt' field_t) as value_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked value_t)) as Ct.
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  rewrite (formed_higher_equality_type _ _ _ _ _ _ _ _ At) in edge_t.
  pose proof (constant_result_congruence_typed Sigma Gamma 1 A C open_normalized x y edge
    checked At Ct gap (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t Ct)
    normalized_t xt yt edge_t) as action_t.
  pose proof (constant_result_congruence_beta_from_typed _ _ _ _ _ _ _ _ _ _ action_t) as beta.
  fold relative_zero_normalized_field_action in action_t.
  rewrite (normalized_at x), (normalized_at y) in action_t.
  rewrite (normalized_at x) in beta. exact (conj action_t beta).
Qed.
End Normalize.
