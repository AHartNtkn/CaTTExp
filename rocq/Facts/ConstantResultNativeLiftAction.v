(* A lift of the prescribed path has the same observed action after native posting. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ConstantResultComposition ConstantResultPathChange
  ConstantResultRetractionPaths EqualityPathTransport Presupposition ResultTypeFormation SquareResultCongruence.
Import ListNotations.

Section Lift.
Context (g : nat) (A0 B0 : ty) (a a' b b' F G eta x y q native cap : tm).
Local Definition A := cell Eq g A0 a a'.
Local Definition B := cell Eq g B0 b b'.
Local Definition ix := F[! [x]].
Local Definition iy := F[! [y]].
Local Definition gx := G[! [ix]].
Local Definition gy := G[! [iy]].
Local Definition U := cell Eq g B ix iy.
Local Definition T := cell Eq g A gx gy.
Local Definition raw := retract_comparison_lift g A0 B0 a a' b b' F G eta x y q.
Local Definition ap := square_result_congruence g A B F x y raw.
Local Definition observe := square_result_congruence g B A G ix iy.
Local Definition change_observe := constant_result_path_change g B A ix iy G native ap cap.
Local Definition lift_action := retract_comparison_lift_action g A0 B0 a a' b b' F G eta x y q.
Definition retract_comparison_native_lift_action :=
  equality_path_rebase true g T (observe native) (observe ap) (observe q) change_observe lift_action.

Theorem retract_comparison_native_lift_action_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_ty Gamma A) ->
  derivable Sigma (j_ty Gamma B) ->
  derivable Sigma (j_tm (A :: Gamma) F (wk_ty 1 B)) ->
  derivable Sigma (j_tm (B :: Gamma) G (wk_ty 1 A)) ->
  derivable Sigma (j_tm (A :: Gamma) eta (eqT (wk_ty 1 A) (compose_open_terms G F) (var 0))) ->
  derivable Sigma (j_tm Gamma x A) ->
  derivable Sigma (j_tm Gamma y A) ->
  derivable Sigma (j_tm Gamma q U) ->
  derivable Sigma (j_tm Gamma native U) ->
  derivable Sigma (j_tm Gamma cap (eqT U native ap)) ->
  derivable Sigma (j_tm Gamma raw (cell Eq g A x y)) /\
  derivable Sigma (j_tm Gamma retract_comparison_native_lift_action (eqT T (observe native) (observe q))).
Proof.
  intros checked At Bt Ft Gt eta_t xt yt qt nt cap_t.
  destruct (retract_comparison_lift_typed g A0 B0 a a' b b' F G eta x y q
    Sigma Gamma checked At Bt Ft Gt eta_t xt yt qt) as [raw_t observed_t].
  fold raw in raw_t. split; [exact raw_t|].
  change (derivable Sigma (j_tm Gamma lift_action (eqT T (observe ap) (observe q)))) in observed_t.
  assert (gap_A : derivable Sigma (j_side (s_gap Eq g A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (gap_B : derivable Sigma (j_side (s_gap Eq g B)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (A_shape : forall t u, eqT A t u = cell Eq g A t u)
    by (intros; exact (formed_higher_equality_type _ _ _ _ _ _ _ _ At)).
  assert (B_shape : forall t u, eqT B t u = cell Eq g B t u)
    by (intros; exact (formed_higher_equality_type _ _ _ _ _ _ _ _ Bt)).
  pose proof (constant_body_instance Sigma Gamma A B F x checked Ft xt) as ixt.
  pose proof (constant_body_instance Sigma Gamma A B F y checked Ft yt) as iyt.
  pose proof (constant_result_congruence_typed Sigma Gamma g A B F x y raw checked At Bt gap_A
    (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t Bt) Ft xt yt raw_t) as ap_t.
  rewrite B_shape in ap_t.
  pose proof (constant_result_path_change_typed g B A ix iy G Sigma Gamma native ap cap checked Bt At gap_B
    (fun t => formed_higher_reflexivity_typed _ _ _ _ _ _ t At)
    ltac:(intros t tt; exact (formed_higher_reflexivity_typed _ _ _ _ _ _ t
      (Logic.proj2 (term_presupposition _ _ _ _ checked tt)) tt))
    ltac:(intros t tt; unfold ConstantResultPathChange.R in tt |- *; rewrite A_shape in tt |- *;
      exact (formed_higher_reflexivity_typed _ _ _ _ _ _ t
        (Logic.proj2 (term_presupposition _ _ _ _ checked tt)) tt))
    Gt ixt iyt nt ap_t cap_t) as changed.
  change (derivable Sigma (j_tm Gamma change_observe (eqT (eqT A gx gy) (observe native) (observe ap)))) in changed.
  rewrite A_shape in changed.
  assert (observe_t : forall t, derivable Sigma (j_tm Gamma t U) ->
    derivable Sigma (j_tm Gamma (observe t) T)).
  { intros t tt. pose proof (constant_result_congruence_typed Sigma Gamma g B A G ix iy t
      checked Bt At gap_B (fun z => formed_higher_reflexivity_typed _ _ _ _ _ _ z At)
      Gt ixt iyt tt) as result. now rewrite A_shape in result. }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked (observe_t q qt))) as Tt.
  assert (T_gap : derivable Sigma (j_side (s_gap Eq g T)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (shape : forall u v, eqT T u v = cell Eq g T u v)
    by (intros; exact (formed_higher_equality_type _ _ _ _ _ _ _ _ Tt)).
  rewrite shape in changed, observed_t |- *.
  exact (equality_path_rebase_typed Sigma Gamma true g T (observe native) (observe ap) (observe q)
    change_observe lift_action checked Tt T_gap (observe_t native nt) (observe_t ap ap_t) (observe_t q qt)
    changed observed_t).
Qed.
End Lift.
