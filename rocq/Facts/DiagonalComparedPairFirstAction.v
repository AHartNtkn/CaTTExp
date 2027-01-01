(* The first field of the transported pair follows the exact action of
   its moving first endpoint, with its other endpoint fixed. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConstantResultComposition ConeSubstitution ContractionReflexivityTyping DiagonalComparedFields
  DiagonalPathSubstitution DiagonalRetractionPasting EqualityPathTransport EqualityPointPairs
  EqualityDifferenceReadback EqualityPathDifferenceInverse EqualityPathDifferenceReflection EqualityTargetTransportLaws EqualityTransportPrefixCancellation RenamingInduction PasteSubstitution PrescribedOverTransport Presupposition PullbackFormation
  RelativeOnePairTransport RelativeOnePairSubstitution RelativeZeroFieldTransport RelativeZeroOverTransport RelativeZeroBaseComparison
  RenamingSound RenamingSyntax ResultTypeFormation SourceSubstitution SquareResultCongruence TypedRenaming.
Import ListNotations.
Local Opaque thenm postc glue pull_sg cone_beta.

Section Action.
Context (left : bool) (W X B p a b h k initial final e0 r0 e r : tm).
Local Definition D := pull X X B p p.
Local Definition d := diagonal X B p.
Local Definition a' := thenm W X D a d.
Local Definition b' := thenm W X D b d.
Local Definition h' := DiagonalRetractionPasting.post W X D a b d h.
Local Definition k' := DiagonalRetractionPasting.post W X D a b d k.
Local Definition A0 := eqm W D a' b'.
Local Definition A := eqq W D a' b' h' k'.
Local Definition l := DiagonalComparedFields.l W X B p a b k.
Local Definition s := DiagonalComparedFields.r W X B p a b k.
Local Definition C0 := eqm W X a b.
Local Definition C := eqq W X a b l s.
Local Definition first := DiagonalComparedFields.e W X B p a b h k.
Local Definition last := fst (DiagonalComparedFields.terminal W X B p a b k e0 r0).
Local Definition body := DiagonalComparedFields.e (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p)
  (wk 1 a) (wk 1 b) (wk 1 h) (wk 1 k) (var 0) (wk 1 e0) (wk 1 r0).
Local Definition lifted delta := relative_one_pair_transport left W X B p a b h k initial final e0 r0 delta e r.
Local Definition action delta := if left then square_result_congruence 1 A C body initial final delta
  else square_result_congruence 1 A C body final initial delta.

Definition diagonal_compared_first_action delta :=
  prescribed_over_transport_agrees left 1 A0 C0 h' k' l s body initial last e final delta.

Local Definition center :=
  DiagonalRetractionPasting.post W X D a a d (reflT (mapT W X) a).

Local Lemma body_instance t : body[! [t]] = first t e0 r0.
Proof.
  pose proof (DiagonalComparedFields.compared_components_substitution (at_ [t]) (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p)
    (wk 1 a) (wk 1 b) (wk 1 h) (wk 1 k) (var 0) (wk 1 e0) (wk 1 r0)) as action.
  destruct action as [_ [_ [moved _]]].
  apply (f_equal fst) in moved. cbn [fst] in moved.
  rewrite !(SourceSubstitution.subst_args_cancel_wk [t]) in moved.
  exact moved.
Qed.

Local Definition shifted_hom := diagonal_compared_seeded_hom (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p)
  (wk 1 a) (wk 1 b) (wk 1 h) (wk 1 k) (var 0) (wk 1 e0) (wk 1 r0).

Local Lemma shifted_shape :
  ty_of shifted_hom = cell Eq 1 (wk_ty 1 C) body (wk 1 last).
Proof.
  pose proof (DiagonalComparedFields.compared_components_substitution
    (fun i => var (1+i)) W X B p a b h k initial e0 r0) as moved.
  destruct moved as [l_move [s_move [_ [last_move _]]]].
  apply (f_equal fst) in last_move. cbn [fst] in last_move.
  rewrite <- !wk_as_sub in l_move, s_move, last_move.
  rewrite <- (wk_as_sub 1 e0), <- (wk_as_sub 1 r0) in last_move.
  unfold shifted_hom, diagonal_compared_seeded_hom.
  rewrite ReflexivityTemplate.reflexivity_type_add_face.
  unfold wk_ty, C, l, s, last, DiagonalComparedFields.f. rewrite ren_ty_as_sub, subst_eqq, <- !wk_as_sub, l_move, s_move, last_move.
  reflexivity.
Qed.

Local Lemma first_motive :
  RelativeOnePairTransport.T W X B p a b h k e0 r0 =
    wk_ty 1 (cell Eq 1 (wk_ty 1 C) body (wk 1 last)).
Proof.
  pose proof (diagonal_compared_seeded_hom_substitution
    (fun i => var (1+i)) (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p)
    (wk 1 a) (wk 1 b) (wk 1 h) (wk 1 k) (var 0) (wk 1 e0) (wk 1 r0)) as H_action.
  unfold RelativeOnePairTransport.T, RelativeOnePairTransport.M.
  rewrite <- !wk_as_sub, !wk_add in H_action.
  cbn [sub] in H_action.
  replace (wk 1 (var 0)) with (var 1) in H_action by reflexivity.
  replace (1+1) with 2 in H_action by reflexivity.
  rewrite <- H_action, ty_of_substitution.
  unfold wk_ty at 1.
  rewrite (ren_ty_as_sub (Nat.add 1)).
  f_equal. exact shifted_shape.
Qed.

Theorem diagonal_compared_open_first_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma k (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma initial A) ->
  derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a a center)) ->
  derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a a center e0)) ->
  derivable Sigma (j_tm (A :: Gamma) body (wk_ty 1 C)).
Proof.
  intros checked Wt Xt Bt pt at' bt ht kt it e0t r0t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked it)) as At.
  pose proof (reflexivity_context_extend _ _ _ At) as frame.
  pose proof (fun t T typed => weaken_typed_term_aligned Sigma Gamma [A] t T checked frame typed) as shift.
  pose proof (variable_derivable Sigma (A :: Gamma) 0 A frame eq_refl) as var_t.
  pose proof (shift _ _ ht) as h_t.
  pose proof (shift _ _ kt) as k_t.
  pose proof (shift _ _ e0t) as e0_t.
  pose proof (shift _ _ r0t) as r0_t.
  unfold wk_ty in var_t, h_t, k_t, e0_t, r0_t.
  unfold A, a', b', h', k', DiagonalRetractionPasting.post, D, d in var_t.
  rewrite !ren_ty_as_sub in var_t, h_t, k_t, e0_t, r0_t.
  rewrite subst_eqq, !subst_thenm, !DiagonalPathSubstitution.post_equation_substitution,
    !pull_substitution, !diagonal_substitution, <- !wk_as_sub in var_t.
  rewrite !subst_eqm, <- !wk_as_sub in h_t, k_t.
  unfold center, DiagonalRetractionPasting.post, D, d in e0_t, r0_t.
  rewrite relative_zero_field_type_substitution in e0_t.
  rewrite relative_zero_over_type_substitution in r0_t.
  rewrite !DiagonalPathSubstitution.post_equation_substitution, !pull_substitution, !diagonal_substitution,
    !subst_reflT in e0_t, r0_t.
  assert (map_shift : sub_ty (fun i => var (1+i)) (mapT W X) =
    mapT (sub (fun i => var (1+i)) W) (sub (fun i => var (1+i)) X)) by reflexivity.
  cbn [length] in e0_t, r0_t.
  rewrite map_shift, <- !wk_as_sub in e0_t, r0_t.
  rewrite <- (wk_as_sub 1 e0) in r0_t.
  destruct (diagonal_compared_seeded_fields_typed (wk 1 W) (wk 1 X) (wk 1 B) (wk 1 p)
    (wk 1 a) (wk 1 b) (wk 1 h) (wk 1 k) (var 0) (wk 1 e0) (wk 1 r0) Sigma (A :: Gamma)
    checked (shift _ _ Wt) (shift _ _ Xt) (shift _ _ Bt) (shift _ _ pt) (shift _ _ at') (shift _ _ bt)
    h_t k_t var_t e0_t r0_t) as [open_type _].
  fold shifted_hom in open_type. rewrite shifted_shape in open_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ open_type) as [open_first _].
  exact open_first.
Qed.

Theorem diagonal_compared_first_action_typed Sigma Gamma delta :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma k (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma initial A) ->
  derivable Sigma (j_tm Gamma final A) ->
  derivable Sigma (j_tm Gamma delta (if left then cell Eq 1 A initial final else cell Eq 1 A final initial)) ->
  derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a a center)) ->
  derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a a center e0)) ->
  derivable Sigma (j_tm Gamma e (cell Eq 1 C (first initial e0 r0) last)) ->
  derivable Sigma (j_tm Gamma (diagonal_compared_first_action delta)
    (eqT (cell Eq 1 C (first final e0 r0) last) (fst (lifted delta))
      (fixed_endpoint_transport false left 1 C (first initial e0 r0) (first final e0 r0) last (action delta) e))).
Proof.
  intros checked Wt Xt Bt pt at' bt ht kt it ft dt e0t r0t et.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked it)) as At.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked et)) as first_type.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ first_type) as [initial_first last_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked last_t)) as Ct.
  pose proof (diagonal_compared_open_first_typed Sigma Gamma
    checked Wt Xt Bt pt at' bt ht kt it e0t r0t) as open_first.
  assert (seed : derivable Sigma (j_tm Gamma e (cell Eq 1 C (body[! [initial]]) last))).
  { now rewrite body_instance. }
  pose proof (prescribed_over_transport_agrees_typed left 1 A0 C0 h' k' l s body initial last e
    Sigma Gamma checked At Ct it last_t open_first seed final delta ft dt) as result.
  unfold prescribed_over_transport_type, PrescribedOverTransport.fibre, PrescribedOverTransport.target,
    PrescribedOverTransport.posted, PrescribedOverTransport.image in result.
  rewrite !body_instance in result.
  unfold diagonal_compared_first_action.
  unfold lifted, relative_one_pair_transport, equality_point_pair.
  cbn [fst]. rewrite first_motive.
  exact result.
Qed.
Section Reflection.
Context (delta other cap : tm).
Local Definition other_pair := relative_one_pair_transport left W X B p a b h k initial final e0 r0 other e r.
Local Definition move t := if left then square_result_congruence 1 A C body initial final t
  else square_result_congruence 1 A C body final initial t.
Local Definition x := first initial e0 r0.
Local Definition y := first final e0 r0.
Local Definition moved t := fixed_endpoint_transport false left 1 C x y last (move t) e.
Local Definition moved_type := cell Eq 1 C y last.
Local Definition beta t :=
  prescribed_over_transport_agrees left 1 A0 C0 h' k' l s body initial last e final t.
Local Definition rearrange :=
  equality_path_rebase true 1 moved_type (fst (lifted delta)) (fst other_pair) (moved other) cap (beta other).
Local Definition inverse_beta :=
  equality_path_rebase false 1 moved_type (moved delta) (moved delta) (fst (lifted delta))
    (reflT moved_type (moved delta)) (beta delta).
Local Definition normalized :=
  equality_path_rebase true 1 moved_type (moved delta) (fst (lifted delta)) (moved other) inverse_beta rearrange.
Definition diagonal_compared_first_action_reflected :=
  if left then equality_path_difference_inverse_reflect 1 C x last y e (move delta) (move other) normalized
  else target_transport_cancel_prefix 1 C y x last e (move delta) (move other) normalized.

Theorem diagonal_compared_first_action_reflected_typed Sigma Gamma :
  definitions_ok Sigma ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma B star) ->
  derivable Sigma (j_tm Gamma p (mapT X B)) ->
  derivable Sigma (j_tm Gamma a (mapT W X)) ->
  derivable Sigma (j_tm Gamma b (mapT W X)) ->
  derivable Sigma (j_tm Gamma h (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma k (eqm W X a b)) ->
  derivable Sigma (j_tm Gamma initial A) ->
  derivable Sigma (j_tm Gamma final A) ->
  derivable Sigma (j_tm Gamma delta (if left then cell Eq 1 A initial final else cell Eq 1 A final initial)) ->
  derivable Sigma (j_tm Gamma other (if left then cell Eq 1 A initial final else cell Eq 1 A final initial)) ->
  derivable Sigma (j_tm Gamma e0 (relative_zero_field_type W X B p a a center)) ->
  derivable Sigma (j_tm Gamma r0 (relative_zero_over_type W X B p a a center e0)) ->
  derivable Sigma (j_tm Gamma e (cell Eq 1 C x last)) ->
  derivable Sigma (j_tm Gamma cap (eqT moved_type (fst (lifted delta)) (fst other_pair))) ->
  derivable Sigma (j_tm Gamma diagonal_compared_first_action_reflected
    (eqT (if left then cell Eq 1 C x y else cell Eq 1 C y x) (move delta) (move other))).
Proof.
  intros checked Wt Xt Bt pt at' bt ht kt it ft dt ot e0t r0t et capt.
  pose proof (diagonal_compared_first_action_typed Sigma Gamma delta
    checked Wt Xt Bt pt at' bt ht kt it ft dt e0t r0t et) as bt_delta.
  pose proof (diagonal_compared_first_action_typed Sigma Gamma other
    checked Wt Xt Bt pt at' bt ht kt it ft ot e0t r0t et) as bt_other.
  fold beta moved_type moved in bt_other.
  fold beta moved_type moved in bt_delta.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked et)) as orig_t.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ orig_t) as [xt last_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked last_t)) as C_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked it)) as A_t.
  pose proof (diagonal_compared_open_first_typed Sigma Gamma checked Wt Xt Bt pt at' bt ht kt it e0t r0t)
    as body_t.
  assert (A_gap : derivable Sigma (j_side (s_gap Eq 1 A)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (C_gap : derivable Sigma (j_side (s_gap Eq 1 C)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  assert (C_shape : forall t u, eqT C t u = cell Eq 1 C t u).
  { intros. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ C_t). }
  assert (action_t : forall t,
    derivable Sigma (j_tm Gamma t (if left then cell Eq 1 A initial final else cell Eq 1 A final initial)) ->
    derivable Sigma (j_tm Gamma (move t) (if left then cell Eq 1 C x y else cell Eq 1 C y x))).
  { intros t tt. unfold move. destruct left; rewrite <- C_shape;
      unfold x,y; rewrite <- !body_instance.
    - exact (constant_result_congruence_typed Sigma Gamma 1 A C body initial final t checked A_t C_t A_gap
        (fun p' => formed_higher_reflexivity_typed _ _ _ _ _ _ p' C_t) body_t it ft tt).
    - exact (constant_result_congruence_typed Sigma Gamma 1 A C body final initial t checked A_t C_t A_gap
        (fun p' => formed_higher_reflexivity_typed _ _ _ _ _ _ p' C_t) body_t ft it tt). }
  assert (E_shape : forall t u, eqT moved_type t u = cell Eq 1 moved_type t u).
  { intros t u.
    pose proof (constant_body_instance _ _ _ _ _ _ checked body_t ft) as endpoint.
    rewrite body_instance in endpoint. fold y in endpoint.
    assert (T : derivable Sigma (j_ty Gamma moved_type)).
    { apply reflexivity_cell_formation; try assumption. exact (RenamingInduction.derivable_side_holds _ _ C_gap). }
    exact (formed_higher_equality_type _ _ _ _ _ _ _ _ T). }
  rewrite E_shape in bt_delta, bt_other, capt.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2
    (term_presupposition _ _ _ _ checked bt_delta))) as [transport_delta moved_delta].
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ (Logic.proj2
    (term_presupposition _ _ _ _ checked bt_other))) as [transport_other moved_other].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked moved_delta)) as moved_type_t.
  assert (moved_gap : derivable Sigma (j_side (s_gap Eq 1 moved_type)))
    by (eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]).
  pose proof (formed_higher_reflexivity_typed _ _ _ _ _ _ _ moved_type_t moved_delta) as id_t.
  rewrite E_shape in id_t.
  pose proof (equality_path_rebase_typed Sigma Gamma true 1 moved_type (fst (lifted delta)) (fst other_pair)
    (moved other) cap (beta other) checked moved_type_t moved_gap
    transport_delta transport_other moved_other capt bt_other) as rearrange_t.
  pose proof (equality_path_rebase_typed Sigma Gamma false 1 moved_type (moved delta) (moved delta)
    (fst (lifted delta)) (reflT moved_type (moved delta)) (beta delta) checked moved_type_t moved_gap
    moved_delta moved_delta transport_delta id_t bt_delta) as inverse_t.
  pose proof (equality_path_rebase_typed Sigma Gamma true 1 moved_type (moved delta) (fst (lifted delta))
    (moved other) inverse_beta rearrange checked moved_type_t moved_gap
    moved_delta transport_delta moved_other inverse_t rearrange_t) as normal_t.
  rewrite <- E_shape in normal_t.
  fold normalized in normal_t.
  pose proof (constant_body_instance _ _ _ _ _ _ checked body_t ft) as endpoint.
  rewrite body_instance in endpoint. fold y in endpoint.
  unfold diagonal_compared_first_action_reflected. destruct left eqn:orientation.
  - exact (equality_path_difference_inverse_reflect_typed 1 C x last y e (move delta) (move other)
      normalized Sigma Gamma checked C_t C_gap xt last_t endpoint et (action_t _ dt) (action_t _ ot)
      ltac:(unfold EqualityPathDifferenceReflection.T, EqualityPathDifferenceReflection.move, equality_path_difference_inverse;
        unfold moved at 1 2 in normal_t; rewrite orientation in normal_t; exact normal_t)).
  - exact (target_transport_cancel_prefix_typed 1 C y x last e (move delta) (move other)
      normalized Sigma Gamma checked C_t C_gap endpoint xt last_t et (action_t _ dt) (action_t _ ot)
      ltac:(unfold moved at 1 2 in normal_t; rewrite orientation in normal_t; exact normal_t)).
Qed.
End Reflection.
End Action.
