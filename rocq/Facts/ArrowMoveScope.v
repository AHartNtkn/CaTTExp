(* Scope of the move between endpoints used by the last arrow component. *)
From CaTTExp.Kernel Require Import Rules Scope.
From CaTTExp.Facts Require Import ArrowTensorScope CompositeScope NamedScope ScopeTraversal WhiskScope.
Import ListNotations.

Lemma the_I_scope n slot : scoped_slot n (the_I slot).
Proof.
  assert (signature : scoped_sg n arrow_sg).
  { cbn [arrow_sg scoped_tm scoped_sg scoped_bindings total entry_size scoped_entry
      scoped_ty scoped_all length Nat.add]. repeat split; lia. }
  exact (conj signature (conj signature signature)).
Qed.

Local Lemma view_fold_base g (fs : list (kind * tm * tm)) A :
  base_of (view (fold_left (fun B '(k,t,u) => cell k g B t u) fs A)) = base_of (view A).
Proof.
  revert A. induction fs as [|[[k t] u] fs IH]; intro A; [reflexivity|].
  cbn [fold_left]. now rewrite IH.
Qed.

Lemma view_ty_of_base H :
  base_of (view (ty_of H)) = base_of H.
Proof.
  unfold ty_of. rewrite view_fold_base. now destruct (base_of H) as [[Xs Z]|].
Qed.

Lemma view_ren_base f A :
  base_of (view (ren_ty f A)) =
  option_map (fun '(Xs,Z) => (map (ren f) Xs, ren f Z)) (base_of (view A)).
Proof.
  induction A; [reflexivity|reflexivity|exact IHA].
Qed.

Local Lemma valid_slot_weaken I H m :
  valid_slot I H -> valid_slot I (view (wk_ty m (ty_of H))).
Proof.
  unfold valid_slot, inputs, wk_ty. rewrite view_ren_base, view_ty_of_base.
  destruct (base_of H) as [[Xs Z]|]; [|intros [impossible _]; contradiction].
  cbn [option_map]. rewrite length_map. intros [_ bound]. now split; [discriminate|].
Qed.

Local Lemma con_eq_scope n H left u C p y c :
  scoped_hom n H -> scoped_tm n u -> scoped_ty (2+n) (C (var 1)) ->
  scoped_tm n p -> scoped_tm n y -> scoped_tm n c ->
  scoped_tm n (con_eq H left u C p y c).
Proof.
  intros H_scope u_scope motive p_scope y_scope c_scope.
  exact (conj (conj (Logic.proj2 (ty_of_scope n H) H_scope) u_scope)
    (conj motive (conj p_scope (conj c_scope (conj y_scope I))))).
Qed.

Local Lemma equality_hom_scope n H t u :
  scoped_hom n H -> scoped_tm n t -> scoped_tm n u -> scoped_ty n (eq_ H t u).
Proof. intros typed left right. exact (conj (Logic.proj2 (ty_of_scope n H) typed) (conj left right)). Qed.

Local Lemma to_hom_scope n H t u :
  scoped_hom n H -> scoped_tm n t -> scoped_tm n u -> scoped_ty n (to_ H t u).
Proof. intros typed left right. exact (conj (Logic.proj2 (ty_of_scope n H) typed) (conj left right)). Qed.

Local Lemma move_tail_levels n H :
  let G := set_gap n (generic 0 H) in let L := set_gap (length (inputs H)) G in
  let o := shape_size H in
  levels_scope o [ty_of G; ty_of G; eq_ L (var o) (var (o + 1)); ty_of G; ty_of G;
    eq_ L (var (o + 3)) (var (o + 4)); to_ G (var o) (var (o + 3))].
Proof.
  cbn zeta.
  set (o := shape_size H). set (G := set_gap n (generic 0 H)).
  set (L := set_gap (length (inputs H)) G).
  assert (G_scope : scoped_hom o G) by (apply scoped_view_unchanged_gap, generic_hom_scope).
  assert (L_scope : scoped_hom o L) by now apply scoped_view_unchanged_gap.
  intros [|[|[|[|[|[|[|i]]]]]]] B found; [| | | | | | |destruct i; discriminate];
    injection found as <-.
  all: try solve [apply ty_of_scope, (scoped_hom_weaken_depth o); [lia|exact G_scope]].
  all: try solve [apply equality_hom_scope; [apply (scoped_hom_weaken_depth o); [lia|exact L_scope]|cbn [scoped_tm]; lia|cbn [scoped_tm]; lia]].
Qed.

Theorem mv_scope depth n H a b a' b' m k l :
  valid_slot (the_I n) H -> scoped_hom depth H ->
  scoped_tm depth a -> scoped_tm depth b -> scoped_tm depth a' -> scoped_tm depth b' ->
  scoped_tm depth m -> scoped_tm depth k -> scoped_tm depth l ->
  scoped_tm depth (mv n H a b a' b' m k l).
Proof.
  intros located H_scope sa sb sa' sb' sm sk sl.
  unfold mv. destruct (faces H) as [|face more].
  - set (A := end_hom (the_I n) false H).
    set (G := set_gap n (generic 0 A)). set (L := set_gap (length (inputs A)) G).
    set (o := shape_size A). fold A G L o.
    assert (A_scope : scoped_hom depth A) by (apply endpoint_hom_scope; [exact located|exact H_scope|apply the_I_scope]).
    apply gencoh_scope.
    + apply levels_scope_app; [apply generic_ctx_levels|].
      rewrite generic_ctx_length, Nat.add_0_l. apply move_tail_levels.
    + rewrite length_app, generic_ctx_length. cbn [length]. fold o.
      apply to_hom_scope.
      * apply (scoped_hom_weaken_depth o).
        -- change (o <= o + 7). lia.
        -- apply scoped_view_unchanged_gap, generic_hom_scope.
      * cbn [scoped_tm]. fold (end_hom (the_I n) false H). fold o. lia.
      * cbn [scoped_tm]. fold (end_hom (the_I n) false H). fold o. lia.
    + apply scoped_all_app. split; [now apply scoped_shape_arguments|].
      cbn [scoped_all]. tauto.
  - set (I := the_I n).
    set (H2 := view (wk_ty 2 (ty_of H))).
    assert (H2_scope : scoped_hom (2 + depth) H2).
    { apply view_scope, wk_ty_scope_iff, ty_of_scope. exact H_scope. }
    assert (H2_valid : valid_slot I H2) by now apply valid_slot_weaken.
    assert (motive_left : scoped_ty (2+depth) (ty_of (tens I H2 (var 1) (wk 2 b)))).
    { apply ty_of_scope, tens_scope; try assumption.
      - apply the_I_scope.
      - cbn [scoped_tm]. lia.
      - now apply wk_tm_scope_iff. }
    assert (motive_right : scoped_ty (2+depth) (ty_of (tens I H2 (wk 2 a') (var 1)))).
    { apply ty_of_scope, tens_scope; try assumption.
      - apply the_I_scope.
      - now apply wk_tm_scope_iff.
      - cbn [scoped_tm]. lia. }
    assert (forall b, scoped_hom depth (set_gap n (end_hom I b H))) as ends_scope.
    { intro b0. apply scoped_view_unchanged_gap, endpoint_hom_scope; [exact located|exact H_scope|apply the_I_scope]. }
    fold I H2. apply con_eq_scope; try assumption; [apply ends_scope|].
    apply con_eq_scope; try assumption. apply ends_scope.
Qed.

Local Lemma arrow_move_slot_scope depth H :
  S (S (S (shape_size H))) < depth ->
  scoped_slot depth (arrow_move_slot H).
Proof.
  intro inside. unfold scoped_slot, arrow_move_slot.
  cbn [I_0 I_1 I_i scoped_tm]. repeat split; lia.
Qed.

Local Lemma arrow_move_telescope_scope H :
  valid_slot (arrow_move_slot H) H ->
  levels_scope 0 (arrow_move_telescope H).
Proof.
  intro located.
  set (G := generic 0 H).
  set (o := shape_size H).
  set (J := arrow_move_slot H).
  assert (inside : gap_of H < o).
  { destruct located as [present slot].
    change (gap_of H < length (inputs H)) in slot.
    unfold o, shape_size, inputs in *. destruct (base_of H) as [[Xs Z]|]; [lia|contradiction]. }
  assert (valid_G : valid_slot J G) by now apply valid_slot_generic.
  assert (G_scope : forall depth, o <= depth -> scoped_hom depth G).
  { intros depth widens. apply (scoped_hom_weaken_depth o); [exact widens|apply generic_hom_scope]. }
  assert (end_scope : forall depth b, S (S (S o)) < depth ->
    scoped_hom depth (end_hom J b G)).
  { intros depth b bound. apply endpoint_hom_scope; [exact valid_G|apply G_scope|apply arrow_move_slot_scope]; lia. }
  assert (end_term_scope : forall depth b, S (S (S o)) < depth ->
    scoped_tm depth (term (at_end J b (Cel G (var o))))).
  { intros depth b bound. apply endpoint_term_scope; [exact valid_G| |now apply arrow_move_slot_scope].
    split; [apply G_scope|cbn [term scoped_tm]]; lia. }
  unfold arrow_move_telescope. cbn zeta. fold G o J.
  apply levels_scope_app; [apply generic_ctx_levels|].
  rewrite generic_ctx_length, Nat.add_0_l. fold o.
  intros [|[|[|[|[|[|[|[|i]]]]]]]] A found; [| | | | | | | |destruct i; discriminate];
    injection found as <-.
  - apply ty_of_scope, G_scope. lia.
  - cbn [J arrow_move_slot I_ob scoped_ty scoped_all scoped_tm]. split; lia.
  - cbn [J arrow_move_slot I_ob scoped_ty scoped_all scoped_tm]. split; lia.
  - cbn [J arrow_move_slot I_ob I_0 I_1 scoped_ty scoped_all scoped_tm]. repeat split; lia.
  - apply ty_of_scope, end_scope. lia.
  - split; [apply ty_of_scope, end_scope|split; [apply end_term_scope|cbn [scoped_tm]]]; lia.
  - apply ty_of_scope, end_scope. lia.
  - split; [apply ty_of_scope, end_scope|split; [apply end_term_scope|cbn [scoped_tm]]]; lia.
Qed.

Lemma mv_higher_scope depth I c p k0 q k1 :
  valid_slot (arrow_move_slot (hom_of c)) (hom_of c) ->
  scoped_slot depth I -> scoped_cel depth c ->
  scoped_tm depth p -> scoped_tm depth k0 -> scoped_tm depth q -> scoped_tm depth k1 ->
  scoped_tm depth (mv_higher I c p k0 q k1).
Proof.
  destruct c as [H t]. cbn [hom_of term].
  intros located [left [right edge]] [H_scope t_scope] p_scope k0_scope q_scope k1_scope.
  unfold mv_higher. cbn [hom_of term]. apply gencoh_scope.
  - now apply arrow_move_telescope_scope.
  - unfold arrow_move_telescope, arrow_move_type. cbn zeta.
    rewrite length_app, generic_ctx_length. cbn [length].
    apply ty_of_scope, tens_scope.
    + now apply valid_slot_generic.
    + apply arrow_move_slot_scope. lia.
    + apply (scoped_hom_weaken_depth (shape_size H)); [lia|apply generic_hom_scope].
    + cbn [scoped_tm]. lia.
    + cbn [scoped_tm]. lia.
  - apply scoped_all_app. split; [now apply scoped_shape_arguments|].
    cbn [scoped_all]. tauto.
Qed.

Theorem arrow_move_scope depth I c p k0 q k1 :
  I_at I = gap_of (hom_of c) ->
  valid_slot I (hom_of c) -> scoped_slot depth I -> scoped_cel depth c ->
  scoped_tm depth p -> scoped_tm depth k0 -> scoped_tm depth q -> scoped_tm depth k1 ->
  scoped_tm depth (arrow_move I c p k0 q k1).
Proof.
  destruct c as [H t]. cbn [hom_of term].
  intros gap located slot c_scope p_scope k0_scope q_scope k1_scope.
  unfold arrow_move. cbn [hom_of]. destruct (faces H).
  - apply mv_scope.
    + exact located.
    + exact (Logic.proj1 c_scope).
    + now apply endpoint_term_scope.
    + now apply endpoint_term_scope.
    + exact p_scope.
    + exact q_scope.
    + exact (Logic.proj2 (at_arrow_scope depth I (Cel H t) located slot c_scope)).
    + exact k0_scope.
    + exact k1_scope.
  - apply mv_higher_scope; try assumption.
    unfold valid_slot, arrow_move_slot. cbn [hom_of I_at]. rewrite <- gap. exact located.
Qed.
