(* Arrow endpoint, tensor, and move builders preserve operation-head bounds. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import OperationHeadBounds OperationHeadTraversal NamedHeadBounds
  CompositeHeadBounds ContractionInputHeadBounds RuleHeadBounds WhiskHeadBounds.

Definition bounded_slot n I :=
  term_head_bound (I_0 I) <= n /\ term_head_bound (I_1 I) <= n /\ term_head_bound (I_i I) <= n.

Lemma bounded_the_I n i : bounded_slot n (the_I i).
Proof. split; [apply Nat.le_0_l|]. split; apply Nat.le_0_l. Qed.

Local Lemma bounded_at_end n I b c :
  bounded_slot n I -> bounded_cel n c -> bounded_cel n (at_end I b c).
Proof.
  intros [left [right _]] shape. unfold at_end.
  apply bounded_whisk; [|constructor|exact shape].
  apply Forall_app. split; [apply WhiskHeadBounds.bounded_none_plugs|].
  constructor; [|apply WhiskHeadBounds.bounded_none_plugs].
  split; [constructor|now destruct b].
Qed.

Local Lemma bounded_end_hom n I b H :
  bounded_slot n I -> bounded_hom n H -> bounded_hom n (end_hom I b H).
Proof.
  intros slot shape.
  exact (Logic.proj1 (bounded_at_end n I b (Cel H (var 0)) slot (conj shape (bounded_var n 0)))).
Qed.

Lemma bounded_tensor_fuel n fuel :
  (forall I H p q, bounded_slot n I -> bounded_hom n H ->
    term_head_bound p <= n -> term_head_bound q <= n -> bounded_hom n (tens_ fuel I H p q)) /\
  (forall I c, bounded_slot n I -> bounded_cel n c -> bounded_cel n (tens_cel fuel I c)).
Proof.
  induction fuel as [|fuel [IH_hom IH_cel]].
  - split; intros; assumption.
  - split.
    + intros I H p q slot shape left right.
      pose (P := Cel (set_gap (I_at I) (end_hom I false H)) p).
      pose (Q := Cel (set_gap (I_at I) (end_hom I true H)) q).
      assert (P_bound : bounded_cel n P) by (split; [apply bounded_set_gap; now apply bounded_end_hom|exact left]).
      assert (Q_bound : bounded_cel n Q) by (split; [apply bounded_set_gap; now apply bounded_end_hom|exact right]).
      cbn [tens_]. fold P Q. destruct (dim H) as [|d].
      * apply bounded_with_face; [exact (Logic.proj1 P_bound)|exact left|exact right].
      * assert (faces_bound : forall j b, bounded_cel n (tens_cel fuel I (face b j H))).
        { intros j b. apply IH_cel; [exact slot|now apply bounded_selected_face]. }
        set (boundary := fix boundary (l : bool) (j : nat) (c : cel) : cel :=
          match j with
          | 0 => c
          | S i => if l then cmp i (boundary false i c) (tens_cel fuel I (face true i H))
                   else pcmp i (tens_cel fuel I (face false i H)) (boundary true i c)
          end).
        assert (boundary_bound : forall j l c, bounded_cel n c -> bounded_cel n (boundary l j c)).
        { intro j. induction j as [|i IH]; intros l c bound; [exact bound|].
          unfold boundary at 1. fold boundary. destruct l.
          - apply bounded_cmp; [now apply IH|apply faces_bound].
          - apply bounded_pcmp; [apply faces_bound|now apply IH]. }
        assert (finish : forall c d', bounded_cel n c -> bounded_cel n d' ->
          let s := cmp d (tens_cel fuel I (face false d H)) (boundary true d c) in
          let t := cmp d (boundary false d d') (tens_cel fuel I (face true d H)) in
          bounded_hom n (with_face (hom_of s) To (term s) (term t))).
        { intros c d' c_bound d_bound. cbv zeta.
          pose proof (bounded_cmp n d _ _ (faces_bound d false) (boundary_bound d true c c_bound)) as s.
          pose proof (bounded_cmp n d _ _ (boundary_bound d false d' d_bound) (faces_bound d true)) as t.
          exact (bounded_with_face n _ To _ _ (Logic.proj1 s) (Logic.proj2 s) (Logic.proj2 t)). }
        fold boundary. destruct (Nat.even d); [exact (finish Q P Q_bound P_bound)|exact (finish P Q P_bound Q_bound)].
    + intros I [H t] slot given. destruct given as [shape t_bound].
      cbn [tens_cel hom_of term]. cbv zeta.
      pose (G := generic 0 H).
      pose (o := shape_size H).
      pose (J := Slot (var (I_at I)) (var (S o)) (var (S (S o))) (var (S (S (S o)))) (I_at I)).
      fold G o J.
      assert (whole : forall I c, bounded_slot n I -> bounded_cel n c ->
        bounded_hom n (tens_ fuel I (hom_of c) (term (at_end I false c)) (term (at_end I true c)))).
      { intros K c slot_K c_bound. apply IH_hom; [exact slot_K|exact (Logic.proj1 c_bound)| |].
        - exact (Logic.proj2 (bounded_at_end n K false c slot_K c_bound)).
        - exact (Logic.proj2 (bounded_at_end n K true c slot_K c_bound)). }
      assert (G_bound : bounded_hom n G) by apply bounded_generic.
      assert (J_bound : bounded_slot n J) by (repeat split; apply bounded_var).
      split; [exact (whole I (Cel H t) slot (conj shape t_bound))|].
      apply bounded_gencoh.
      * apply Forall_app. split; [apply bounded_generic_ctx|].
        constructor; [now apply bounded_ty_of|].
        repeat constructor; apply Nat.le_0_l.
      * apply bounded_ty_of. exact (whole J (Cel G (var o)) J_bound (conj G_bound (bounded_var n o))).
      * apply Forall_app. split; [now apply bounded_shape_args|].
        destruct slot as (left & right & arrow).
        constructor; [exact t_bound|]. constructor; [exact left|].
        constructor; [exact right|]. constructor; [exact arrow|constructor].
Qed.

Lemma bounded_tens n I H p q :
  bounded_slot n I -> bounded_hom n H ->
  term_head_bound p <= n -> term_head_bound q <= n -> bounded_hom n (tens I H p q).
Proof. exact (Logic.proj1 (bounded_tensor_fuel n (3 * S (dim H))) I H p q). Qed.

Lemma bounded_at_arrow n I c :
  bounded_slot n I -> bounded_cel n c -> bounded_cel n (at_arrow I c).
Proof. exact (Logic.proj2 (bounded_tensor_fuel n (3 * S (dim (hom_of c)))) I c). Qed.

Local Lemma bounded_con_eq n H left u C p y c :
  bounded_hom n H -> term_head_bound u <= n -> type_head_bound (C (var 1)) <= n ->
  term_head_bound p <= n -> term_head_bound y <= n -> term_head_bound c <= n ->
  term_head_bound (con_eq H left u C p y c) <= n.
Proof.
  intros shape u_bound C_bound p_bound y_bound c_bound.
  change (Nat.max (Nat.max (type_head_bound (ty_of H)) (term_head_bound u))
    (Nat.max (type_head_bound (C (var 1))) (Nat.max (term_head_bound p) (args_head_bound [c;y]))) <= n).
  rewrite !Nat.max_lub_iff.
  split; [split; [now apply bounded_ty_of|exact u_bound]|].
  split; [exact C_bound|]. split; [exact p_bound|].
  apply list_head_bound_iff. now constructor; [|constructor].
Qed.

Lemma bounded_mv n i H a b a' b' m k l :
  bounded_hom n H -> bounded_terms n [a; b; a'; b'; m; k; l] ->
  term_head_bound (mv i H a b a' b' m k l) <= n.
Proof.
  intros shape payload.
  unfold bounded_terms in payload. rewrite !Forall_cons_iff in payload.
  destruct payload as (a_bound & b_bound & a'_bound & b'_bound & m_bound & k_bound & l_bound & _).
  pose (I := the_I i).
  assert (ends : forall b, bounded_hom n (set_gap i (end_hom I b H))).
  { intro b0. apply bounded_set_gap, bounded_end_hom; [apply bounded_the_I|exact shape]. }
  unfold mv. fold I. destruct (faces H).
  - pose (A := end_hom I false H).
    pose (G := set_gap i (generic 0 A)). pose (L := set_gap (length (inputs A)) G).
    pose (o := shape_size A). fold A G L o.
    assert (G_bound : bounded_hom n G) by (apply bounded_set_gap, bounded_generic).
    assert (L_bound : bounded_hom n L) by (apply bounded_set_gap; exact G_bound).
    pose proof (Logic.proj2 (bounded_ty_of n G) G_bound) as G_type.
    apply bounded_gencoh.
    + apply Forall_app. split; [apply bounded_generic_ctx|].
      do 2 (constructor; [exact G_type|]).
      constructor; [apply bounded_eq; auto using bounded_var|].
      do 2 (constructor; [exact G_type|]).
      constructor; [apply bounded_eq; auto using bounded_var|].
      constructor; [apply bounded_cell; split; [exact G_type|split; apply bounded_var]|constructor].
    + apply bounded_cell. split; [exact G_type|split; apply bounded_var].
    + apply Forall_app. split.
      * apply bounded_shape_args, bounded_end_hom; [apply bounded_the_I|exact shape].
      * repeat constructor; assumption.
  - pose (H2 := view (wk_ty 2 (ty_of H))). fold H2.
    assert (H2_bound : bounded_hom n H2).
    { unfold H2, wk_ty. now apply bounded_view, rename_type_head_bound, bounded_ty_of. }
    apply bounded_con_eq; [apply ends|exact b_bound| | |exact b'_bound|exact l_bound].
    + apply bounded_ty_of, bounded_tens; [apply bounded_the_I|exact H2_bound| |apply bounded_var].
      unfold wk. now apply rename_term_head_bound.
    + apply bounded_con_eq; [apply ends|exact a_bound| |exact m_bound|exact a'_bound|exact k_bound].
      apply bounded_ty_of, bounded_tens; [apply bounded_the_I|exact H2_bound|apply bounded_var|].
      unfold wk. now apply rename_term_head_bound.
Qed.

Lemma bounded_mv_higher n I c p k0 q k1 :
  bounded_slot n I -> bounded_cel n c -> bounded_terms n [p; k0; q; k1] ->
  term_head_bound (mv_higher I c p k0 q k1) <= n.
Proof.
  destruct c as [H t]. intros (left & right & edge) [H_bound t_bound] payload.
  set (G := generic 0 H).
  set (J := arrow_move_slot H).
  assert (G_bound : bounded_hom n G) by apply bounded_generic.
  assert (J_bound : bounded_slot n J) by (repeat split; apply bounded_var).
  assert (end_bound : forall b, bounded_hom n (end_hom J b G))
    by (intro b; now apply bounded_end_hom).
  assert (end_term_bound : forall b,
    term_head_bound (term (at_end J b (Cel G (var (shape_size H))))) <= n).
  { intro b. exact (Logic.proj2 (bounded_at_end n J b (Cel G (var (shape_size H))) J_bound
      (conj G_bound (bounded_var n _)))). }
  unfold mv_higher. cbn [hom_of term]. apply bounded_gencoh.
  - unfold arrow_move_telescope. cbn zeta. fold G J.
    apply Forall_app. split; [apply bounded_generic_ctx|].
    constructor; [now apply bounded_ty_of|].
    do 3 (constructor; [apply Nat.le_0_l|]).
    constructor; [apply bounded_ty_of, end_bound|].
    constructor.
    { apply bounded_cell. split; [apply bounded_ty_of, end_bound|].
      split; [apply end_term_bound|apply bounded_var]. }
    constructor; [apply bounded_ty_of, end_bound|].
    constructor; [|constructor].
    apply bounded_cell. split; [apply bounded_ty_of, end_bound|].
    split; [apply end_term_bound|apply bounded_var].
  - unfold arrow_move_type. cbn zeta. fold G J.
    apply bounded_ty_of, bounded_tens; auto using bounded_var.
  - apply Forall_app. split; [now apply bounded_shape_args|].
    constructor; [exact t_bound|]. constructor; [exact left|].
    constructor; [exact right|]. constructor; [exact edge|exact payload].
Qed.

Lemma bounded_arrow_move n I c p k0 q k1 :
  bounded_slot n I -> bounded_cel n c -> bounded_terms n [p; k0; q; k1] ->
  term_head_bound (arrow_move I c p k0 q k1) <= n.
Proof.
  destruct c as [H t]. intros slot c_bound payload.
  unfold arrow_move. cbn [hom_of]. destruct (faces H).
  - unfold bounded_terms in payload. rewrite !Forall_cons_iff in payload.
    destruct payload as (p_bound & k0_bound & q_bound & k1_bound & _).
    apply bounded_mv; [exact (Logic.proj1 c_bound)|].
    constructor; [exact (Logic.proj2 (bounded_at_end n I false _ slot c_bound))|].
    constructor; [exact (Logic.proj2 (bounded_at_end n I true _ slot c_bound))|].
    constructor; [exact p_bound|]. constructor; [exact q_bound|].
    constructor; [exact (Logic.proj2 (bounded_at_arrow n I _ slot c_bound))|].
    now constructor; [|constructor].
  - now apply bounded_mv_higher.
Qed.

Lemma arrow_rule_head_bounds Σ Xs Ys Z bs p q r i :
  term_rule_head_bounds Σ (arr Xs Ys Z bs p q r i).
Proof.
  intros Γ A ps row _ premises. cbn [rule_tm] in row.
  destruct (i <? 4); [|discriminate]. injection row as <- <-.
  pose (H := arr_hom Xs Ys Z bs).
  pose (I := the_I (length Xs)).
  pose (n := symbol_count + length Σ).
  pose (a := arr Xs Ys Z bs p q r).
  pose proof (Logic.proj2 (Forall_inv premises)) as type.
  pose proof (Forall_inv_tail premises) as ends.
  destruct (Forall_inv ends) as [p_bound p_type].
  destruct (Forall_inv (Forall_inv_tail ends)) as [q_bound q_type].
  destruct (Forall_inv (Forall_inv_tail (Forall_inv_tail ends))) as [r_bound r_type].
  assert (display : forall j, term_head_bound (a j) <= n).
  { intro j. unfold a. apply arrow_display_head_bound; assumption. }
  split; [apply display|]. destruct i as [|[|[|i]]].
  - exact type.
  - apply bounded_eqT; [exact p_type| |exact p_bound].
    exact (Logic.proj2 (bounded_at_end n I false (Cel H (a 0)) (bounded_the_I n _)
      (conj (Logic.proj1 (bounded_ty_of n H) type) (display 0)))).
  - apply bounded_eqT; [exact q_type| |exact q_bound].
    exact (Logic.proj2 (bounded_at_end n I true (Cel H (a 0)) (bounded_the_I n _)
      (conj (Logic.proj1 (bounded_ty_of n H) type) (display 0)))).
  - apply bounded_eq; [now apply bounded_ty_of| |exact r_bound].
    assert (H_bound : bounded_hom n H) by now apply bounded_ty_of.
    assert (c_bound : bounded_cel n (Cel H (a 0))) by exact (conj H_bound (display 0)).
    apply bounded_arrow_move; [apply bounded_the_I|exact c_bound|].
    constructor; [exact p_bound|]. constructor; [exact (display 1)|].
    constructor; [exact q_bound|]. constructor; [exact (display 2)|constructor].
Qed.
