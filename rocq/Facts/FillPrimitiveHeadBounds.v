(* Compositional operation-head bounds for the diagrams in the fill interface. *)
From CaTTExp.Kernel Require Import Operations.
From CaTTExp.Facts Require Import OperationHeadBounds NamedHeadBounds PrimitiveBuilderHeadBounds
  PrimitiveArrowHeadBounds PrimitiveCoreHeadBounds PrimitiveCompositionHeadBounds.

Local Lemma bounded_N_sg n : signature_head_bound nat_sg <= n.
Proof. apply Nat.le_0_l. Qed.

Local Ltac fill_builder_bounds :=
  repeat first [
    match goal with
    | known : ?P |- ?goal_type => constr_eq P goal_type; exact known
    end |
    match goal with
    | |- Forall _ [] => constructor
    | |- Forall _ (_ :: _) => constructor
    | |- 0 <= _ => apply Nat.le_0_l
    | |- bounded_terms _ [] => constructor
    | |- bounded_terms _ (_ :: _) => constructor
    | |- bounded_entries _ [] => constructor
    | |- bounded_entries _ (_ :: _) => constructor
    | |- term_head_bound (var _) <= _ => apply bounded_var
    | |- term_head_bound I_ <= _ => apply Nat.le_0_l
    | |- term_head_bound N_ <= _ => apply bounded_N_sg
    | |- term_head_bound zero <= _ => apply bounded_N_sg
    | |- term_head_bound suc <= _ => apply bounded_N_sg
    | |- term_head_bound top <= _ => apply bounded_top
    | |- term_head_bound (gen _ _) <= _ => apply bounded_gen
    | |- term_head_bound (lft _ _ _) <= _ => apply bounded_lift
    | |- term_head_bound (core _) <= _ => apply bounded_core
    | |- term_head_bound (core_map _ _ _) <= _ => apply bounded_core_map
    | |- term_head_bound (times _ _) <= _ => apply bounded_times
    | |- term_head_bound (thenm _ _ _ _ _) <= _ => apply bounded_thenm
    | |- term_head_bound (comp3 _ _ _ _ _ _ _) <= _ => apply bounded_comp3
    | |- term_head_bound (proj1 _ _) <= _ => apply bounded_projection1
    | |- term_head_bound (term (postc (map_cel [_; _] _ _) _ _)) <= _ => apply bounded_postc_binary_term
    | |- term_head_bound (assoc _ _ _ _ _ _ _) <= _ => apply bounded_assoc
    | |- term_head_bound (whisk_eq _ _ _ _ _ _ _) <= _ => apply bounded_whisk_eq
    | |- term_head_bound (glue _ _ _ _ _) <= _ => apply bounded_glue; cbn [map snd app]
    | |- signature_head_bound (times_sg _ _) <= _ => apply bounded_times_sg
    | |- signature_head_bound (comma_ob_sg _ _ _ _ _ _ _) <= _ => apply bounded_comma_ob_sg
    | |- signature_head_bound (pull_sg _ _ _ _ _) <= _ => apply bounded_pull_sg
    | |- bounded_hom _ (H1 _ _) => unfold H1; apply bounded_set_gap, bounded_view
    | |- type_head_bound (maps _ _) <= _ => apply bounded_maps; split
    | |- type_head_bound (eqT _ _ _) <= _ => apply bounded_eqT
    | |- entry_head_bound carrier <= _ => apply Nat.le_0_l
    | |- entry_head_bound (proj ?t) <= ?n => change (term_head_bound t <= n)
    | |- entry_head_bound (op_ ?A) <= ?n => change (type_head_bound A <= n)
    | |- entry_head_bound (over ?t) <= ?n => change (term_head_bound t <= n)
    end].

Local Lemma bounded_Q_sg n : 1 <= n -> signature_head_bound Q_sg <= n.
Proof.
  intro primitive. unfold Q_sg. cbv zeta. apply bounded_sig; fill_builder_bounds.
Qed.

Local Lemma bounded_cubes_entries n Q :
  signature_head_bound Q <= n ->
  bounded_entries n [carrier; op_ (maps [var 1] N_);
    op_ (maps [gen (comma_ob_sg false 1 (gen Q 0) (var 1) N_ (gen Q 1) (var 2)) 0] (var 0))].
Proof. intro Q_bound. fill_builder_bounds. Qed.

Local Lemma bounded_cubes_sg n X :
  1 <= n -> term_head_bound X <= n -> signature_head_bound (cubes_sg X) <= n.
Proof.
  intros primitive X_bound.
  pose proof (bounded_cubes_entries n Q_sg (bounded_Q_sg n primitive)) as entries_bound.
  unfold cubes_sg. apply bounded_sig; [exact entries_bound|now constructor].
Qed.

Local Lemma bounded_Cube n X : 1 <= n -> term_head_bound X <= n -> term_head_bound (Cube X) <= n.
Proof.
  intros primitive X_bound.
  assert (cubes_bound : signature_head_bound (cubes_sg X) <= n) by now apply bounded_cubes_sg.
  unfold Cube. fill_builder_bounds.
Qed.

Local Lemma bounded_Cube_map n X Y f :
  1 <= n -> bounded_terms n [X; Y; f] -> term_head_bound (Cube_map X Y f) <= n.
Proof.
  intros primitive heads. unfold bounded_terms in heads.
  rewrite !Forall_cons_iff in heads. destruct heads as (X_bound & Y_bound & f_bound & _).
  assert (X_sg : signature_head_bound (cubes_sg X) <= n) by now apply bounded_cubes_sg.
  assert (Y_sg : signature_head_bound (cubes_sg Y) <= n) by now apply bounded_cubes_sg.
  assert (Q_bound : signature_head_bound Q_sg <= n) by now apply bounded_Q_sg.
  unfold Cube_map. cbv zeta. fill_builder_bounds.
Qed.

Local Lemma bounded_S_sg n : signature_head_bound S_sg <= n.
Proof.
  unfold S_sg. cbv zeta. apply bounded_sig; fill_builder_bounds.
Qed.

Local Lemma bounded_S_over n W j :
  term_head_bound W <= n -> term_head_bound j <= n -> signature_head_bound (S_over W j) <= n.
Proof.
  intros W_bound j_bound.
  assert (S_bound : signature_head_bound S_sg <= n) by apply bounded_S_sg.
  unfold S_over. fill_builder_bounds.
Qed.

Local Lemma bounded_Lifts_entries n SW q :
  term_head_bound SW <= n -> term_head_bound q <= n ->
  bounded_entries n
    [carrier; op_ (maps [var 3] (var 1)); op_ (maps [var 3] N_); op_ (maps [SW] (var 0));
      op_ (eqT (maps [SW] (var 1))
        (thenm SW (var 0) (var 1) (var 6) (var 2))
        (thenm SW (var 3) (var 1) q (var 4)))].
Proof. intros SW_bound q_bound. fill_builder_bounds. Qed.

Local Lemma bounded_Lifts_sg n G H g :
  bounded_terms n [G; H; g] -> signature_head_bound (Lifts_sg G H g) <= n.
Proof.
  intro heads.
  pose (S := S_over (var 3) (var 5)).
  pose proof (bounded_S_over n (var 3) (var 5) (bounded_var n 3) (bounded_var n 5)) as S_bound.
  pose proof (bounded_Lifts_entries n (gen S 0) (gen S 2)
    (bounded_gen n S 0 S_bound) (bounded_gen n S 2 S_bound)) as entries_bound.
  unfold Lifts_sg. apply bounded_sig; [exact entries_bound|exact heads].
Qed.

Local Lemma bounded_Im_sg n G H a :
  bounded_terms n [G; H; a] -> signature_head_bound (Im_sg G H a) <= n.
Proof.
  intro heads.
  assert (P_bound : signature_head_bound (pull_sg (var 3) (var 3) (var 1) (var 4) (var 4)) <= n)
    by (apply bounded_pull_sg; fill_builder_bounds).
  unfold Im_sg. cbv zeta. apply bounded_sig; [|exact heads].
  fill_builder_bounds.
Qed.

Local Lemma bounded_gap_lift n L SW GN H G q x g j :
  signature_head_bound L <= n ->
  bounded_terms n [SW; GN; H; G; q; x; g; j] ->
  term_head_bound
    (lft L [glue (H1 SW H)
      [thenm SW GN H q (thenm GN G H x g); comp3 SW GN G H q x g]
      [(0, 1, assoc SW GN G H q x g)] 1 0;
      thenm SW GN G q x; j; thenm GN G H x g; GN] 0) <= n.
Proof.
  intros L_bound terms. unfold bounded_terms in terms.
  rewrite !Forall_cons_iff in terms.
  destruct terms as (SW_bound & GN_bound & H_bound & G_bound & q_bound & x_bound & g_bound & j_bound & _).
  apply bounded_lift; [exact L_bound|]. fill_builder_bounds.
Qed.

Local Lemma bounded_gap_map n G H g :
  bounded_terms n [G; H; g] -> term_head_bound (gap_map G H g) <= n.
Proof.
  intro heads.
  pose proof (bounded_Lifts_sg n G H g heads) as Li_bound.
  pose proof (Forall_inv heads) as G_bound.
  pose proof (Forall_inv (Forall_inv_tail heads)) as H_bound.
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail heads))) as g_bound.
  pose (P := times_sg G N_).
  assert (P_bound : signature_head_bound P <= n)
    by exact (bounded_times_sg n G N_ G_bound (bounded_N_sg n)).
  pose (R := S_over (gen P 0) (gen P 2)).
  assert (R_bound : signature_head_bound R <= n)
    by exact (bounded_S_over n (gen P 0) (gen P 2)
      (bounded_gen n P 0 P_bound) (bounded_gen n P 2 P_bound)).
  assert (terms : bounded_terms n [gen R 0; gen P 0; H; G; gen R 2; gen P 1; g; gen P 2]).
  { constructor; [exact (bounded_gen n R 0 R_bound)|].
    constructor; [exact (bounded_gen n P 0 P_bound)|].
    constructor; [exact H_bound|]. constructor; [exact G_bound|].
    constructor; [exact (bounded_gen n R 2 R_bound)|].
    constructor; [exact (bounded_gen n P 1 P_bound)|].
    constructor; [exact g_bound|]. constructor; [exact (bounded_gen n P 2 P_bound)|constructor]. }
  exact (bounded_gap_lift n (Lifts_sg G H g) (gen R 0) (gen P 0) H G
    (gen R 2) (gen P 1) g (gen P 2) Li_bound terms).
Qed.

Lemma bounded_fill_premise n X Y f :
  1 <= n -> bounded_terms n [X; Y; f] ->
  term_head_bound (fst (fst (fill_premise X Y f))) <= n /\
  term_head_bound (snd (fst (fill_premise X Y f))) <= n /\
  term_head_bound (snd (fill_premise X Y f)) <= n.
Proof.
  intros primitive heads.
  assert (map_bound : term_head_bound (Cube_map X Y f) <= n) by now apply bounded_Cube_map.
  unfold bounded_terms in heads. rewrite !Forall_cons_iff in heads.
  destruct heads as (X_bound & Y_bound & f_bound & _).
  assert (C_bound : term_head_bound (Cube X) <= n) by now apply bounded_Cube.
  assert (D_bound : term_head_bound (Cube Y) <= n) by now apply bounded_Cube.
  assert (args : bounded_terms n [Cube X; Cube Y; Cube_map X Y f]) by fill_builder_bounds.
  assert (Li_bound : signature_head_bound (Lifts_sg (Cube X) (Cube Y) (Cube_map X Y f)) <= n)
    by now apply bounded_Lifts_sg.
  assert (gap_bound : term_head_bound (gap_map (Cube X) (Cube Y) (Cube_map X Y f)) <= n)
    by now apply bounded_gap_map.
  assert (P_bound : signature_head_bound (Im_sg (times (Cube X) N_)
    (gen (Lifts_sg (Cube X) (Cube Y) (Cube_map X Y f)) 0)
    (gap_map (Cube X) (Cube Y) (Cube_map X Y f))) <= n)
    by (apply bounded_Im_sg; fill_builder_bounds).
  unfold fill_premise. cbn [fst snd]. repeat split; fill_builder_bounds.
Qed.
