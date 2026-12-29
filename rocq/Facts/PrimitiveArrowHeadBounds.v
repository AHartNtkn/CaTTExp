(* The image and fill builders use unary arrow compositions and the displayed
   unary and binary maps. These lemmas reduce only those symbolic shapes. *)
From CaTTExp.Kernel Require Import Operations.
From CaTTExp.Facts Require Import OperationHeadBounds NamedHeadBounds.

Definition bounded_arrow n c :=
  exists W Z x y t, c = Hc W Z x y t /\ bounded_terms n [W; Z; x; y; t].

Lemma bounded_arrow_cell n c : bounded_arrow n c -> bounded_cel n c.
Proof.
  intros (W & Z & x & y & t & -> & heads).
  apply Forall_cons_iff in heads as [W_bound heads].
  apply Forall_cons_iff in heads as [Z_bound heads].
  apply Forall_cons_iff in heads as [x_bound heads].
  apply Forall_cons_iff in heads as [y_bound heads].
  apply Forall_cons_iff in heads as [t_bound _].
  change ((bounded_terms n [W] /\ term_head_bound Z <= n /\ Forall (bounded_face n) [(To, x, y)]) /\
    term_head_bound t <= n).
  split; [|exact t_bound]. split; [now constructor|].
  split; [exact Z_bound|]. constructor; [exact (conj x_bound y_bound)|constructor].
Qed.

Lemma bounded_arrow_eta n W Z x y t :
  bounded_terms n [W; Z; x; y; t] -> bounded_arrow n (Hc W Z x y t).
Proof. intro args. exists W, Z, x, y, t. now split. Qed.

Lemma bounded_pre_arrow n W f c :
  term_head_bound W <= n -> term_head_bound f <= n -> bounded_arrow n c ->
  bounded_arrow n (pre W f c).
Proof.
  intros W_bound f_bound (X & Y & a & b & t & -> & heads).
  apply Forall_cons_iff in heads as [X_bound heads].
  apply Forall_cons_iff in heads as [Y_bound heads].
  apply Forall_cons_iff in heads as [a_bound heads].
  apply Forall_cons_iff in heads as [b_bound heads].
  apply Forall_cons_iff in heads as [t_bound _].
  cbv beta iota zeta delta
    [pre whisk whisk_ trivial hom_of term inputs output base_of gap_of faces dim length
      forallb andb app flat_ins firstn plug_obs plug_maps plug_map_args plug_ob_args face_args
      generic map repeat seq vs combine fst snd Nat.add whisk_hom upto Hc dface flat_map ty_of fold_left base_ty].
  change (bounded_arrow n (Hc W Y (thenm W X Y f a) (thenm W X Y f b)
    (gencoh [star; star; star; maps [var 2] (var 0); maps [var 0] (var 1);
      maps [var 0] (var 1); cell To 1 (maps [var 0] (var 1)) (var 4) (var 5)]
      (cell To 1 (maps [var 2] (var 1))
        (thenm (var 2) (var 0) (var 1) (var 3) (var 4))
        (thenm (var 2) (var 0) (var 1) (var 3) (var 5))) [X; Y; W; f; a; b; t]))).
  apply bounded_arrow_eta. repeat constructor; try assumption.
  - apply bounded_thenm. now repeat constructor.
  - apply bounded_thenm. now repeat constructor.
  - apply bounded_gencoh.
    + repeat constructor; apply Nat.le_0_l.
    + apply bounded_cell. split; [apply Nat.le_0_l|].
      split; apply bounded_thenm; repeat constructor; apply Nat.le_0_l.
    + now repeat constructor.
Qed.

Lemma bounded_postc_arrow n c Z p :
  bounded_arrow n c -> term_head_bound Z <= n -> term_head_bound p <= n ->
  bounded_arrow n (postc c Z p).
Proof.
  intros (X & Y & a & b & t & -> & heads) Z_bound p_bound.
  unfold bounded_terms in heads. rewrite !Forall_cons_iff in heads.
  destruct heads as (X_bound & Y_bound & a_bound & b_bound & t_bound & _).
  change (bounded_arrow n (Hc X Z (thenm X Y Z a p) (thenm X Y Z b p)
    (gencoh [star; star; star; maps [var 1] (var 2); maps [var 0] (var 1);
      maps [var 0] (var 1); cell To 1 (maps [var 0] (var 1)) (var 4) (var 5)]
      (cell To 1 (maps [var 0] (var 2))
        (thenm (var 0) (var 1) (var 2) (var 4) (var 3))
        (thenm (var 0) (var 1) (var 2) (var 5) (var 3))) [X; Y; Z; p; a; b; t]))).
  apply bounded_arrow_eta. repeat constructor; try assumption.
  - apply bounded_thenm. now repeat constructor.
  - apply bounded_thenm. now repeat constructor.
  - apply bounded_gencoh.
    + repeat constructor; apply Nat.le_0_l.
    + apply bounded_cell. split; [apply Nat.le_0_l|].
      split; apply bounded_thenm; repeat constructor; apply Nat.le_0_l.
    + now repeat constructor.
Qed.

Lemma bounded_postc_binary n X Y Z V a p :
  bounded_terms n [X; Y; Z; V; a; p] -> bounded_cel n (postc (map_cel [X; Y] Z a) V p).
Proof.
  intro heads. unfold bounded_terms in heads. rewrite !Forall_cons_iff in heads.
  destruct heads as (X_bound & Y_bound & Z_bound & V_bound & a_bound & p_bound & _).
  change (bounded_cel n (map_cel [X; Y] V
    (gencoh [star; star; star; star; maps [var 2; var 3] (var 0); maps [var 0] (var 1)]
      (maps [var 2; var 3] (var 1)) [Z; V; X; Y; a; p]))).
  apply bounded_map_cel; [now repeat constructor|exact V_bound|].
  apply bounded_gencoh; [repeat constructor; apply Nat.le_0_l|apply Nat.le_0_l|now repeat constructor].
Qed.

Lemma bounded_seqc_arrow n c d :
  bounded_arrow n c -> bounded_arrow n d -> bounded_arrow n (seqc c d).
Proof.
  intros (W & Z & x & y & a & -> & left_heads)
    (W' & Z' & y' & z & b & -> & right_heads).
  unfold bounded_terms in left_heads, right_heads.
  rewrite !Forall_cons_iff in left_heads, right_heads.
  destruct left_heads as (W_bound & Z_bound & x_bound & y_bound & a_bound & _).
  destruct right_heads as (_ & _ & _ & z_bound & b_bound & _).
  change (bounded_arrow n (Hc W Z x z
    (gencoh [star; star; maps [var 0] (var 1); maps [var 0] (var 1);
      cell To 1 (maps [var 0] (var 1)) (var 2) (var 3); maps [var 0] (var 1);
      cell To 1 (maps [var 0] (var 1)) (var 3) (var 5)]
      (cell To 1 (maps [var 0] (var 1)) (var 2) (var 5)) [W; Z; x; y; a; z; b]))).
  apply bounded_arrow_eta. repeat constructor; try assumption.
  apply bounded_gencoh; [repeat constructor; apply Nat.le_0_l|apply Nat.le_0_l|now repeat constructor].
Qed.

Lemma bounded_postc_binary_term n X Y Z V a p :
  bounded_terms n [X; Y; Z; V; a; p] -> term_head_bound (term (postc (map_cel [X; Y] Z a) V p)) <= n.
Proof. intro terms. exact (Logic.proj2 (bounded_postc_binary n _ _ _ _ _ _ terms)). Qed.
