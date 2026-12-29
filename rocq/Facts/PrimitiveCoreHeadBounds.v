(* Head bounds for the terminal object, products, and core interfaces. *)
From CaTTExp.Kernel Require Import Operations.
From CaTTExp.Facts Require Import DiskProjectionSubstitution OperationHeadBounds OperationHeadTraversal
  NamedHeadBounds PrimitiveBuilderHeadBounds PrimitiveArrowHeadBounds.

Lemma bounded_gen n P i :
  signature_head_bound P <= n -> term_head_bound (gen P i) <= n.
Proof. exact (fun bound => bound). Qed.

Lemma bounded_lift n P s i :
  signature_head_bound P <= n -> bounded_terms n s -> term_head_bound (lft P s i) <= n.
Proof.
  intros signature args. change (Nat.max (signature_head_bound P) (args_head_bound s) <= n).
  apply Nat.max_lub_iff. split; [exact signature|now apply list_head_bound_iff].
Qed.

Local Lemma bounded_discard_template left :
  term_head_bound (discard left (var 0) (var 1)) <= 1.
Proof. destruct left; apply (Nat.le_refl 1). Qed.

Lemma bounded_discard n left A B :
  1 <= n -> term_head_bound A <= n -> term_head_bound B <= n ->
  term_head_bound (discard left A B) <= n.
Proof.
  intros primitive A_bound B_bound.
  pose proof (DiskProjectionSubstitution.discard_substitution (at_ [A; B]) left (var 0) (var 1)) as natural.
  change (sub (at_ [A; B]) (discard left (var 0) (var 1)) = discard left A B) in natural.
  rewrite <- natural. apply substitute_term_head_bound.
  - intro i. apply argument_at_head_bound, list_head_bound_iff. now repeat constructor.
  - exact (Nat.le_trans _ _ _ (bounded_discard_template left) primitive).
Qed.

Lemma bounded_projection1 n A B :
  1 <= n -> term_head_bound A <= n -> term_head_bound B <= n ->
  term_head_bound (proj1 A B) <= n.
Proof. apply bounded_discard. Qed.

Lemma bounded_projection2 n A B :
  1 <= n -> term_head_bound A <= n -> term_head_bound B <= n ->
  term_head_bound (proj2 A B) <= n.
Proof. unfold proj2. intros. now apply bounded_discard. Qed.

Lemma bounded_to_bang n X f :
  term_head_bound X <= n -> term_head_bound f <= n ->
  term_head_bound (to_bang X f) <= n.
Proof.
  intros X_bound f_bound. unfold to_bang.
  change (Nat.max (Nat.max (signature_head_bound top_sg) (args_head_bound [X]))
    (Nat.max (type_head_bound (eqT (maps [wk 1 X] top) (bang (wk 1 X)) (var 0)))
      (Nat.max (term_head_bound (reflT (maps [X] top) (bang X))) (args_head_bound [f]))) <= n).
  rewrite !Nat.max_lub_iff. repeat split.
  - apply Nat.le_0_l.
  - apply list_head_bound_iff. now constructor.
  - apply bounded_eqT.
    + apply bounded_maps. split; [constructor; [now apply rename_term_head_bound|constructor]|apply bounded_top].
    + apply bounded_bang. now apply rename_term_head_bound.
    + apply bounded_var.
  - apply bounded_reflT; [|now apply bounded_bang].
    apply bounded_maps. split; [now constructor|apply bounded_top].
  - apply list_head_bound_iff. now constructor.
Qed.

Lemma bounded_top_eq n X f g :
  bounded_terms n [X; f; g] -> term_head_bound (top_eq X f g) <= n.
Proof.
  intros heads. unfold bounded_terms in heads. rewrite !Forall_cons_iff in heads.
  destruct heads as (X_bound & f_bound & g_bound & _).
  unfold top_eq. apply bounded_glue.
  - apply bounded_set_gap, bounded_view, bounded_maps.
    split; [now constructor|apply bounded_top].
  - constructor; [now apply bounded_bang|now repeat constructor].
  - cbn [map snd]. constructor; [now apply bounded_to_bang|].
    constructor; [now apply bounded_to_bang|constructor].
Qed.

Lemma bounded_pairing n A B W a b :
  bounded_terms n [A; B; W; a; b] -> term_head_bound (pairing A B W a b) <= n.
Proof.
  intros heads. unfold bounded_terms in heads. rewrite !Forall_cons_iff in heads.
  destruct heads as (A_bound & B_bound & W_bound & a_bound & b_bound & _).
  unfold pairing. apply bounded_lift; [now apply bounded_times_sg|].
  set (f := thenm W A top a (bang A)). set (g := thenm W B top b (bang B)).
  assert (H : bounded_hom n (set_gap 1 (view (maps [W] top)))).
  { apply bounded_set_gap, bounded_view, bounded_maps. split; [now constructor|apply bounded_top]. }
  assert (f_bound : term_head_bound f <= n).
  { unfold f. apply bounded_thenm. repeat constructor; auto using bounded_top, bounded_bang. }
  assert (g_bound : term_head_bound g <= n).
  { unfold g. apply bounded_thenm. repeat constructor; auto using bounded_top, bounded_bang. }
  constructor; [|now repeat constructor].
  apply bounded_arrow_in; auto. apply bounded_top_eq. now repeat constructor.
Qed.

Lemma bounded_can n A B :
  1 <= n -> term_head_bound A <= n -> term_head_bound B <= n ->
  term_head_bound (can A B) <= n.
Proof.
  intros primitive A_bound B_bound. unfold can.
  apply bounded_pairing.
  repeat constructor; try assumption.
  - now apply bounded_gen, bounded_tensor_sg.
  - apply bounded_lift; [now apply bounded_tensor_sg|].
    constructor; [now apply bounded_projection1|now constructor].
  - apply bounded_lift; [now apply bounded_tensor_sg|].
    constructor; [now apply bounded_projection2|now constructor].
Qed.

Local Lemma bounded_core_entries n X XI T m can_map :
  term_head_bound X <= n -> term_head_bound XI <= n -> term_head_bound T <= n ->
  term_head_bound I_ <= n -> term_head_bound m <= n -> term_head_bound can_map <= n ->
  bounded_entries n
    [carrier; op_ (maps [X] (var 0)); op_ (maps [XI] T); op_ (maps [XI] T);
      op_ (eqT (maps [XI] XI) (thenm XI T XI (var 3) can_map) (id_ob XI));
      op_ (eqT (maps [X; I_] T)
        (term (postc (map_cel [X; I_] T m) T (thenm T XI T can_map (var 4)))) m)].
Proof.
  intros X_bound XI_bound T_bound I_bound m_bound can_bound.
  constructor; [apply Nat.le_0_l|].
  constructor; [apply bounded_maps; split; [now constructor|apply bounded_var]|].
  do 2 (constructor; [apply bounded_maps; now split; [constructor|]|]).
  constructor.
  - apply bounded_eqT.
    + apply bounded_maps. now split; [constructor|].
    + apply bounded_thenm. repeat constructor; auto using bounded_var.
    + now apply bounded_id_ob.
  - constructor; [|constructor]. apply bounded_eqT.
    + apply bounded_maps. now split; [repeat constructor|].
    + apply bounded_postc_binary_term. repeat constructor; try assumption;
        try (apply bounded_thenm; repeat constructor; auto using bounded_var).
    + exact m_bound.
Qed.

Lemma bounded_core_sg n Y :
  1 <= n -> term_head_bound Y <= n -> signature_head_bound (core_sg Y) <= n.
Proof.
  intros primitive Y_bound.
  pose (X := var 1).
  assert (X_bound : term_head_bound X <= n) by apply bounded_var.
  assert (I_bound : term_head_bound I_ <= n) by apply Nat.le_0_l.
  pose proof (bounded_times n X I_ X_bound I_bound) as XI_bound.
  pose proof (bounded_tensor_sg n X I_ X_bound I_bound) as tensor_bound.
  pose proof (bounded_can n X I_ primitive X_bound I_bound) as can_bound.
  pose proof (bounded_core_entries n X (times X I_) (tensor X I_) (gen (tensor_sg X I_) 1) (can X I_)
    X_bound XI_bound tensor_bound I_bound tensor_bound can_bound) as entries_bound.
  unfold core_sg. apply bounded_sig; [exact entries_bound|now constructor].
Qed.

Lemma bounded_core n Y :
  1 <= n -> term_head_bound Y <= n -> term_head_bound (core Y) <= n.
Proof.
  intros primitive Y_bound. unfold core.
  exact (bounded_gen n (core_sg Y) 0 (bounded_core_sg n Y primitive Y_bound)).
Qed.

Lemma bounded_incl n Y :
  1 <= n -> term_head_bound Y <= n -> term_head_bound (incl Y) <= n.
Proof.
  intros primitive Y_bound. unfold incl.
  exact (bounded_gen n (core_sg Y) 1 (bounded_core_sg n Y primitive Y_bound)).
Qed.

Lemma bounded_core_map n X Y f :
  1 <= n -> bounded_terms n [X; Y; f] -> term_head_bound (core_map X Y f) <= n.
Proof.
  intros primitive heads. unfold bounded_terms in heads.
  rewrite !Forall_cons_iff in heads.
  destruct heads as (X_bound & Y_bound & f_bound & _).
  assert (P_bound : signature_head_bound (core_sg X) <= n) by now apply bounded_core_sg.
  assert (generator_bound : forall i, term_head_bound (gen (core_sg X) i) <= n)
    by (intro i; exact (bounded_gen n (core_sg X) i P_bound)).
  unfold core_map. apply bounded_lift; [now apply bounded_core_sg|].
  do 4 (constructor; [apply generator_bound|]).
  constructor; [|constructor; [apply generator_bound|constructor]].
  apply bounded_thenm. constructor; [apply generator_bound|].
  constructor; [exact X_bound|]. constructor; [exact Y_bound|].
  constructor; [apply generator_bound|]. constructor; [exact f_bound|constructor].
Qed.
