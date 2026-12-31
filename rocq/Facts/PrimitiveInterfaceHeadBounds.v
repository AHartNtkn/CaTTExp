(* The symbols' templates use only the primitive operation identifiers. *)
From CaTTExp.Kernel Require Import Operations.
From CaTTExp.Facts Require Import OperationHeadBounds OperationHeadTraversal UnfoldingSymbolAction
  NamedHeadBounds PrimitiveBuilderHeadBounds PrimitiveMapHeadBounds PrimitiveCoreHeadBounds
  ImagePrimitiveHeadBounds FillPrimitiveHeadBounds.

Local Lemma bounded_symbol_of n D result first second :
  first < n -> bounded_types n D ->
  (forall c, term_head_bound c <= n ->
    type_head_bound (fst (result c)) <= n /\ type_head_bound (snd (result c)) <= n) ->
  interface_head_bound (fst (symbol_of D result first second)) (snd (symbol_of D result first second)) <= n.
Proof.
  intros symbol_bound arity results.
  assert (self : term_head_bound (op first (rev (vs 0 (length D)))) <= n).
  { change (Nat.max (S first) (args_head_bound (rev (vs 0 (length D)))) <= n).
    apply Nat.max_lub_iff. split; [exact symbol_bound|].
    apply list_head_bound_iff, Forall_rev, bounded_vs. }
  unfold symbol_of, interface_head_bound. cbn [fst snd]. apply Nat.max_lub_iff.
  split; [now apply list_head_bound_iff, bounded_tel_ctx|].
  apply rename_type_head_bound.
  destruct (results _ self) as [left right]. now destruct second.
Qed.

Local Lemma bounded_product_zero n c :
  term_head_bound c <= n ->
  type_head_bound (fst (prod0 c)) <= n /\ type_head_bound (snd (prod0 c)) <= n.
Proof.
  intro c_bound. unfold prod0. cbn [fst snd]. split.
  - apply bounded_Inv1; [apply Nat.le_0_l|apply bounded_top].
  - apply bounded_Inv2; [apply Nat.le_0_l|apply bounded_top|apply bounded_bang, Nat.le_0_l|exact c_bound].
Qed.

(* Reflect the bound of the fixed square template before substitution. *)
Local Lemma bounded_mix_sg n A B :
  term_head_bound A <= n -> term_head_bound B <= n -> signature_head_bound (mix_sg A B) <= n.
Proof.
  intros A_bound B_bound. unfold mix_sg. cbv zeta.
  apply bounded_sig; [|now repeat constructor].
  match goal with |- bounded_entries n ?template =>
    assert (zero : list_head_bound entry_head_bound template <= 0)
      by (apply Nat.leb_le; vm_compute; reflexivity);
    apply list_head_bound_iff; exact (Nat.le_trans _ _ _ zero (Nat.le_0_l n))
  end.
Qed.

Local Lemma bounded_product_two n A B c :
  1 <= n -> bounded_terms n [A; B; c] ->
  type_head_bound (fst (prod1 A B c)) <= n /\ type_head_bound (snd (prod1 A B c)) <= n.
Proof.
  intros primitive actual. unfold bounded_terms in actual.
  rewrite !Forall_cons_iff in actual. destruct actual as (A_bound & B_bound & c_bound & _).
  set (M := mix_sg A B).
  set (T := tensor_sg A B).
  set (AB := times A B).
  assert (M_bound : signature_head_bound M <= n) by now apply bounded_mix_sg.
  assert (T_bound : signature_head_bound T <= n) by now apply bounded_tensor_sg.
  assert (AB_bound : term_head_bound AB <= n) by now apply bounded_times.
  pose proof (bounded_gen n M 0 M_bound) as P_bound.
  pose proof (bounded_gen n M 1 M_bound) as m_bound.
  pose proof (bounded_gen n T 0 T_bound) as tensor_bound.
  pose proof (bounded_gen n T 1 T_bound) as t_bound.
  assert (cong : term_head_bound (cong_T star (gen M 0) AB c) <= n)
    by exact (bounded_cong_T n star (gen M 0) AB c (Nat.le_0_l n) P_bound AB_bound c_bound).
  assert (can_bound : term_head_bound (can A B) <= n) by now apply bounded_can.
  unfold prod1. cbn [fst snd]. fold M T AB.
  split.
  - exact (bounded_Inv1 n (gen M 0) AB P_bound AB_bound).
  - apply bounded_eqT.
    + apply bounded_maps. split; [now repeat constructor|exact AB_bound].
    + apply (bounded_postc_binary_term n A B (gen M 0) AB (gen M 1) (cong_T star (gen M 0) AB c)).
      constructor; [exact A_bound|]. constructor; [exact B_bound|].
      constructor; [exact P_bound|]. constructor; [exact AB_bound|].
      constructor; [exact m_bound|]. constructor; [exact cong|constructor].
    + apply (bounded_postc_binary_term n A B (gen T 0) AB (gen T 1) (can A B)).
      constructor; [exact A_bound|]. constructor; [exact B_bound|].
      constructor; [exact tensor_bound|]. constructor; [exact AB_bound|].
      constructor; [exact t_bound|]. constructor; [exact can_bound|constructor].
Qed.

Local Lemma bounded_image_interface n G L g :
  1 <= n -> bounded_terms n [G; L; g] ->
  bounded_types n [star; star; maps [G] (core L);
    Inv1 G (pull G G (core L) g g);
    Inv2 G (pull G G (core L) g g) (diagonal G (core L) g) (var 3)].
Proof.
  intros primitive heads. unfold bounded_terms in heads. rewrite !Forall_cons_iff in heads.
  destruct heads as (G_bound & L_bound & g_bound & _).
  assert (core_bound : term_head_bound (core L) <= n) by now apply bounded_core.
  assert (pull_bound : term_head_bound (pull G G (core L) g g) <= n)
    by (apply bounded_pull; now repeat constructor).
  constructor; [apply Nat.le_0_l|]. constructor; [apply Nat.le_0_l|].
  constructor; [apply bounded_maps; split; [now constructor|exact core_bound]|].
  constructor; [now apply bounded_Inv1|].
  assert (diagonal_bound : term_head_bound (diagonal G (core L) g) <= n).
  { apply bounded_diagonal. constructor; [exact G_bound|].
    constructor; [exact core_bound|]. constructor; [exact g_bound|constructor]. }
  constructor; [|constructor].
  exact (bounded_Inv2 n G (pull G G (core L) g g)
    (diagonal G (core L) g) (var 3) G_bound pull_bound diagonal_bound (bounded_var n 3)).
Qed.

Local Lemma bounded_fill_interface n X Y f :
  1 <= n -> bounded_terms n [X; Y; f] ->
  let '(im, Li, m) := fill_premise X Y f in
  bounded_types n [star; star; maps [X] Y; Inv1 im Li; Inv2 im Li m (var 3)].
Proof.
  intros primitive heads.
  pose proof (bounded_fill_premise n X Y f primitive heads) as filled.
  destruct (fill_premise X Y f) as [[im Li] m].
  cbn [fst snd] in filled. destruct filled as (im_bound & Li_bound & m_bound).
  unfold bounded_terms in heads. rewrite !Forall_cons_iff in heads.
  destruct heads as (X_bound & Y_bound & _). constructor; [apply Nat.le_0_l|].
  constructor; [apply Nat.le_0_l|].
  constructor; [apply bounded_maps; split; [now constructor|exact Y_bound]|].
  constructor; [exact (bounded_Inv1 n im Li im_bound Li_bound)|].
  constructor; [|constructor].
  exact (bounded_Inv2 n im Li m (var 3) im_bound Li_bound m_bound (bounded_var n 3)).
Qed.

Local Ltac bound_primitive_signature :=
  apply bounded_symbol_of; [unfold symbol_count; lia| |].

Local Definition fill_symbol second :=
  let '(im, Li, m) := fill_premise (var 0) (var 1) (var 2) in
  symbol_of [star; star; maps [var 0] (var 1); Inv1 im Li; Inv2 im Li m (var 3)]
    (fun c => (Inv1 (var 0) (var 1), Inv2 (var 0) (var 1) (var 2) c)) 6 second.

Local Lemma bounded_fill_symbol second :
  interface_head_bound (fst (fill_symbol second)) (snd (fill_symbol second)) <= symbol_count.
Proof.
  assert (primitive : 1 <= symbol_count) by (unfold symbol_count; lia).
  assert (args : bounded_terms symbol_count [var 0; var 1; var 2]).
  { do 3 (constructor; [apply bounded_var|]). constructor. }
  pose proof (bounded_fill_interface symbol_count (var 0) (var 1) (var 2) primitive args) as arity.
  unfold fill_symbol.
  destruct (fill_premise (var 0) (var 1) (var 2)) as [[im Li] m].
  bound_primitive_signature; [exact arity|].
  intros c c_bound.
  split; [apply bounded_Inv1|apply bounded_Inv2]; auto using bounded_var.
Qed.

Theorem primitive_interfaces_bounded : primitive_interface_head_bound.
Proof.
  intros [|[|[|[|[|[|[|[|i]]]]]]]] valid.
  all: try (unfold symbol_count in valid; lia).
  - bound_primitive_signature; [constructor|now apply bounded_product_zero].
  - bound_primitive_signature; [constructor|now apply bounded_product_zero].
  - bound_primitive_signature; [exact (bounded_stars symbol_count 2)|].
    intros c c_bound. apply bounded_product_two; [unfold symbol_count; lia|].
    do 2 (constructor; [apply bounded_var|]). constructor; [exact c_bound|constructor].
  - bound_primitive_signature; [exact (bounded_stars symbol_count 2)|].
    intros c c_bound. apply bounded_product_two; [unfold symbol_count; lia|].
    do 2 (constructor; [apply bounded_var|]). constructor; [exact c_bound|constructor].
  - bound_primitive_signature.
    + apply bounded_image_interface; [unfold symbol_count; lia|]. do 3 (constructor; [apply bounded_var|]). constructor.
    + intros c c_bound.
      pose proof (bounded_image_types symbol_count (var 0) (var 1) (var 2) c) as bounded.
      unfold img_type in bounded.
      cbn [fst snd] in bounded |- *.
      unfold image_symbol_inverse, image_symbol_inverse_comparison, image_symbol_signature.
      apply bounded; [unfold symbol_count; lia|].
      do 3 (constructor; [apply bounded_var|]). constructor; [exact c_bound|constructor].
  - bound_primitive_signature.
    + apply bounded_image_interface; [unfold symbol_count; lia|]. do 3 (constructor; [apply bounded_var|]). constructor.
    + intros c c_bound.
      pose proof (bounded_image_types symbol_count (var 0) (var 1) (var 2) c) as bounded.
      unfold img_type in bounded.
      cbn [fst snd] in bounded |- *.
      unfold image_symbol_inverse, image_symbol_inverse_comparison, image_symbol_signature.
      apply bounded; [unfold symbol_count; lia|].
      do 3 (constructor; [apply bounded_var|]). constructor; [exact c_bound|constructor].
  - exact (bounded_fill_symbol false).
  - exact (bounded_fill_symbol true).
Qed.

(* Checking a primitive's arguments forms its arity. The result type is only
   compared, so this strict bound is needed on the arity alone. *)
Local Lemma image_symbol_arity_uses_earlier_heads b :
  let G := var 1 in let Y := core (var 0) in let D := pull G G Y (var 2) (var 2) in
  context_head_bound (fst (symbol_of [star; star; maps [G] Y; Inv1 G D;
    Inv2 G D (diagonal G Y (var 2)) (var 3)] (img_type (var 0) G (var 2)) 4 b)) <= 1.
Proof.
  cbn zeta. unfold symbol_of. cbn [fst].
  apply list_head_bound_iff, bounded_tel_ctx, bounded_image_interface; [lia|].
  do 3 (constructor; [apply bounded_var|]); constructor.
Qed.

Local Lemma fill_symbol_arity_uses_earlier_heads b :
  context_head_bound (fst (fill_symbol b)) <= 1.
Proof.
  assert (args : bounded_terms 1 [var 0; var 1; var 2]).
  { do 3 (constructor; [apply bounded_var|]); constructor. }
  pose proof (bounded_fill_interface 1 (var 0) (var 1) (var 2) (Nat.le_refl 1) args) as arity.
  unfold fill_symbol.
  destruct (fill_premise (var 0) (var 1) (var 2)) as [[im Li] m].
  unfold symbol_of. cbn [fst].
  apply list_head_bound_iff, bounded_tel_ctx. exact arity.
Qed.

Theorem primitive_arity_heads_earlier i :
  i < symbol_count -> context_head_bound (fst (kernel_symbol i)) <= i.
Proof.
  intros valid. destruct i as [|[|[|[|[|[|[|[|i]]]]]]]].
  - exact (Nat.le_0_l 0).
  - exact (Nat.le_0_l 1).
  - exact (Nat.le_0_l 2).
  - exact (Nat.le_0_l 3).
  - exact (Nat.le_trans _ 1 4 (image_symbol_arity_uses_earlier_heads false) ltac:(lia)).
  - exact (Nat.le_trans _ 1 5 (image_symbol_arity_uses_earlier_heads true) ltac:(lia)).
  - exact (Nat.le_trans _ 1 6 (fill_symbol_arity_uses_earlier_heads false) ltac:(lia)).
  - exact (Nat.le_trans _ 1 7 (fill_symbol_arity_uses_earlier_heads true) ltac:(lia)).
  - unfold symbol_count in valid; lia.
Qed.
