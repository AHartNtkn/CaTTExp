(* The displayed data in bounded cones and their computed comparison cells. *)
From CaTTExp.Kernel Require Import Cones.
From CaTTExp.Facts Require Import OperationHeadBounds OperationHeadTraversal NamedHeadBounds
  PrimitiveBuilderHeadBounds PrimitiveCoreHeadBounds ValueHeadBuilders MorphismAtomHeadBounds MorphismBuilderHeadBounds.

Local Lemma bounded_no_self n : bounded_identity_pull n no_self.
Proof. intros. split; apply bounded_var. Qed.

Lemma bounded_unit_l n X Z f :
  bounded_terms n [X; Z; f] -> term_head_bound (unit_l X Z f) <= n.
Proof.
  intro args. unfold unit_l. apply bounded_gencoh.
  - repeat constructor; apply Nat.le_0_l.
  - apply Nat.le_0_l.
  - exact args.
Qed.

Local Lemma bounded_atom_of n A r : type_head_bound A <= n -> bounded_atom n (atom_of A r).
Proof.
  intro type. split; [exact type|].
  cbn [atom_of sources]. apply Forall_map, Forall_forall.
  intros [t r'] inside. apply in_combine_l in inside.
  pose proof (Logic.proj1 (bounded_view n A type)) as ins.
  unfold bounded_terms in ins. rewrite Forall_forall in ins. exact (ins t inside).
Qed.

Lemma bounded_cone_ones n es σ :
  source_map_head_bounds -> bounded_entries n es -> bounded_terms n σ ->
  bounded_terms n (cone_ones es σ).
Proof.
  intro sources_bounded. revert σ. induction es as [|e es IH]; intros [|x σ] entries args.
  - constructor.
  - constructor.
  - now destruct e; constructor.
  - destruct e; cbn [cone_ones];
      try solve [constructor; [apply bounded_id_ob; exact (Forall_inv args)|constructor]].
    pose proof (Forall_inv_tail entries) as earlier.
    pose proof (Forall_inv_tail args) as past.
    pose proof (IH σ earlier past) as ones.
    constructor; [|exact ones].
    exact (bounded_one_at n no_self Last es (atom_of A r) σ (cone_ones es σ) x
      sources_bounded (bounded_no_self n) earlier (bounded_atom_of n A r (Forall_inv entries))
      past ones (Forall_inv args)).

Qed.

Local Lemma bounded_nth_entry n es i :
  bounded_entries n es -> entry_head_bound (nth i es carrier) <= n.
Proof.
  intro entries. destruct (Nat.lt_ge_cases i (length es)) as [within|outside].
  - unfold bounded_entries in entries. rewrite Forall_forall in entries.
    apply entries. now apply nth_In.
  - rewrite nth_overflow by exact outside. apply Nat.le_0_l.
Qed.

Local Lemma bounded_last_term n s : bounded_terms n s -> term_head_bound (last s (var 0)) <= n.
Proof.
  induction s as [|t s IH]; intro args; [apply bounded_var|].
  destruct s as [|u s]; [exact (Forall_inv args)|].
  exact (IH (Forall_inv_tail args)).
Qed.

Local Definition bounded_cone_part n D :=
  (forall e, bounded_terms n e -> term_head_bound (carried_ D e) <= n) /\
  (forall e, bounded_terms n e -> term_head_bound (drop_ D e) <= n) /\
  term_head_bound (drop_val D) <= n /\ term_head_bound (drop_one D) <= n /\
  term_head_bound (carried_one D) <= n /\ bounded_hom n (type_ D).

Local Lemma bounded_cone_motive n P s :
  signature_head_bound P <= n -> bounded_terms n s ->
  motive_head_bound (ordinary_motive (eMor P s)) <= n.
Proof.
  intros signature args.
  change (Nat.max (signature_head_bound P) (args_head_bound s) <= n).
  apply Nat.max_lub_iff. split; [exact signature|now apply list_head_bound_iff].
Qed.

Local Lemma bounded_part_at n P σ i :
  source_map_head_bounds -> signature_head_bound P <= n -> bounded_terms n σ ->
  bounded_cone_part n (part_at P σ i).
Proof.
  intros sources_bounded P_bound σ_bound. unfold part_at. cbv zeta.
  set (k := length (entries P) - i).
  set (es := skipn k (entries P)). set (s := skipn k σ).
  assert (entries_bound : bounded_entries n (entries P)) by (destruct P; now apply list_head_bound_iff).
  pose proof (bounded_nth_entry n (entries P) (k - 1) entries_bound) as entry.
  destruct (nth (k - 1) (entries P) carrier);
    try solve [unfold bounded_cone_part; cbn [carried_ drop_ drop_val drop_one carried_one type_];
      do 5 (split; [intros; apply bounded_var|]); split; [constructor|]; split; [apply bounded_var|constructor]].
  set (a := atom_of A r). set (x := nth (k - 1) σ (var 0)). set (W := last σ (var 0)).
  set (Z := output (view (sub_ty (at_ s) A))).
  set (ones := cone_ones es s). set (H := last_gap (view (sub_ty (at_ s) A))).
  set (K := total entry_size es + total mor_size es).
  assert (es_bound : bounded_entries n es) by now apply bounded_skip_entries.
  assert (s_bound : bounded_terms n s) by now apply bounded_skip_terms.
  assert (a_bound : bounded_atom n a) by exact (bounded_atom_of n A r entry).
  assert (x_bound : term_head_bound x <= n) by now apply bounded_nth_term.
  assert (W_bound : term_head_bound W <= n) by now apply bounded_last_term.
  assert (ones_bound : bounded_terms n ones) by now apply bounded_cone_ones.
  assert (A_bound : type_head_bound (sub_ty (at_ s) A) <= n).
  { apply substitute_type_head_bound; [|exact entry].
    intro j. apply argument_at_head_bound, list_head_bound_iff, s_bound. }
  pose proof (bounded_view n _ A_bound) as shape.
  assert (Z_bound : term_head_bound Z <= n) by exact (Logic.proj1 (Logic.proj2 shape)).
  assert (H_bound : bounded_hom n H).
  { unfold H, last_gap. destruct (faces (view (sub_ty (at_ s) A))); [now apply bounded_set_gap|exact shape]. }
  set (C := gen_C no_self Last es a s ones). set (pt := point_of no_self Last es a s ones x).
  assert (C_bound : type_head_bound C <= n) by (apply bounded_gen_C; try assumption; apply bounded_no_self).
  assert (pt_bound : term_head_bound pt <= n) by (apply bounded_point_of; try assumption; apply bounded_no_self).
  set (E := ordinary_motive (eMor (Sg Last es) s)).
  assert (E_bound : motive_head_bound E <= n).
  { apply bounded_cone_motive; [now apply list_head_bound_iff|exact s_bound]. }
  set (q := con E C pt).
  assert (q_bound : forall e, bounded_terms n e -> term_head_bound (q e) <= n)
    by (intro e; unfold q; now apply bounded_construction).
  set (gen_carried := con (ordinary_motive (eMor (wk_sg K (Sg Last es)) (map (wk K) s)))
    (ren_ty (wk_in K K) C) (wk K pt) (vs 0 K)).
  assert (carried_bound : term_head_bound gen_carried <= n).
  { unfold gen_carried. apply bounded_construction.
    - apply bounded_cone_motive.
      + apply bounded_weakened_signature. now apply list_head_bound_iff.
      + now apply bounded_weakened_terms.
    - now apply rename_type_head_bound.
    - unfold wk. now apply rename_term_head_bound.
    - apply bounded_vs. }
  set (dC := eqT (maps [wk K W] (wk K Z)) gen_carried (wk K x)).
  assert (dC_bound : type_head_bound dC <= n).
  { unfold dC. apply bounded_eqT; [apply bounded_maps; split|exact carried_bound|].
    - constructor; [unfold wk; now apply rename_term_head_bound|constructor].
    - unfold wk. now apply rename_term_head_bound.
    - unfold wk. now apply rename_term_head_bound. }
  set (dp := glue H [q (ones ++ s); pt; x] [(0, 1, conb E C pt); (1, 2, unit_l W Z x)] 0 2).
  assert (dp_bound : term_head_bound dp <= n).
  { unfold dp. apply bounded_glue; [exact H_bound| |].
    - constructor; [apply q_bound; now apply Forall_app|].
      constructor; [exact pt_bound|]. constructor; [exact x_bound|constructor].
    - cbn [map snd]. constructor; [now apply bounded_beta_constructor|].
      constructor; [|constructor]. apply bounded_unit_l.
      constructor; [exact W_bound|]. constructor; [exact Z_bound|]. constructor; [exact x_bound|constructor]. }
  unfold bounded_cone_part. cbn [carried_ drop_ drop_val drop_one carried_one type_].
  split; [exact q_bound|]. split; [intros; now apply bounded_construction|].
  split; [exact dp_bound|]. split; [now apply bounded_beta_constructor|].
  split; [now apply bounded_beta_constructor|exact H_bound].
Qed.

Lemma bounded_cone_beta n P σ i :
  source_map_head_bounds -> signature_head_bound P <= n -> bounded_terms n σ ->
  term_head_bound (cone_beta P σ i) <= n.
Proof.
  intros sources_bounded P_bound σ_bound. unfold cone_beta. cbv zeta.
  destruct (bounded_part_at n P σ i sources_bounded P_bound σ_bound) as (carried & drop & _ & _ & _ & shape).
  assert (e_bound : bounded_terms n (map (lft P σ) (rev (seq 0 i)) ++ map (gen P) (rev (seq 0 i)))).
  { apply Forall_app. split; apply Forall_map, Forall_forall; intros j _.
    - exact (bounded_lift n P σ j P_bound σ_bound).
    - exact (bounded_gen n P j P_bound). }
  apply bounded_glue; [exact shape| |].
  - constructor; [now apply carried|]. constructor.
    + apply bounded_thenm. constructor; [now apply bounded_last_term|].
      constructor; [exact (bounded_gen n P 0 P_bound)|].
      constructor; [exact (Logic.proj1 (Logic.proj2 shape))|].
      constructor; [exact (bounded_lift n P σ 0 P_bound σ_bound)|].
      constructor; [exact (bounded_gen n P i P_bound)|constructor].
    + constructor; [now apply bounded_nth_term|constructor].
  - cbn [map snd]. constructor; [exact (bounded_lift n P σ i P_bound σ_bound)|].
    constructor; [now apply drop|constructor].
Qed.

Lemma bounded_cong n H F flip T u y c :
  bounded_hom n H -> term_head_bound F <= n -> type_head_bound T <= n ->
  bounded_terms n [u; y; c] -> term_head_bound (cong H F flip T u y c) <= n.
Proof.
  intros shape F_bound T_bound args.
  pose proof (Forall_inv (Forall_inv_tail args)) as y_bound.
  pose proof (Forall_inv_tail (Forall_inv_tail args)) as rest.
  pose proof (Forall_inv args) as u_bound. pose proof (Forall_inv rest) as c_bound.
  unfold cong. cbv zeta.
  assert (Fu_bound : term_head_bound (sub (at_ [u]) F) <= n).
  { apply substitute_term_head_bound; [|exact F_bound].
    intro j. apply argument_at_head_bound, list_head_bound_iff. now constructor. }
  apply bounded_construction.
  - destruct flip;
      change (Nat.max (type_head_bound T) (term_head_bound u) <= n);
      now apply Nat.max_lub_iff.
  - apply bounded_eq.
    + apply bounded_view. unfold wk_ty. now apply rename_type_head_bound, bounded_ty_of.
    + unfold wk. now apply rename_term_head_bound.
    + now apply rename_term_head_bound.
  - now apply bounded_refl.
  - constructor; [exact c_bound|]. constructor; [exact y_bound|constructor].
Qed.
