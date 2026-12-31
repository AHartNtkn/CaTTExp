(* The total objects of [itself N F] and [pulled N (id_ob N) N F]. *)
From Stdlib Require Import Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DisplayValueParameters Presupposition ProductProjectionTyping
  PullbackFormation ResultTypeFormation SelfPullCellComparison SelfPullFormation SelfPullProjectionCoherences
  SignatureProjectionTyping SignatureScope StructuredValueProjectionTyping TermFormation.
Import ListNotations.

Definition identity_pullback_forward_over E N p : tm :=
  cone_beta (pull_sg E N N p (id_ob N)) [swap_one E N p; p; id_ob E; E] 2.

Definition identity_pullback_backward_over E N p : tm :=
  let P := pull_sg E N N p (id_ob N) in
  strip (gen P 0) N (thenm (gen P 0) E N (gen P 1) p) (gen P 2) (gen P 3).

(* Both maps have projection comparisons. The triangles here are on total objects. *)
Record identity_pullback_comparison (Σ : list opaque) (Γ : list ty) (E N p : tm) : Prop := {
  identity_pullback_total_typed :
    derivable Σ (j_tm Γ (pull E N N p (id_ob N)) star);
  identity_pullback_projection_typed :
    let P := pull_sg E N N p (id_ob N) in
    derivable Σ (j_tm Γ (gen P 2) (mapT (gen P 0) N));
  identity_pullback_forward_typed :
    derivable Σ (j_tm Γ (self_m E N p) (mapT E (pull E N N p (id_ob N))));
  identity_pullback_backward_typed :
    let P := pull_sg E N N p (id_ob N) in
    derivable Σ (j_tm Γ (gen P 1) (mapT (gen P 0) E));
  identity_pullback_forward_over_typed :
    let P := pull_sg E N N p (id_ob N) in
    derivable Σ (j_tm Γ (identity_pullback_forward_over E N p)
      (eqm E N (thenm E (gen P 0) N (self_m E N p) (gen P 2)) p));
  identity_pullback_backward_over_typed :
    let P := pull_sg E N N p (id_ob N) in
    derivable Σ (j_tm Γ (identity_pullback_backward_over E N p)
      (eqm (gen P 0) N (thenm (gen P 0) E N (gen P 1) p) (gen P 2)));
  identity_pullback_section_typed :
    let P := pull_sg E N N p (id_ob N) in
    derivable Σ (j_tm Γ (cone_beta P [swap_one E N p; p; id_ob E; E] 1)
      (eqm E E (thenm E (gen P 0) E (self_m E N p) (gen P 1)) (id_ob E)));
  identity_pullback_retraction_typed :
    let P := pull_sg E N N p (id_ob N) in
    derivable Σ (j_tm Γ (self_pull_right_unit E N p)
      (eqm (gen P 0) (gen P 0) (thenm (gen P 0) E (gen P 0) (gen P 1) (self_m E N p))
        (id_ob (gen P 0))));
  identity_pullback_equivalence_typed :
    derivable Σ (j_tm Γ (fst (self_pull E N p)) (Inv1 E (pull E N N p (id_ob N))));
  identity_pullback_equivalence_map_typed :
    derivable Σ (j_tm Γ (snd (self_pull E N p))
      (Inv2 E (pull E N N p (id_ob N)) (self_m E N p) (fst (self_pull E N p))))
}.

Theorem identity_pullback_comparison_typed Σ Γ E N p :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ N star) ->
  derivable Σ (j_tm Γ p (mapT E N)) ->
  identity_pullback_comparison Σ Γ E N p.
Proof.
  intros registry total base projection.
  pose proof (object_identity_typed Σ Γ N base) as base_identity.
  pose proof (object_identity_typed Σ Γ E total) as total_identity.
  pose proof (swap_one_typed Σ Γ E N p total base projection) as swap.
  pose proof (pull_typed Σ Γ E N N p (id_ob N) registry total base base projection base_identity)
    as pullback.
  pose proof (pull_first_projection_typed Σ Γ E N N p (id_ob N)
    registry total base base projection base_identity) as backward.
  destruct (pull_second_projection_and_cell_typed Σ Γ E N N p (id_ob N)
    registry total base base projection base_identity) as [pull_projection square].
  pose proof (pull_projection_beta_typed Σ Γ E N N p (id_ob N)
    E (id_ob E) p (swap_one E N p) false registry total base base projection
    base_identity total total_identity projection swap) as forward_over.
  pose proof (self_pull_typed Σ Γ E N p registry total base projection)
    as [equivalence equivalence_map].
  constructor; try assumption.
  - now apply self_m_typed.
  - unfold identity_pullback_backward_over.
    apply strip_typed; try assumption.
    now apply thenm_typed.
  - now apply self_m_left_inverse_typed.
  - now apply self_pull_right_unit_typed.
Qed.

Lemma checked_family_projection_typed Σ Γ :
  definitions_ok Σ -> forall N F,
  family_shape N F ->
  derivable Σ (j_tm Γ (fam_total F) star) ->
  Forall (derivable Σ) (families_ok Γ (family_data N F)) ->
  derivable Σ (j_tm Γ N star) /\
  derivable Σ (j_tm Γ (fam_map F) (mapT (fam_total F) N)).
Proof.
  intro registry. fix readback 2. intros N [v s G|[S f M F|M F|Z P]] shape total parts.
  - change (Forall (derivable Σ) (families_ok Γ [Fibration N v s G])) in parts.
    unfold families_ok in parts. cbn [flat_map data variance its_side base] in parts.
    rewrite app_nil_r, Forall_map, Forall_forall in parts.
    pose proof (parts 1 ltac:(apply in_seq; unfold fib_size; lia)) as projection.
    change (derivable Σ (j_tm Γ (part_of G 1) (mapT (part_of G 0) N))) in projection.
    split; [|exact projection].
    pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry projection)) as formed.
    exact (Forall_inv (displayed_map_objects_typed Σ Γ (mapT (part_of G 0) N) I formed)).
  - destruct shape as [child_shape ->].
    change (derivable Σ (j_tm Γ (pull (fam_total F) S M (fam_map F) f) star)) in total.
    destruct (pull_parameters_readback _ _ _ _ _ _ _ registry total)
      as (child_total & source & _ & along).
    destruct (readback M F child_shape child_total parts) as [base projection].
    split; [exact source|].
    exact (Logic.proj1 (pull_second_projection_and_cell_typed Σ Γ (fam_total F) S M
      (fam_map F) f registry child_total source base projection along)).
  - destruct shape as [child_shape ->].
    exact (readback M F child_shape total parts).
  - destruct shape as [core_shape ->].
    exact (structured_value_projection_typed Σ Γ Z P registry core_shape total).
Qed.

Theorem itself_identity_pullback_typed Σ Γ N F :
  definitions_ok Σ ->
  family_shape N F ->
  derivable Σ (j_tm Γ (val_total (itself N F)) star) ->
  Forall (derivable Σ) (families_ok Γ (family_data N F)) ->
  let w := itself N F in
  let w' := pulled N (id_ob N) N F in
  val_source w' = val_source w /\
  value_sign w' = value_sign w /\
  derivable Σ (j_tm Γ (val_map w') (mapT (val_total w') (val_source w'))) /\
  identity_pullback_comparison Σ Γ (val_total w) (val_source w) (val_map w).
Proof.
  intros registry shape total parts w w'.
  destruct (checked_family_projection_typed Σ Γ registry N F shape total parts) as [base projection].
  pose proof (identity_pullback_comparison_typed Σ Γ (val_total w) N (val_map w)
    registry total base projection) as comparison.
  split; [reflexivity|]. split; [reflexivity|]. split; [|exact comparison].
  exact (identity_pullback_projection_typed _ _ _ _ _ comparison).
Qed.

Theorem itself_identity_pullback_placed vis hid bz N F :
  star_term vis hid bz (itself N F) ->
  star_term vis hid bz (pulled N (id_ob N) N F).
Proof.
  intro placed. inversion placed; subst. now constructor.
Qed.
