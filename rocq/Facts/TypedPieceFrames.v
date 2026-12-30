(* Two higher cells over one displayed directed type have the same
   lower rows once the type's endpoints have a common frame. *)
From Stdlib Require Import Lists.List Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import Nu PlanarPieces.
From CaTTExp.Facts Require Import AssignedCoherenceArguments ChainCorrespondence CoherenceDomain GeneratorGapUniqueness KernelPieces
  PieceFillers PlanarMapValues PlanarMapSubstitution Presupposition RenamingInduction ResultTypeFormation TypedArgumentCertificates TypedAssignedValues TypedValueUniqueness TypedPieceFillers ValueImageSubstitution.
Import ListNotations.

Lemma piece_fillers_share_lower_rows D T (typed : planar D T) g bound k
    (left right : piece_cells D T typed g bound k)
    (x y : piece_cells D T typed g bound (S k)) :
  piece_cell_filler D T typed g bound k left right x ->
  piece_cell_filler D T typed g bound k left right y ->
  fst x = fst y /\
  parallel_below (piece_complex D T typed g) (S k) (proj1_sig (snd x)) (proj1_sig (snd y)).
Proof.
  intros (comp_x & _ & source_x & target_x) (comp_y & _ & source_y & target_y).
  split; [congruence|].
  intros i side test lower.
  assert (face_row : forall (w : piece_cells D T typed g bound (S k)),
    row (piece_complex D T typed g) (proj1_sig (snd w)) i side test =
    row (piece_complex D T typed g)
      (proj1_sig (nu_face (piece_complex D T typed g) (S k) k side (snd w))) i side test).
  { intro w. unfold row. cbn [nu_face proj1_sig].
    destruct (Nat.lt_ge_cases i k) as [before|at_top].
    - now rewrite face_below by exact before.
    - assert (i = k) by lia. subst i. now rewrite face_at. }
  rewrite !face_row.
  destruct side; [rewrite target_x, target_y|rewrite source_x, source_y]; reflexivity.
Qed.

Section TypedPieceFrames.
Context (Σ : list opaque) (Γ : list ty) (T C : tree).
Local Abbreviation D := (tyat Γ).
Local Abbreviation names := (seq 0 (length Γ)).
Context (ambient : planar D T) (cut : connected_subtree C T).
Context (declared : Permutation (tree_vars T) names).
Context (g : nat) (bound : g <= length (tree_inputs C)).
Context (checked : definitions_ok Σ).

Local Abbreviation typed := (Logic.proj1 (connected_subtree_properties D T C cut) ambient).
Local Abbreviation K := (piece_complex D C typed g).
Local Abbreviation cells := (connected_piece_cells D T ambient C cut g bound).
Local Abbreviation top := (PieceFillers.kernel_top D T C ambient cut g bound).
Local Abbreviation base := (maps (map var (tree_inputs C)) (var (root C))).
Local Definition inhabits t A := derivable Σ (j_tm Γ t A) /\ operation_free t.

(* The degree-zero step needs a separate component conservation theorem:
   distinct map points need not belong to the same component. *)
Lemma typed_map_point t :
  inhabits t base -> exists x : cells 0, value_of D names t (top 0 x).
Proof.
  intros [derivation free].
  assert (diagram : pasting D names) by now exists T.
  destruct (typed_operation_free_assigned_value Σ Γ t _ checked diagram derivation free)
    as (z & certificate & ins & out & same_inputs & same_output & map_z).
  apply PlanarMapSubstitution.map_var_names_injective in same_inputs. subst ins.
  injection same_output as <-.
  destruct (piece_point_chain_complete D T C ambient cut names declared (seq_NoDup _ _) g bound z map_z)
    as (x & same_z).
  exists x. change (value_of D names t (piece_point_chain D T C ambient cut g bound x)).
  rewrite same_z. now apply assigned_value_is_value.
Qed.

Local Lemma map_endpoints_agree l r :
  operation_free l -> operation_free r ->
  (exists t, inhabits t (cell To g base l r)) ->
  exists x y : cells 0,
    value_of D names l (top 0 x) /\ value_of D names r (top 0 y) /\ fst x = fst y.
Proof.
  intros free_l free_r (t & derivation & free_t).
  pose proof (Logic.proj2 (term_presupposition Σ Γ t _ checked derivation)) as formed.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ formed) as [typed_l typed_r].
  destruct (typed_map_point l (conj typed_l free_l)) as (x & value_l).
  destruct (typed_map_point r (conj typed_r free_r)) as (y & value_r).
  exists x, y. split; [exact value_l|]. split; [exact value_r|].
  assert (diagram : pasting D names) by now exists T.
  destruct (typed_operation_free_assigned_value Σ Γ t _ checked diagram derivation free_t)
    as (z & _ & ins & out & a & b & shape & raw_l & raw_r & top_z).
  cbn [view base_of] in shape. injection shape as ins_eq <-.
  apply PlanarMapSubstitution.map_var_names_injective in ins_eq. subst ins.
  apply (degree_zero_endpoint_components Γ T C ambient cut declared g bound x y z).
  eapply AssignedCoherenceArguments.image_cell_endpoints_permutation; [| |exact top_z].
  - exact (typed_operation_free_value_unique Σ Γ l base D names a (top 0 x)
      checked typed_l free_l raw_l value_l).
  - exact (typed_operation_free_value_unique Σ Γ r base D names b (top 0 y)
      checked typed_r free_r raw_r value_r).
Qed.

Inductive iterated_piece_type : ty -> Prop :=
| piece_map_type : iterated_piece_type base
| piece_directed_type B l r :
    iterated_piece_type B -> iterated_piece_type (cell To g B l r).

Fixpoint piece_lower_boundary B : cells (levels B) -> Prop :=
  match B as A return cells (levels A) -> Prop with
  | maps _ _ => fun _ => True
  | cell To h A a b => fun w =>
      h = g /\ exists x y : cells (levels A),
        value_of D names a (top _ x) /\ value_of D names b (top _ y) /\
        piece_lower_boundary A x /\ piece_lower_boundary A y /\
        piece_cell_filler D C typed g bound (levels A) x y w
  | _ => fun _ => False
  end.

Definition typed_piece_frame B l r :=
  exists x y : cells (levels B),
    value_of D names l (top (levels B) x) /\
    value_of D names r (top (levels B) y) /\
    piece_lower_boundary B x /\ piece_lower_boundary B y /\
    fst x = fst y /\
    parallel_below K (levels B) (proj1_sig (snd x)) (proj1_sig (snd y)) /\
    forall t, inhabits t (cell To g B l r) ->
      exists w : cells (S (levels B)),
        piece_cell_filler D C typed g bound (levels B) x y w /\
        assigned_value_of D names t (top (S (levels B)) w).

Local Lemma type_base B :
  iterated_piece_type B ->
  base_of (view B) = Some (map var (tree_inputs C), var (root C)).
Proof. now induction 1. Qed.

Local Lemma frame_from_endpoints B l r (x y : cells (levels B)) :
  iterated_piece_type B ->
  operation_free l -> operation_free r ->
  value_of D names l (top (levels B) x) ->
  value_of D names r (top (levels B) y) ->
  piece_lower_boundary B x -> piece_lower_boundary B y ->
  fst x = fst y ->
  parallel_below K (levels B) (proj1_sig (snd x)) (proj1_sig (snd y)) ->
  typed_piece_frame B l r.
Proof.
  intros shape free_l free_r value_l value_r lower_l lower_r component below.
  exists x, y. split; [exact value_l|]. split; [exact value_r|].
  split; [exact lower_l|]. split; [exact lower_r|].
  split; [exact component|]. split; [exact below|].
  intros t (derivation & free_t).
  destruct (typed_directed_piece_filler_with_lower_rows Σ Γ T C ambient cut declared g bound
    (levels B) B t l r x y eq_refl (type_base B shape) checked derivation
    free_t free_l free_r value_l value_r component below)
    as (z & w & value & filler & represented).
  exists w. split; [exact filler|].
  assert (top_chain : z = top _ w).
  { destruct filler as [comp _].
    eapply (ChainCorrespondence.related_chain_right_unique
      (fun b G => generator_realizes_piece D C typed g G (fst x) b)).
    - intros b P Q. apply generator_realization_unique_generator.
    - exact represented.
    - rewrite <- comp. eapply PieceFillers.kernel_top_spec.
      * exact declared.
      * apply seq_NoDup. }
  now rewrite <- top_chain.
Qed.

Theorem typed_piece_common_frame B :
  iterated_piece_type B ->
  forall l r, operation_free_ty (cell To g B l r) ->
    (exists t, inhabits t (cell To g B l r)) ->
    typed_piece_frame B l r.
Proof.
  induction 1 as [|B a b shape IH]; intros l r free [t [derivation free_t]].
  - inversion free as [| |? ? ? ? ? _ free_l free_r]; subst.
    destruct (map_endpoints_agree l r free_l free_r ltac:(exists t; now split))
      as (x & y & value_l & value_r & component).
    apply (frame_from_endpoints base l r x y);
      try assumption; try exact I; [constructor|intros i side test below; cbn [levels] in below; lia].
  - inversion free as [| |? ? ? ? ? lower free_l free_r]; subst.
    pose proof (Logic.proj2 (term_presupposition Σ Γ t _ checked derivation)) as formed.
    destruct (typed_cell_endpoints _ _ _ _ _ _ _ formed) as [type_l type_r].
    destruct (IH a b lower ltac:(exists l; now split)) as (x & y & value_x & value_y & lower_x & lower_y & _ & _ & frame).
    destruct (frame l (conj type_l free_l)) as (wl & fill_l & cert_l).
    destruct (frame r (conj type_r free_r)) as (wr & fill_r & cert_r).
    destruct (piece_fillers_share_lower_rows D C typed g bound _ x y wl wr fill_l fill_r)
      as (component & below).
    apply (frame_from_endpoints (cell To g B a b) l r wl wr);
      try assumption; try (now apply assigned_value_is_value).
    + now constructor.
    + split; [reflexivity|]. exists x, y. tauto.
    + split; [reflexivity|]. exists x, y. tauto.
Qed.
Local Lemma cell_base_and_gap B l r :
  derivable Σ (j_ty Γ (cell To g B l r)) ->
  derivable Σ (j_ty Γ B) /\ side_holds (s_gap To g B).
Proof.
  inversion 1 as [J premises rule derived]; subst.
  inversion rule; subst. split; [exact (Forall_inv derived)|].
  apply (derivable_side_holds Σ).
  exact (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail derived)))).
Qed.

Local Lemma iterated_piece_type_from_typing B :
  derivable Σ (j_ty Γ B) -> directed B ->
  base_of (view B) = Some (map var (tree_inputs C), var (root C)) ->
  (match B with cell _ h _ _ _ => h = g | _ => True end) ->
  iterated_piece_type B.
Proof.
  induction B as [|ins out|k h A IH l r]; intros formed shape base_shape gap.
  - discriminate.
  - cbn [view base_of] in base_shape. injection base_shape as -> ->.
    constructor.
  - destruct shape as [-> directed_A]. subst h. constructor.
    destruct (cell_base_and_gap A l r formed) as [below [_ gaps]].
    apply IH; [exact below|exact directed_A|exact base_shape|].
    destruct A; try exact I. now symmetry.
Qed.

Local Lemma gap_for_typed_piece B l r :
  derivable Σ (j_ty Γ (cell To g B l r)) ->
  base_of (view B) = Some (map var (tree_inputs C), var (root C)) ->
  iterated_piece_type B.
Proof.
  intros formed base_shape.
  destruct (cell_base_and_gap B l r formed) as [lower [directed_B gaps]].
  apply iterated_piece_type_from_typing; [exact lower|now apply directed_B|exact base_shape|].
  destruct B; try exact I. now symmetry.
Qed.

Theorem typed_directed_piece_common_frame B t l r :
  derivable Σ (j_tm Γ t (cell To g B l r)) -> operation_free t ->
  operation_free_ty (cell To g B l r) ->
  base_of (view B) = Some (map var (tree_inputs C), var (root C)) ->
  typed_piece_frame B l r.
Proof.
  intros derivation free free_ty base_shape.
  apply typed_piece_common_frame; [|exact free_ty|now exists t].
  apply (gap_for_typed_piece B l r); [|exact base_shape].
  exact (Logic.proj2 (term_presupposition Σ Γ t _ checked derivation)).
Qed.
End TypedPieceFrames.

Local Lemma typed_cell_base_gap_bound Σ Γ g B l r ins out :
  derivable Σ (j_ty Γ (cell To g B l r)) ->
  base_of (view B) = Some (map var ins, var out) ->
  g <= length ins.
Proof.
  revert g l r. induction B as [|inputs output|k h A IH p q]; intros g l r formed shape.
  - discriminate.
  - inversion formed as [J premises rule derived]; subst. inversion rule; subst.
    pose proof (derivable_side_holds Σ _
      (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail derived))))) as [_ valid].
    change (Some (inputs, output) = Some (map var ins, var out)) in shape.
    injection shape as -> ->. now rewrite length_map in valid.
  - inversion formed as [J premises rule derived]; subst. inversion rule; subst.
    pose proof (derivable_side_holds Σ _
      (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail derived))))) as [directed_B equal_gap].
    cbn in equal_gap. subst h. specialize (directed_B eq_refl).
    cbn in directed_B. destruct directed_B as [-> _].
    eapply (IH g p q); [exact (Forall_inv derived)|exact shape].
Qed.

Local Lemma typed_term_at_piece_base Σ Γ A ins out t :
  definitions_ok Σ -> derivable Σ (j_tm Γ t A) ->
  operation_free_ty A -> operation_free t ->
  base_of (view A) = Some (map var ins, var out) ->
  exists u, derivable Σ (j_tm Γ u (maps (map var ins) (var out))) /\ operation_free u.
Proof.
  revert t. induction A as [|inputs output|k h A IH l r]; intros t checked typed free_A free_t shape.
  - discriminate.
  - change (Some (inputs, output) = Some (map var ins, var out)) in shape.
    injection shape as -> ->. now exists t.
  - inversion free_A as [| |? ? ? ? ? free_B free_l free_r]; subst.
    pose proof (Logic.proj2 (term_presupposition Σ Γ t _ checked typed)) as formed.
    destruct (typed_cell_endpoints _ _ _ _ _ _ _ formed) as [typed_l _].
    exact (IH l checked typed_l free_B free_l shape).
Qed.

Theorem typed_directed_value_in_connected_piece Σ Γ T
    (ambient : planar (tyat Γ) T) (names : Permutation (tree_vars T) (seq 0 (length Γ)))
    g B t l r :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ t (cell To g B l r)) ->
  operation_free t ->
  operation_free_ty (cell To g B l r) ->
  exists C (cut : connected_subtree C T) (bound : g <= length (tree_inputs C)),
    base_of (view B) = Some (map var (tree_inputs C), var (root C)) /\
    typed_piece_frame Σ Γ T C ambient cut g bound B l r.
Proof.
  intros checked typed free free_ty.
  assert (pasted : pasting (tyat Γ) (seq 0 (length Γ))) by now exists T.
  destruct (typed_operation_free_assigned_value Σ Γ t _ checked pasted typed free)
    as (z & _ & ins & out & a & b & base_shape & _ & _ & _).
  assert (full_base : base_of (view (cell To g B l r)) = Some (map var ins, var out))
    by exact base_shape.
  destruct (typed_term_at_piece_base Σ Γ _ ins out t checked typed free_ty free full_base)
    as (m & map_typed & map_free).
  destruct (typed_operation_free_assigned_value Σ Γ m _ checked pasted map_typed map_free)
    as (value & _ & map_inputs & o & equal_in & equal_out & map_value).
  apply PlanarMapSubstitution.map_var_names_injective in equal_in. subst map_inputs.
  injection equal_out as <-.
  destruct map_value as (G & _ & formed & _).
  destruct (Logic.proj1 (kernel_piece_iff_connected_labels (tyat Γ) (seq 0 (length Γ))
    T G ins out ambient names (seq_NoDup _ _)) formed) as (C & cut & inputs & output & _).
  subst ins out.
  assert (bound : g <= length (tree_inputs C)).
  { apply (typed_cell_base_gap_bound Σ Γ g B l r (tree_inputs C) (root C)); [|exact base_shape].
    exact (Logic.proj2 (term_presupposition Σ Γ t _ checked typed)). }
  exists C, cut, bound. split; [exact base_shape|].
  exact (typed_directed_piece_common_frame Σ Γ T C ambient cut names g bound checked
    B t l r typed free free_ty base_shape).
Qed.

(* Parallel positive-dimensional endpoints share the frame of their
   common type even before any cell between them is chosen. *)
Theorem typed_positive_parallel_endpoints_certified_piece Σ Γ T
    (ambient : planar (tyat Γ) T) (names : Permutation (tree_vars T) (seq 0 (length Γ)))
    g B a b l r :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ l (cell To g B a b)) ->
  derivable Σ (j_tm Γ r (cell To g B a b)) ->
  operation_free l -> operation_free r -> operation_free_ty (cell To g B a b) ->
  exists C (cut : connected_subtree C T) (bound : g <= length (tree_inputs C))
    (x y : connected_piece_cells (tyat Γ) T ambient C cut g bound (S (levels B))),
    let D := tyat Γ in
    let xs := seq 0 (length Γ) in
    let typed := Logic.proj1 (connected_subtree_properties D T C cut) ambient in
    base_of (view B) = Some (map var (tree_inputs C), var (root C)) /\
    value_of D xs l (PieceFillers.kernel_top D T C ambient cut g bound _ x) /\
    value_of D xs r (PieceFillers.kernel_top D T C ambient cut g bound _ y) /\
    piece_lower_boundary Γ T C ambient cut g bound (cell To g B a b) x /\
    piece_lower_boundary Γ T C ambient cut g bound (cell To g B a b) y /\
    fst x = fst y /\
    parallel_below (piece_complex D C typed g) (S (levels B))
      (proj1_sig (snd x)) (proj1_sig (snd y)).
Proof.
  intros checked typed_l typed_r free_l free_r free_ty.
  destruct (typed_directed_value_in_connected_piece Σ Γ T ambient names
    g B l a b checked typed_l free_l free_ty)
    as (C & cut & bound & shape & u & v & value_u & value_v & lower_u & lower_v & _ & _ & frame).
  destruct (frame l (conj typed_l free_l)) as (x & filled_x & cert_x).
  destruct (frame r (conj typed_r free_r)) as (y & filled_y & cert_y).
  destruct (piece_fillers_share_lower_rows (tyat Γ) C _ g bound _ u v x y filled_x filled_y)
    as (component & lower).
  exists C, cut, bound, x, y. split; [exact shape|].
  split; [now apply assigned_value_is_value|].
  split; [now apply assigned_value_is_value|].
  split; [split; [reflexivity|exists u, v; tauto]|].
  split; [split; [reflexivity|exists u, v; tauto]|].
  now split.
Qed.

Theorem typed_positive_parallel_endpoints_common_piece Σ Γ T
    (ambient : planar (tyat Γ) T) (names : Permutation (tree_vars T) (seq 0 (length Γ)))
    g B a b l r :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ l (cell To g B a b)) ->
  derivable Σ (j_tm Γ r (cell To g B a b)) ->
  operation_free l -> operation_free r -> operation_free_ty (cell To g B a b) ->
  exists C (cut : connected_subtree C T) (bound : g <= length (tree_inputs C))
    (x y : connected_piece_cells (tyat Γ) T ambient C cut g bound (S (levels B))),
    let D := tyat Γ in
    let xs := seq 0 (length Γ) in
    let typed := Logic.proj1 (connected_subtree_properties D T C cut) ambient in
    base_of (view B) = Some (map var (tree_inputs C), var (root C)) /\
    value_of D xs l (PieceFillers.kernel_top D T C ambient cut g bound _ x) /\
    value_of D xs r (PieceFillers.kernel_top D T C ambient cut g bound _ y) /\
    fst x = fst y /\
    parallel_below (piece_complex D C typed g) (S (levels B))
      (proj1_sig (snd x)) (proj1_sig (snd y)).
Proof.
  intros checked typed_l typed_r free_l free_r free_ty.
  destruct (typed_positive_parallel_endpoints_certified_piece Σ Γ T ambient names
    g B a b l r checked typed_l typed_r free_l free_r free_ty)
    as (C & cut & bound & x & y & shape & left & right & _ & _ & component & lower).
  exists C, cut, bound, x, y. split; [exact shape|].
  split; [exact left|]. split; [exact right|]. now split.
Qed.

Section PieceCoherence.
Context (Σ : list opaque) (Γ : list ty) (T C : tree).
Local Abbreviation D := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Γ)).
Context (ambient : planar D T) (cut : connected_subtree C T).
Context (names : Permutation (tree_vars T) xs).
Context (g : nat) (bound : g <= length (tree_inputs C)).
Local Abbreviation typed := (Logic.proj1 (connected_subtree_properties D T C cut) ambient).
Local Abbreviation cells := (connected_piece_cells D T ambient C cut g bound).
Local Abbreviation K := (piece_complex D C typed g).
Local Abbreviation top := (PieceFillers.kernel_top D T C ambient cut g bound).

Theorem typed_SC_iff_unique_piece_filler B l r (x y : cells (levels B)) :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ l B) -> derivable Σ (j_tm Γ r B) ->
  operation_free l -> operation_free r ->
  base_of (view B) = Some (map var (tree_inputs C), var (root C)) ->
  value_of D xs l (top _ x) -> value_of D xs r (top _ y) ->
  fst x = fst y ->
  parallel_below K (levels B) (proj1_sig (snd x)) (proj1_sig (snd y)) ->
  (SC D xs (cell To g B l r) <->
    exists w : cells (S (levels B)),
      piece_cell_filler D C typed g bound (levels B) x y w /\
      forall w', piece_cell_filler D C typed g bound (levels B) x y w' ->
        piece_cell_equal D C typed g bound (S (levels B)) w w').
Proof.
  intros checked typed_l typed_r free_l free_r base source target same_component common_rows.
  destruct x as [c x], y as [d y]. cbn [fst] in same_component. subst d.
  pose proof (seq_NoDup (length Γ) 0) as distinct.
  pose proof (PieceFillers.kernel_top_spec D T C ambient cut xs names distinct g bound
    (levels B) (c,x)) as realized_l.
  pose proof (PieceFillers.kernel_top_spec D T C ambient cut xs names distinct g bound
    (levels B) (c,y)) as realized_r.
  split.
  - intros (z & one). inversion one as
      [|D' xs' g' B' l' r' ins out a b z' base' raw_l raw_r single|]; subst.
    rewrite base in base'. injection base' as inputs <-.
    apply PlanarMapSubstitution.map_var_names_injective in inputs. subst ins.
    pose proof (typed_operation_free_value_unique Σ Γ l B D xs _ _
      checked typed_l free_l raw_l source) as same_l.
    pose proof (typed_operation_free_value_unique Σ Γ r B D xs _ _
      checked typed_r free_r raw_r target) as same_r.
    pose proof (exactly_one_cell_permute_endpoints _ _ _ _ _ _ _ _ _ _ _
      same_l same_r single) as on_top.
    destruct (Logic.proj2 (connected_piece_unique_filler_iff D T C ambient cut xs names distinct g bound
      c (levels B) x y _ _ realized_l realized_r z) (conj common_rows on_top))
      as (w & filled & _ & unique).
    now exists w.
  - intros (w & filled & unique).
    pose proof (PieceFillers.kernel_top_spec D T C ambient cut xs names distinct g bound
      (S (levels B)) w) as realized.
    pose proof (Logic.proj1 filled) as component. cbn [fst] in component.
    rewrite component in realized.
    destruct (Logic.proj1 (connected_piece_unique_filler_iff D T C ambient cut xs names distinct g bound
      c (levels B) x y _ _ realized_l realized_r (top _ w))
      ltac:(exists w; now split; [|split])) as [_ single].
    exists (top _ w). eapply one_cell; eassumption.
Qed.
End PieceCoherence.

Theorem typed_positive_SC_iff_connected_unique_filler Σ Γ T
    (ambient : planar (tyat Γ) T) (names : Permutation (tree_vars T) (seq 0 (length Γ)))
    g B a b l r :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ l (cell To g B a b)) ->
  derivable Σ (j_tm Γ r (cell To g B a b)) ->
  operation_free l -> operation_free r -> operation_free_ty (cell To g B a b) ->
  exists C (cut : connected_subtree C T) (bound : g <= length (tree_inputs C))
    (x y : connected_piece_cells (tyat Γ) T ambient C cut g bound (S (levels B))),
    let D := tyat Γ in
    let xs := seq 0 (length Γ) in
    let typed := Logic.proj1 (connected_subtree_properties D T C cut) ambient in
    base_of (view B) = Some (map var (tree_inputs C), var (root C)) /\
    value_of D xs l (PieceFillers.kernel_top D T C ambient cut g bound _ x) /\
    value_of D xs r (PieceFillers.kernel_top D T C ambient cut g bound _ y) /\
    (SC D xs (cell To g (cell To g B a b) l r) <->
      exists w : connected_piece_cells D T ambient C cut g bound (S (S (levels B))),
        piece_cell_filler D C typed g bound (S (levels B)) x y w /\
        forall w', piece_cell_filler D C typed g bound (S (levels B)) x y w' ->
          piece_cell_equal D C typed g bound (S (S (levels B))) w w').
Proof.
  intros checked typed_l typed_r free_l free_r free_ty.
  destruct (typed_positive_parallel_endpoints_common_piece Σ Γ T ambient names
    g B a b l r checked typed_l typed_r free_l free_r free_ty)
    as (C & cut & bound & x & y & shape & source & target & same_component & common_rows).
  exists C, cut, bound, x, y. split; [exact shape|].
  split; [exact source|]. split; [exact target|].
  exact (typed_SC_iff_unique_piece_filler Σ Γ T C ambient cut names g bound
    (cell To g B a b) l r x y checked typed_l typed_r free_l free_r shape
    source target same_component common_rows).
Qed.
