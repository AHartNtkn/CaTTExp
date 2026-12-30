(* Object equality compares object labels. At an equality type all inhabitants
   are identities on the common interpretation of the displayed endpoints. *)
From Stdlib Require Import Lists.List Sorting.Permutation Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import Nu PlanarPieces.
From CaTTExp.Facts Require Import CompositeEvaluation ContractionReflexivityTyping
  ContractionValueAlignment KernelPieces OperationFreeTyping PieceFillers PlanarMapValues
  Presupposition ResultTypeFormation TypedArgumentCertificates TypedAssignedValues TypedPieceEquality
  TypedPieceFrames ValueImageSubstitution.
Import ListNotations.

Theorem typed_object_SC_iff_equal_names Σ Γ g l r :
  derivable Σ (j_tm Γ l star) -> derivable Σ (j_tm Γ r star) ->
  operation_free l -> operation_free r ->
  exists x y,
    l = var x /\ r = var y /\
    value_of (tyat Γ) (seq 0 (length Γ)) l [GE x] /\
    value_of (tyat Γ) (seq 0 (length Γ)) r [GE y] /\
    (SC (tyat Γ) (seq 0 (length Γ)) (cell Eq g star l r) <-> x = y).
Proof.
  intros left right free_l free_r.
  destruct (operation_free_object_variable Σ Γ l left free_l) as (x & ->).
  destruct (operation_free_object_variable Σ Γ r right free_r) as (y & ->).
  destruct (typed_variable_lookup Σ Γ x star left) as (bound_x & type_x).
  destruct (typed_variable_lookup Σ Γ y star right) as (bound_y & type_y).
  set (D := tyat Γ). set (xs := seq 0 (length Γ)).
  assert (valued_x : value_of D xs (var x) [GE x]).
  { apply value_ob; [apply in_seq; auto with arith|exact type_x]. }
  assert (valued_y : value_of D xs (var y) [GE y]).
  { apply value_ob; [apply in_seq; auto with arith|exact type_y]. }
  exists x, y. repeat split; try assumption.
  - intros [z found]. inversion found as [| |? ? ? ? ? ? a b value_a value_b equivalent]; subst.
    rewrite (value_at_object D xs x a type_x value_a),
      (value_at_object D xs y b type_y value_b) in equivalent.
    apply Permutation_length_1_inv in equivalent. now injection equivalent.
  - intros ->. exists []. eapply one_eq; [exact valued_y|exact valued_y|reflexivity].
Qed.

Local Lemma typed_equality_value_is_empty Σ Γ h B a b t z :
  derivable Σ (j_tm Γ t (cell Eq h B a b)) ->
  value_of (tyat Γ) (seq 0 (length Γ)) t z -> z = [].
Proof.
  intros typed valued.
  inversion valued as [D xs x declared object|D xs c ins out declared inputs output base directed
    |D xs Θ A s st w v contracted witness arguments]; subst.
  - destruct (typed_variable_lookup Σ Γ x _ typed) as (_ & lookup). congruence.
  - destruct (typed_variable_lookup Σ Γ c _ typed) as (_ & lookup).
    rewrite lookup in directed. destruct directed as [bad _]. discriminate bad.
  - apply term_derivation_iff in typed as (ps & rule & _).
    cbn [rule_tm] in rule. injection rule as _ type.
    destruct A as [|inputs output|[|] g C l r]; try discriminate type.
    inversion witness. reflexivity.
Qed.

Theorem typed_iterated_equality_SC Σ Γ g h B a b l r :
  definitions_ok Σ ->
  pasting (tyat Γ) (seq 0 (length Γ)) ->
  derivable Σ (j_tm Γ l (cell Eq h B a b)) ->
  derivable Σ (j_tm Γ r (cell Eq h B a b)) ->
  operation_free l -> operation_free r ->
  let D := tyat Γ in let xs := seq 0 (length Γ) in
  value_of D xs l [] /\ value_of D xs r [] /\ SC D xs (cell Eq g (cell Eq h B a b) l r).
Proof.
  intros checked pasted typed_l typed_r free_l free_r D xs.
  destruct (typed_operation_free_assigned_value Σ Γ l _ checked pasted typed_l free_l)
    as (a' & assigned_l & _).
  destruct (typed_operation_free_assigned_value Σ Γ r _ checked pasted typed_r free_r)
    as (b' & assigned_r & _).
  apply assigned_value_is_value in assigned_l, assigned_r.
  pose proof (typed_equality_value_is_empty Σ Γ h B a b l a' typed_l assigned_l) as ->.
  pose proof (typed_equality_value_is_empty Σ Γ h B a b r b' typed_r assigned_r) as ->.
  split; [exact assigned_l|]. split; [exact assigned_r|].
  exists []. eapply one_eq; [exact assigned_l|exact assigned_r|reflexivity].
Qed.

(* Every inhabited equality type supplies equality of the values of its
   displayed endpoints. This is what makes an iterated identity well based. *)
Lemma typed_equality_inhabitant_implies_SC Σ Γ h B a b t :
  definitions_ok Σ ->
  pasting (tyat Γ) (seq 0 (length Γ)) ->
  derivable Σ (j_tm Γ t (cell Eq h B a b)) ->
  operation_free t -> operation_free a ->
  SC (tyat Γ) (seq 0 (length Γ)) (cell Eq h B a b).
Proof.
  intros checked pasted typed free free_a.
  destruct (term_presupposition Σ Γ t _ checked typed) as [_ formed].
  destruct (reflexivity_cell_premises Σ Γ Eq h B a b formed) as (_ & typed_a & _ & _).
  destruct (typed_operation_free_assigned_value Σ Γ t _ checked pasted typed free)
    as (z & _ & equivalent).
  change (equivalent_kernel_values (tyat Γ) (seq 0 (length Γ)) a b) in equivalent.
  destruct (typed_operation_free_assigned_value Σ Γ a _ checked pasted typed_a free_a)
    as (x & assigned & _).
  apply assigned_value_is_value in assigned.
  destruct (Logic.proj1 equivalent _ assigned) as (y & valued & same).
  exists []. eapply one_eq; [exact assigned|exact valued|exact same].
Qed.

Theorem well_formed_iterated_equality_SC Σ Γ g h B a b l r :
  definitions_ok Σ ->
  pasting (tyat Γ) (seq 0 (length Γ)) ->
  derivable Σ (j_ty Γ (cell Eq g (cell Eq h B a b) l r)) ->
  operation_free_ty (cell Eq g (cell Eq h B a b) l r) ->
  let D := tyat Γ in let xs := seq 0 (length Γ) in
  g = h /\
  SC D xs (cell Eq h B a b) /\
  value_of D xs l [] /\ value_of D xs r [] /\
  SC D xs (cell Eq g (cell Eq h B a b) l r).
Proof.
  intros checked pasted formed free D xs.
  destruct (reflexivity_cell_premises Σ Γ Eq g _ l r formed) as
    (_ & typed_l & typed_r & gap).
  inversion free as [| |? ? ? ? ? free_base free_l free_r]; subst.
  inversion free_base as [| |? ? ? ? ? _ free_a _]; subst.
  split; [exact (Logic.proj2 gap)|].
  split.
  - exact (typed_equality_inhabitant_implies_SC Σ Γ h B a b l
      checked pasted typed_l free_l free_a).
  - exact (typed_iterated_equality_SC Σ Γ g h B a b l r
      checked pasted typed_l typed_r free_l free_r).
Qed.

Section EqualityPieceValues.
Context (Γ : list ty) (T C : tree).
Local Abbreviation D := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Γ)).
Context (ambient : planar D T) (cut : connected_subtree C T).
Context (g : nat) (bound : g <= length (tree_inputs C)).

Local Abbreviation typed := (Logic.proj1 (connected_subtree_properties D T C cut) ambient).
Local Abbreviation K := (piece_complex D C typed g).
Local Abbreviation cells := (connected_piece_cells D T ambient C cut g bound).
Local Abbreviation top := (PieceFillers.kernel_top D T C ambient cut g bound).
Local Abbreviation equal := (piece_cell_equal D C typed g bound).

Local Definition piece_identity n (x : cells n) : cells (S n) :=
  (fst x, nu_identity K n (snd x)).

Local Lemma piece_identity_top n (x : cells n) :
  top (S n) (piece_identity n x) = [].
Proof.
  unfold PieceFillers.kernel_top, piece_identity, nu_identity. cbn [fst snd proj1_sig].
  rewrite (nu_truncate K n _ (proj2_sig (snd x)) (S n) false (Nat.lt_succ_diag_r n)).
  reflexivity.
Qed.

(* An equality step retains the component and all rows of its endpoint
   values. The object step starts at the edge map, whose top chain is
   the edge itself; the raw equality witness for an object is empty. *)
Inductive equality_piece_values : ty -> tm -> tm -> forall n, cells n -> cells n -> Prop :=
| equality_map_values l r (x y : cells 0) :
    value_of D xs l (top 0 x) -> value_of D xs r (top 0 y) ->
    equality_piece_values (maps (map var (tree_inputs C)) (var (root C))) l r 0 x y
| equality_directed_values B a b l r (x y : cells (S (levels B))) :
    base_of (view B) = Some (map var (tree_inputs C), var (root C)) ->
    piece_lower_boundary Γ T C ambient cut g bound (cell To g B a b) x ->
    piece_lower_boundary Γ T C ambient cut g bound (cell To g B a b) y ->
    value_of D xs l (top (S (levels B)) x) -> value_of D xs r (top (S (levels B)) y) ->
    equality_piece_values (cell To g B a b) l r (S (levels B)) x y
| equality_object_identities X l r (edge : cells 0) :
    C = Edge X -> g = 0 ->
    value_of D xs (var X) [GE X] -> top 0 edge = [GE X] ->
    value_of D xs l [] -> value_of D xs r [] ->
    equality_piece_values (cell Eq g star (var X) (var X)) l r 0 edge edge
| equality_cell_identities B a b l r n (x y : cells n) :
    equality_piece_values B a b n x y -> equal n x y ->
    value_of D xs l [] -> value_of D xs r [] ->
    equality_piece_values (cell Eq g B a b) l r (S n) (piece_identity n x) (piece_identity n y).

(* The degree-zero edge used at object equality is the exception to reading
   the raw evaluation from the top row. Every other row stays in the same
   table under the ν identity at each subsequent equality level. *)
Theorem equality_piece_values_raw A l r n (x y : cells n) :
  equality_piece_values A l r n x y ->
  let left := match A with cell Eq _ star _ _ => [] | _ => top n x end in
  let right := match A with cell Eq _ star _ _ => [] | _ => top n y end in
  value_of D xs l left /\ value_of D xs r right.
Proof.
  intros values. destruct values as [| | |B]; try now split.
  destruct B; try rewrite !piece_identity_top; now split.
Qed.
End EqualityPieceValues.

Section TypedEqualityPieceValues.
Context (Σ : list opaque) (Γ : list ty) (T : tree).
Local Abbreviation D := (tyat Γ).
Local Abbreviation xs := (seq 0 (length Γ)).
Context (ambient : planar D T) (names : Permutation (tree_vars T) xs).
Context (checked : definitions_ok Σ).

Local Lemma pasted : pasting D xs.
Proof. now exists T. Qed.

Definition piece_equality_comparison g A l r :=
  exists C (cut : connected_subtree C T) (bound : g <= length (tree_inputs C))
    n (x y : connected_piece_cells D T ambient C cut g bound n),
  equality_piece_values Γ T C ambient cut g bound A l r n x y /\
  (SC D xs (cell Eq g A l r) <->
    piece_cell_equal D C (Logic.proj1 (connected_subtree_properties D T C cut) ambient)
      g bound n x y).

Local Lemma typed_map_equality_piece_values g inputs output l r :
  g <= length inputs ->
  derivable Σ (j_tm Γ l (maps inputs output)) ->
  derivable Σ (j_tm Γ r (maps inputs output)) ->
  operation_free l -> operation_free r ->
  piece_equality_comparison g (maps inputs output) l r.
Proof.
  intros gap typed_l typed_r free_l free_r.
  destruct (typed_operation_free_assigned_value Σ Γ l _ checked pasted typed_l free_l)
    as (z & _ & ins & out & -> & -> & _).
  rewrite length_map in gap.
  destruct (typed_map_equality_SC_iff_piece_point_equality Σ Γ T ambient names
    g ins out g l r gap checked typed_l typed_r free_l free_r)
    as (C & cut & bound & x & y & inputs & output & left & right & compares).
  subst ins out. exists C, cut, bound, 0, x, y.
  split; [now constructor|exact compares].
Qed.

Local Lemma typed_directed_equality_piece_values g B a b l r :
  derivable Σ (j_tm Γ l (cell To g B a b)) ->
  derivable Σ (j_tm Γ r (cell To g B a b)) ->
  operation_free l -> operation_free r -> operation_free_ty (cell To g B a b) ->
  piece_equality_comparison g (cell To g B a b) l r.
Proof.
  intros typed_l typed_r free_l free_r free_A.
  destruct (typed_directed_value_in_connected_piece Σ Γ T ambient names
    g B l a b checked typed_l free_l free_A)
    as (C & cut & bound & shape & [component source] & [target_component target] &
      value_a & value_b & boundary_a & boundary_b & components & _ & frame).
  cbn [fst] in components. subst target_component.
  destruct (frame l (conj typed_l free_l)) as (x & fill_x & certificate_x).
  destruct (frame r (conj typed_r free_r)) as (y & fill_y & certificate_y).
  apply assigned_value_is_value in certificate_x, certificate_y.
  exists C, cut, bound, (S (levels B)), x, y. split.
  - eapply equality_directed_values; try eassumption.
    + split; [reflexivity|]. exists (component, source), (component, target). tauto.
    + split; [reflexivity|]. exists (component, source), (component, target). tauto.
  - rewrite (TypedPieceEquality.typed_equality_sc_iff Σ Γ l r _ g _ _
      checked typed_l typed_r free_l free_r certificate_x certificate_y).
    symmetry.
    eapply (PieceFillers.related_fillers_equal D T C ambient cut g bound component
      (levels B) source target); [exact fill_x|exact fill_y| |].
    + destruct fill_x as [fixed _]. cbn [fst] in fixed. rewrite <- fixed.
      eapply PieceFillers.kernel_top_spec; [exact names|apply seq_NoDup].
    + destruct fill_y as [fixed _]. cbn [fst] in fixed. rewrite <- fixed.
      eapply PieceFillers.kernel_top_spec; [exact names|apply seq_NoDup].
Qed.

Local Lemma typed_object_identity_piece_values h a b l r :
  derivable Σ (j_ty Γ (cell Eq h (cell Eq h star a b) l r)) ->
  operation_free_ty (cell Eq h (cell Eq h star a b) l r) ->
  piece_equality_comparison h (cell Eq h star a b) l r.
Proof.
  intros formed free.
  destruct (well_formed_iterated_equality_SC Σ Γ h h star a b l r checked pasted formed free)
    as (_ & lower & left & right & higher).
  destruct (reflexivity_cell_premises Σ Γ Eq h _ l r formed) as (lower_type & _).
  destruct (reflexivity_cell_premises Σ Γ Eq h star a b lower_type)
    as (_ & typed_a & typed_b & [_ [_ gap]]).
  inversion free as [| |? ? ? ? ? lower_free _ _]; subst h.
  inversion lower_free as [| |? ? ? ? ? _ free_a free_b]; subst.
  destruct (typed_object_SC_iff_equal_names Σ Γ 0 a b typed_a typed_b free_a free_b)
    as (X & Y & -> & -> & value_X & _ & compares).
  apply compares in lower. subst Y.
  destruct (typed_variable_lookup Σ Γ X star typed_a) as (declared & object).
  assert (edge : piece D xs (GE X) [X] X).
  { apply piece_edge; [apply in_seq; lia|exact object]. }
  destruct (Logic.proj1 (kernel_piece_iff_connected_labels D xs T (GE X) [X] X
    ambient names (seq_NoDup _ _)) edge) as (C & cut & _ & _ & labels).
  inversion labels; subst.
  assert (bound : 0 <= length (tree_inputs (Edge X))) by lia.
  assert (map_edge : is_map D xs (tree_inputs (Edge X)) (root (Edge X)) [GE X]).
  { exists (GE X). now split. }
  destruct (piece_point_chain_complete D T (Edge X) ambient cut xs names (seq_NoDup _ _)
    0 bound _ map_edge) as (x & top_x).
  exists (Edge X), cut, bound, 0, x, x.
  split; [now apply (equality_object_identities Γ T (Edge X) ambient cut 0 bound X)|].
  split; [intros _; split; [reflexivity|apply table_eq_refl]|intros _; exact higher].
Qed.

Theorem typed_equality_tower_piece_values A :
  A <> star ->
  forall g l r,
    derivable Σ (j_ty Γ (cell Eq g A l r)) ->
    operation_free_ty (cell Eq g A l r) ->
    piece_equality_comparison g A l r.
Proof.
  induction A as [|inputs output|k h B IH a b]; intros nonobject g l r formed free.
  - contradiction.
  - destruct (reflexivity_cell_premises Σ Γ Eq g _ l r formed) as
      (_ & typed_l & typed_r & [_ gap]).
    inversion free; subst. eapply typed_map_equality_piece_values; eassumption.
  - destruct (reflexivity_cell_premises Σ Γ Eq g _ l r formed) as
      (_ & typed_l & typed_r & [_ gap]).
    change (g = h) in gap. subst g.
    destruct k.
    + inversion free; subst. eapply typed_directed_equality_piece_values; eassumption.
    + assert (raise : B <> star -> piece_equality_comparison h (cell Eq h B a b) l r).
      { intro different.
        destruct (well_formed_iterated_equality_SC Σ Γ h h B a b l r
          checked pasted formed free) as (_ & lower & left & right & higher).
        destruct (reflexivity_cell_premises Σ Γ Eq h _ l r formed) as (lower_type & _).
        inversion free as [| |? ? ? ? ? lower_free _ _]; subst.
        destruct (IH different h a b lower_type lower_free)
          as (C & cut & bound & n & x & y & values & comparison).
        apply comparison in lower.
        exists C, cut, bound, (S n), (piece_identity Γ T C ambient cut h bound n x),
          (piece_identity Γ T C ambient cut h bound n y).
        split; [now constructor|]. split; [intros _; exact lower|intros _; exact higher]. }
      destruct B; [now apply typed_object_identity_piece_values|apply raise; discriminate|apply raise; discriminate].
Qed.
End TypedEqualityPieceValues.
