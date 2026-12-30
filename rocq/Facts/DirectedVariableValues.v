(* A directed pasting generator has its declared faces as kernel values. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.FreeStructure Require Import PlanarPieces.
From CaTTExp.Facts Require Import CompositeTemplateChains GeneratorWord KernelPieces OperationFreeTyping
  PastingOrder SimultaneousWhiskValueVariables TreeEnumeration.
Import ListNotations.

Theorem directed_pasting_variable_value D xs c g A t u :
  pasting D xs -> In c xs -> D c = cell To g A t u ->
  exists ins out a b z,
    base_of (view A) = Some (map var ins, var out) /\
    value_of D xs t a /\ value_of D xs u b /\ value_of D xs (var c) z /\
    is_cell D xs g ins out (S (levels A)) a b z.
Proof.
  intros (T & tree & names) present type.
  pose proof (Permutation_in c (Permutation_sym names) present) as inside.
  destruct (planar_declaration_site D T c tree inside)
    as [object|(P & gap & Y & Ts & occurs & globe & in_globe & _)].
  { congruence. }
  destruct (PastingOrder.globe_cell_order D gap _ _ P c To g A t u globe in_globe type)
    as (left & right & -> & -> & -> & left_globe & right_globe & left_type & right_type & _).
  destruct (SimultaneousWhiskValueVariables.planar_retained_vertex D T (Vertex P gap Y Ts) tree occurs)
    as [retained declares].
  inversion retained as [|P' gap' Y' Ts' object valid_gap _ children]; subst P' gap' Y' Ts'.
  assert (site_names : forall x, In x (tree_vars (Vertex P gap Y Ts)) -> In x xs).
  { intros x there. apply (Permutation_in x names), declares, there. }
  assert (output : In Y xs) by (apply site_names; now left).
  assert (inputs : Forall (fun X => In X xs /\ D X = star) (map root Ts)).
  { apply Forall_forall. intros X occurs_x.
    apply in_map_iff in occurs_x as (B & <- & child). split.
    - apply site_names. right. apply in_or_app. right. apply in_flat_map.
      exists B. split; [exact child|apply root_declared].
    - apply planar_root. eapply Forall_forall; eassumption. }
  assert (base : base_of (view A) = Some (map var (map root Ts), var Y)).
  { pose proof (Logic.proj1 (globe_bases D gap) _ P globe c in_globe) as at_vertex.
    rewrite type in at_vertex. change (base_of (view A) = Some (map (fun T => var (root T)) Ts, var Y)) in at_vertex.
    now rewrite map_map. }
  assert (top_directed : all_to (D c)).
  { exact (Logic.proj1 (KernelPieces.globe_labels_directed D gap) _ P globe I c in_globe). }
  assert (under_directed : all_to A).
  { rewrite type in top_directed. exact (Logic.proj2 top_directed). }
  set (node := fun n => GN n (map GE (map root Ts))).
  assert (node_value : forall n, In n (globe_vars P) -> D n = A ->
    value_of D xs (var n) [node n]).
  { intros n label lookup.
    apply value_var with (Y := Y); [| |exact output|now rewrite lookup|now rewrite lookup].
    - apply site_names. right. apply in_or_app. now left.
    - eapply Forall_impl; [|exact inputs]. intros X [found _]. exact found. }
  exists (map root Ts), Y, [node left], [node right], [node c].
  split; [exact base|]. split; [now apply node_value|]. split; [now apply node_value|].
  assert (input_names : Forall (fun X => In X xs) (map root Ts)).
  { eapply Forall_impl; [|exact inputs]. intros X [found _]. exact found. }
  assert (top_base : base_of (view (D c)) = Some (map var (map root Ts), var Y)).
  { now rewrite type. }
  destruct (CompositeTemplateChains.one_vertex_exists D xs _ Y gap c inputs output present top_base top_directed
    ltac:(now rewrite length_map) ltac:(intros; now rewrite type)) as (formed & grade & at_gap).
  split.
  - apply value_var with (Y := Y); assumption.
  - split; [exact input_names|]. split; [exact output|]. split.
    + constructor; [|constructor]. split; [exact formed|]. split; [unfold node; now rewrite grade, type|exact at_gap].
    + destruct (CompositeTemplateChains.one_vertex_parts D (map root Ts) c To gap A left right type)
        as [positive negative]. unfold node. rewrite positive, negative. apply perm_swap.
Qed.

Corollary typed_directed_pasting_variable_value Σ Γ c g A t u :
  pasting (tyat Γ) (seq 0 (length Γ)) ->
  derivable Σ (j_tm Γ (var c) (cell To g A t u)) ->
  exists ins out a b z,
    base_of (view A) = Some (map var ins, var out) /\
    value_of (tyat Γ) (seq 0 (length Γ)) t a /\
    value_of (tyat Γ) (seq 0 (length Γ)) u b /\
    value_of (tyat Γ) (seq 0 (length Γ)) (var c) z /\
    is_cell (tyat Γ) (seq 0 (length Γ)) g ins out (S (levels A)) a b z.
Proof.
  intros diagram typed.
  destruct (typed_variable_lookup Σ Γ c _ typed) as [bound lookup].
  now apply directed_pasting_variable_value; [|apply in_seq; lia|].
Qed.
