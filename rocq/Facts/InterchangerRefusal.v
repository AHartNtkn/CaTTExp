(* The reverse interchanger in the kernel's chain presentation, in both gaps. *)
From Stdlib Require Import Lists.List.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import GlobeInterchanger PlanarPieces.
From CaTTExp.Facts Require Import KernelPieces.
Import ListNotations.

Definition interchanger_tree (first : bool) X Y Z f alpha f' q beta q' :=
  let gap := if first then 0 else 1 in
  Vertex (single_arrow_globe q beta q') gap Z
    [Vertex (single_arrow_globe f alpha f') gap Y [Edge X]].

Section InterchangerChains.
Context (D : look) (first : bool) (X Y Z f alpha f' q beta q' : nat).
Local Abbreviation gap := (if first then 0 else 1).
Local Abbreviation outer := (interchanger_tree first X Y Z f alpha f' q beta q').
Context (names : list nat).
Local Definition node c d := GN d [GN c [GE X]].

Definition alpha_then_beta_chain := [node alpha q; node f' beta].
Definition beta_then_alpha_chain := [node f beta; node alpha q'].
Definition interchanger_source_chain :=
  if first then alpha_then_beta_chain else beta_then_alpha_chain.
Definition interchanger_target_chain :=
  if first then beta_then_alpha_chain else alpha_then_beta_chain.

Context (type_X : D X = star) (type_Y : D Y = star) (type_Z : D Z = star).
Context (type_f : D f = maps [var X] (var Y))
    (type_f' : D f' = maps [var X] (var Y))
    (type_q : D q = maps [var Y] (var Z))
    (type_q' : D q' = maps [var Y] (var Z)).
Context (type_alpha : D alpha = cell To gap (maps [var X] (var Y)) (var f) (var f'))
    (type_beta : D beta = cell To gap (maps [var Y] (var Z)) (var q) (var q')).
Context (survivors : Permutation (tree_vars outer) names) (distinct : NoDup names).

Local Lemma full_tree_planar : planar D outer.
Proof.
  apply two_arrow_tree_planar; try assumption.
  - repeat constructor; assumption.
  - repeat constructor; assumption.
Qed.

Local Lemma full_tree_connected : connected_subtree outer outer.
Proof.
  apply connected_at_root, cut_vertex, cut_cons; [|apply cut_nil].
  apply cut_vertex, cut_cons; [exact (cut_edge (Edge X))|apply cut_nil].
Qed.

Local Lemma full_tree_degree_two a :
  piece D names a [X] Z -> degree D a = 2 -> a = node alpha beta.
Proof.
  intros built grade.
  change (piece D names a (tree_inputs outer) (root outer)) in built.
  apply (piece_on_connected_subtree D names outer outer a
    full_tree_planar survivors distinct full_tree_connected) in built.
  inversion built as [|? r ? [|b bs] ? ? members children]; subst.
  inversion children as [|? ? ? ? inner_label empty]; subst.
  inversion empty; subst.
  inversion inner_label as [|? s ? [|leaf leaves] ? ? inner_members inner_children]; subst.
  inversion inner_children as [|? ? ? ? edge_label empty']; subst.
  inversion empty'; subst. inversion edge_label; subst.
  change (In c [q; beta; q']) in members.
  change (In c0 [f; alpha; f']) in inner_members.
  change (levels (D c) + (levels (D c0) + 0 + 0) = 2) in grade.
  destruct members as [->|[->|[->|[]]]];
    destruct inner_members as [->|[->|[->|[]]]];
    rewrite ?type_q, ?type_beta, ?type_q', ?type_f, ?type_alpha, ?type_f' in grade;
    cbn [levels Nat.add] in grade; try discriminate; reflexivity.
Qed.

Local Lemma top_generator_boundary sign :
  Permutation (part D sign [node alpha beta])
    (if sign then interchanger_source_chain else interchanger_target_chain).
Proof.
  unfold part, node, interchanger_source_chain, interchanger_target_chain,
    beta_then_alpha_chain, alpha_then_beta_chain.
  destruct first, sign; cbn [part flat_map boundary degree sum firstn fold_right];
    rewrite ?type_beta, ?type_alpha; cbn [view faces gap_of levels dim rev
      app firstn fold_right degree sum Nat.add]; rewrite ?type_alpha;
    first [apply Permutation_refl | apply perm_swap].
Qed.

Local Lemma source_target_disjoint b :
  In b interchanger_target_chain -> ~ In b interchanger_source_chain.
Proof.
  pose proof (Permutation_NoDup (Permutation_sym survivors) distinct) as tree_distinct.
  change (NoDup [Z; q; beta; q'; Y; f; alpha; f'; X]) in tree_distinct.
  apply NoDup_cons_iff in tree_distinct as [_ tree_distinct].
  apply NoDup_cons_iff in tree_distinct as [q_absent tree_distinct].
  apply NoDup_cons_iff in tree_distinct as [beta_absent tree_distinct].
  assert (q_not_beta : q <> beta) by (intros ->; apply q_absent; now left).
  assert (q_not_q' : q <> q') by (intros ->; apply q_absent; now right; left).
  assert (beta_not_q' : beta <> q') by (intros ->; apply beta_absent; now left).
  do 2 (apply NoDup_cons_iff in tree_distinct as [_ tree_distinct]).
  apply NoDup_cons_iff in tree_distinct as [f_absent _].
  assert (f_not_f' : f <> f') by (intros ->; apply f_absent; now right; left).
  clear q_absent beta_absent f_absent.
  unfold interchanger_source_chain, interchanger_target_chain, alpha_then_beta_chain,
    beta_then_alpha_chain, node.
  destruct first; cbn [In]; intros [<-|[<-|[]]] [same|[same|[]]];
    injection same; congruence.
Qed.

Local Lemma target_present :
  exists b, In b interchanger_target_chain.
Proof.
  unfold interchanger_target_chain, beta_then_alpha_chain, alpha_then_beta_chain.
  destruct first; [exists (node f beta)|exists (node alpha q)]; exact (or_introl eq_refl).
Qed.

Theorem reverse_interchanger_chain_impossible z :
  ~ is_cell D names gap [X] Z 2 interchanger_target_chain interchanger_source_chain z.
Proof.
  intros (_ & _ & graded & boundary).
  assert (negative_parts : forall b, In b (part D true z) -> In b interchanger_source_chain).
  { intros b occurs. unfold part in occurs. apply in_flat_map in occurs as (G & inside & face).
    rewrite Forall_forall in graded. destruct (graded G inside) as (built & grade & _).
    rewrite (full_tree_degree_two G built grade) in face.
    apply (Permutation_in b (top_generator_boundary true)).
    cbn [part flat_map]. apply in_or_app. now left. }
  destruct target_present as [b target].
  assert (on_left : In b (part D false z ++ interchanger_target_chain)) by
    (apply in_or_app; now right).
  apply (Permutation_in b boundary) in on_left.
  apply in_app_or in on_left. destruct on_left as [in_boundary|in_source].
  - exact (source_target_disjoint b target (negative_parts b in_boundary)).
  - exact (source_target_disjoint b target in_source).
Qed.

End InterchangerChains.
