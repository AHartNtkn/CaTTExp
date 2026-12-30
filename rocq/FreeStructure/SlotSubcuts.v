From Stdlib Require Import Lists.List.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import PlanarPieces SlotGeometry SlotAssemblyOrder.
Import ListNotations.

Lemma rooted_cut_transitive S R T : rooted_cut S R -> rooted_cut R T -> rooted_cut S T.
Proof.
  assert (closures :
    (forall R T, rooted_cut R T -> forall S, rooted_cut S R -> rooted_cut S T) /\
    (forall Rs Ts, rooted_cuts Rs Ts -> forall Ss, rooted_cuts Ss Rs -> rooted_cuts Ss Ts)).
  { apply cuts_induction.
    - intros Q X small. inversion small; subst. exact (cut_edge Q).
    - intros P g Y Rs Ts branches IH X small. inversion small; subst.
      + exact (cut_edge (Vertex P g Y Ts)).
      + constructor. now apply IH.
    - intros Ss small. inversion small; constructor.
    - intros Q W Rs Ts rt IH rts IHR Ss small. inversion small; subst.
      constructor; auto. }
  intros small large. now apply (proj1 closures R T large S).
Qed.

Local Lemma rooted_cuts_branch Rs Ts R : rooted_cuts Rs Ts -> In R Rs ->
  exists T, In T Ts /\ rooted_cut R T.
Proof.
  intros cuts present. induction cuts as [|S T Ss Ts st rest IH]; [contradiction|].
  destruct present as [<-|present].
  - exists T. now split; [left|].
  - destruct (IH present) as (U & member & cut). exists U. now split; [right|].
Qed.

Lemma connected_subtree_of_rooted S R T : connected_subtree S R -> rooted_cut R T ->
  connected_subtree S T.
Proof.
  intro small. revert T.
  induction small as [R root|P g Y Rs R member small IH]; intros T large.
  - apply connected_at_root. eapply rooted_cut_transitive; eassumption.
  - inversion large as [|? ? ? ? Ts children]; subst.
    destruct (rooted_cuts_branch Rs Ts R children member) as (U & at_U & r_u).
    eapply connected_in_branch; [exact at_U|now apply IH].
Qed.

Theorem connected_subtree_transitive S R T :
  connected_subtree S R -> connected_subtree R T -> connected_subtree S T.
Proof.
  intros small large. induction large as [T root|P g Y Ts T member large IH].
  - exact (connected_subtree_of_rooted S R T small root).
  - eapply connected_in_branch; [exact member|exact IH].
Qed.

Local Lemma rooted_cut_replace_branch old new left right :
  rooted_cut old new -> rooted_cuts (left ++ old :: right) (left ++ new :: right).
Proof.
  intro focused. induction left as [|T left IH]; cbn [app].
  - apply cut_cons; [exact focused|].
    induction right as [|T rest IH]; constructor; [apply rooted_cut_reflexive|exact IH].
  - constructor; [apply rooted_cut_reflexive|exact IH].
Qed.

Theorem slot_plug_source_cuts insert old new :
  slot_plug insert old new -> rooted_cut old new /\ connected_subtree insert new.
Proof.
  induction 1 as [|P Y left old new middle right plug [outer inner]|
    P Y left middle old new right plug [outer inner]].
  - split; [constructor|apply connected_at_root, rooted_cut_reflexive].
  - split.
    + constructor. now apply rooted_cut_replace_branch.
    + eapply connected_in_branch; [apply in_or_app; right; now left|exact inner].
  - rewrite !app_assoc. split.
    + constructor. now apply rooted_cut_replace_branch.
    + eapply connected_in_branch; [apply in_or_app; right; now left|exact inner].
Qed.

Theorem slot_plug_connected_sources insert old new ambient :
  slot_plug insert old new -> connected_subtree new ambient ->
  connected_subtree old ambient /\ connected_subtree insert ambient.
Proof.
  intros plug cut. destruct (slot_plug_source_cuts insert old new plug) as [outer inner].
  split; eapply connected_subtree_transitive; try exact cut.
  - now constructor.
  - exact inner.
Qed.
