From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Syntax GraySupport GraySupportFacts GraySymbolic.
Import ListNotations.

Definition represents e xs := forall w, denotes e w <-> In w xs.

Definition union_map {A} (f : A -> expression) xs :=
  fold_right (fun x acc => combine (f x) acc) zero xs.

Lemma union_map_spec {A} (f : A -> expression) xs w :
  denotes (union_map f xs) w <-> exists x, In x xs /\ denotes (f x) w.
Proof.
  unfold union_map. induction xs as [|x xs IH]; simpl.
  - firstorder.
  - rewrite combine_spec. cbn [denotes]. rewrite IH. firstorder subst; auto.
Qed.

Fixpoint word_expression (w : tuple) : expression :=
  match w with
  | [] => epsilon
  | x :: xs => concatenate (literal x) (word_expression xs)
  end.

Lemma word_expression_spec w x : denotes (word_expression w) x <-> x = w.
Proof.
  revert x. induction w as [|a w IH]; intros x; cbn [word_expression]; [reflexivity|].
  rewrite concatenate_spec. simpl. split.
  - intros (u & v & -> & right & ->). now rewrite IH in right; subst v.
  - intros ->. exists [a], w. repeat split; now apply IH.
Qed.

Definition expression_of xs := union_map word_expression xs.

Lemma expression_of_spec xs : represents (expression_of xs) xs.
Proof.
  intros w. unfold expression_of. rewrite union_map_spec. split.
  - intros (x & found & equal). apply word_expression_spec in equal. now subst x.
  - intros found. exists w. split; [exact found|now apply word_expression_spec].
Qed.

Lemma represents_combine l r xs ys :
  represents l xs -> represents r ys -> represents (combine l r) (xs ++ ys).
Proof.
  intros left right w. rewrite combine_spec, in_app_iff. cbn [denotes].
  now rewrite (left w), (right w).
Qed.

Lemma represents_product l r xs ys :
  represents l xs -> represents r ys -> represents (concatenate l r) (product_support xs ys).
Proof.
  intros left right w. rewrite concatenate_spec. cbn [denotes].
  unfold product_support. rewrite in_flat_map.
  split.
  - intros (u & v & l_ok & r_ok & ->). exists u. split; [now apply left|].
    apply in_map_iff. exists v. split; [reflexivity|now apply right].
  - intros (u & l_ok & found). apply in_map_iff in found as (v & equal & r_ok).
    exists u, v. repeat split; [now apply left|now apply right|exact (eq_sym equal)].
Qed.

Inductive one_face (cs : list cell) : tuple -> tuple -> Prop :=
| change_entry : forall a b rest, In b (entry_faces cs a) -> one_face cs (a :: rest) (b :: rest)
| change_rest : forall a xs ys, one_face cs xs ys -> one_face cs (a :: xs) (a :: ys).

Lemma one_face_spec cs xs ys : one_face cs xs ys <-> In ys (tuple_faces cs xs).
Proof.
  split.
  - intros face. induction face; simpl; apply in_or_app.
    + left. apply in_map_iff. now exists b.
    + right. apply in_map_iff. now exists ys.
  - revert ys. induction xs as [|x xs IH]; intros ys occurs; [contradiction|].
    simpl in occurs. apply in_app_or in occurs as [head|tail]; apply in_map_iff in head || apply in_map_iff in tail.
    + destruct head as (y & <- & included). now apply change_entry.
    + destruct tail as (rest & <- & included). apply change_rest. now apply IH.
Qed.

Lemma one_face_append cs u v w :
  one_face cs (u ++ v) w <->
  (exists u', one_face cs u u' /\ w = u' ++ v) \/
  (exists v', one_face cs v v' /\ w = u ++ v').
Proof.
  revert w. induction u as [|a u IH]; intros w; simpl.
  - split.
    + intros face. right. now exists w.
    + intros [(u' & impossible & _)|(v' & face & ->)]; [inversion impossible|exact face].
  - split.
    + intros face. inversion face as [x b rest changed | x xs ys tail]; subst.
      * left. exists (b :: u). split; [now apply change_entry | reflexivity].
      * apply IH in tail as [(u' & changed & ->)|(v' & changed & ->)].
        -- left. exists (a :: u'). split; [now apply change_rest|reflexivity].
        -- right. exists v'. now split.
    + intros [(u' & changed & ->)|(v' & changed & ->)].
      * inversion changed as [x b rest edge|x xs ys tail]; subst; simpl.
        -- now apply change_entry.
        -- apply change_rest. apply IH. left. now exists ys.
      * apply change_rest. apply IH. right. now exists v'.
Qed.

Fixpoint symbolic_faces (cs : list cell) e :=
  match e with
  | zero | epsilon => zero
  | literal a => union_map literal (entry_faces cs a)
  | union l r => combine (symbolic_faces cs l) (symbolic_faces cs r)
  | product l r =>
      combine (concatenate (symbolic_faces cs l) r) (concatenate l (symbolic_faces cs r))
  end.

Lemma symbolic_faces_spec cs e w :
  denotes (symbolic_faces cs e) w <->
  exists u, denotes e u /\ one_face cs u w.
Proof.
  revert w. induction e; intros w; cbn [symbolic_faces].
  - simpl. firstorder.
  - simpl. split; [contradiction|].
    intros (u & -> & impossible). inversion impossible.
  - rewrite union_map_spec. cbn [denotes]. split.
    + intros (b & face & ->). exists [n]. split; [reflexivity|now apply change_entry].
    + intros (u & -> & face). inversion face; subst.
      * eexists; split; [eassumption|reflexivity].
      * match goal with H : one_face _ [] _ |- _ => inversion H end.
  - rewrite combine_spec. cbn [denotes]. rewrite IHe1, IHe2. firstorder.
  - rewrite combine_spec. cbn [denotes]. rewrite !concatenate_spec. cbn [denotes]. split.
    + intros [(x & y & x_face & y_def & ->)|(x & y & x_def & y_face & ->)].
      * apply IHe1 in x_face as (u & u_def & face).
        exists (u ++ y). split.
        -- now exists u, y.
        -- apply one_face_append. left. now exists x.
      * apply IHe2 in y_face as (v & v_def & face).
        exists (x ++ v). split.
        -- now exists x, v.
        -- apply one_face_append. right. now exists y.
    + intros (word & (u & v & u_def & v_def & ->) & faces).
      apply one_face_append in faces as [(u' & changed & ->)|(v' & changed & ->)].
      * left. exists u', v. split; [|now split].
        apply IHe1. now exists u.
      * right. exists u, v'. split; [exact u_def|].
        split; [|reflexivity]. apply IHe2. now exists v.
Qed.

Lemma dedup_spec xs a : In a (dedup xs) <-> In a xs.
Proof.
  induction xs as [|x xs IH]; simpl; [tauto|].
  destruct (tuple_member x xs) eqn:member; [|simpl; tauto].
  rewrite IH. apply tuple_member_spec in member.
  split; [tauto|intros [->|found]; assumption].
Qed.

Fixpoint symbolic_close n cs e :=
  match n with
  | 0 => e
  | S m => symbolic_close m cs (combine e (symbolic_faces cs e))
  end.

Lemma symbolic_close_spec n cs e xs :
  represents e xs -> represents (symbolic_close n cs e) (close_faces n cs xs).
Proof.
  revert e xs. induction n as [|n IH]; intros e xs same; [exact same|].
  cbn [symbolic_close close_faces].
  apply IH. intros w.
  rewrite combine_spec, dedup_spec, in_app_iff, in_flat_map.
  cbn [denotes]. rewrite symbolic_faces_spec, (same w). split.
  - intros [present|(u & present & face)]; [now left|right].
    exists u. split; [now apply same | now apply one_face_spec].
  - intros [present|(u & present & face)]; [now left|right].
    exists u. split; [now apply same | now apply one_face_spec].
Qed.

Definition symbolic_down {K} (G : Ctx K) e :=
  symbolic_close (tensor_dim (homs G)) (cells G) e.

Lemma symbolic_down_spec {K} (G : Ctx K) e xs :
  represents e xs -> represents (symbolic_down G e) (down G xs).
Proof.
  intros same. unfold symbolic_down, down. apply symbolic_close_spec.
  intros w. now rewrite dedup_spec.
Qed.

Lemma symbolic_compare_spec e f xs ys :
  represents e xs -> represents f ys ->
  symbolic_equal e f = support_eqb xs ys.
Proof.
  intros left right. apply Bool.eq_true_iff_eq.
  rewrite symbolic_equal_spec, support_eqb_spec.
  split; intros same w; [rewrite <- (left w), <- (right w) | rewrite (left w), (right w)]; apply same.
Qed.

Fixpoint inhabited_expression e :=
  match e with
  | zero => false
  | epsilon | literal _ => true
  | union l r => inhabited_expression l || inhabited_expression r
  | product l r => inhabited_expression l && inhabited_expression r
  end.

Lemma inhabited_expression_spec e : inhabited_expression e = true <-> exists w, denotes e w.
Proof.
  induction e; simpl.
  - split; [discriminate|firstorder].
  - now split; [intros _; exists []|].
  - now split; [intros _; exists [n]|].
  - rewrite orb_true_iff, IHe1, IHe2. firstorder.
  - rewrite andb_true_iff, IHe1, IHe2. split.
    + intros [(u & l) (v & r)]. exists (u ++ v), u, v. now repeat split.
    + intros (w & u & v & l & r & _). split; [now exists u|now exists v].
Qed.

Fixpoint symbolic_uses a e :=
  match e with
  | zero | epsilon => false
  | literal b => Nat.eqb a b
  | union l r => symbolic_uses a l || symbolic_uses a r
  | product l r =>
      (symbolic_uses a l && inhabited_expression r) ||
      (inhabited_expression l && symbolic_uses a r)
  end.

Lemma symbolic_uses_spec a e :
  symbolic_uses a e = true <-> exists w, denotes e w /\ In a w.
Proof.
  induction e; simpl.
  - split; [discriminate|firstorder].
  - split; [discriminate|intros (w & -> & no); contradiction].
  - rewrite Nat.eqb_eq. split.
    + intros ->. exists [n]. now split; [reflexivity|left].
    + intros (w & -> & [->|no]); [reflexivity|contradiction].
  - rewrite orb_true_iff, IHe1, IHe2. firstorder.
  - rewrite orb_true_iff, !andb_true_iff, IHe1, IHe2, !inhabited_expression_spec.
    split.
    + intros [((u & left & used) & v & right)|((u & left) & v & right & used)].
      * exists (u ++ v). split; [now exists u, v|apply in_or_app; now left].
      * exists (u ++ v). split; [now exists u, v|apply in_or_app; now right].
    + intros (w & (u & v & left & right & ->) & used).
      apply in_app_or in used as [used|used].
      * left. split; [now exists u|now exists v].
      * right. split; [now exists u|now exists v].
Qed.

Definition symbolic_var_full {K} (G : Ctx K) e :=
  let os := objects G in
  forallb (fun v => existsb (Nat.eqb v) os || symbolic_uses v e)
    (seq 0 (Nat.max 1 (len G))).

Lemma symbolic_var_full_spec {K} (G : Ctx K) e xs :
  represents e xs -> symbolic_var_full G e = variable_full G xs.
Proof.
  intros same. unfold symbolic_var_full, variable_full.
  assert (at_level : forall v, symbolic_uses v e = uses_variable v xs).
  { intros v. apply Bool.eq_true_iff_eq.
  rewrite symbolic_uses_spec, uses_variable_spec.
  split; intros (w & present & used); exists w; split;
    try first [apply same; exact present | exact used]. }
  induction (seq 0 (Nat.max 1 (len G))); simpl; [reflexivity|].
  now rewrite at_level, IHl.
Qed.

Definition symbolic_coherence {K} (G : Ctx K) (A : Ty K) e f :=
  ends_ok G A &&
  let se := symbolic_down G e in
  let sf := symbolic_down G f in
  symbolic_equal se sf && (symbolic_var_full G se && symbolic_var_full G sf).

Lemma symbolic_coherence_spec {K} (G : Ctx K) A e f st su :
  represents e st -> represents f su ->
  symbolic_coherence G A e f = coherence_case G A st su.
Proof.
  intros left right. unfold symbolic_coherence, coherence_case.
  pose proof (symbolic_down_spec G e st left) as src.
  pose proof (symbolic_down_spec G f su right) as tgt.
  now rewrite (symbolic_compare_spec _ _ _ _ src tgt),
    (symbolic_var_full_spec G _ _ src), (symbolic_var_full_spec G _ _ tgt).
Qed.
