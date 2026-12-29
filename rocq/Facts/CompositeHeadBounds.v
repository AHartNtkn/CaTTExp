(* Computed compositions use only the heads of the composed cells. *)
From CaTTExp.Kernel Require Import Named.
From CaTTExp.Facts Require Import OperationHeadBounds NamedHeadBounds.

Lemma bounded_face_nth n H j : bounded_hom n H -> bounded_face n (nth j (faces H) dface).
Proof.
  intros [_ [_ all]].
  destruct (Nat.lt_ge_cases j (length (faces H))) as [within|outside].
  - rewrite Forall_forall in all. apply all. now apply nth_In.
  - rewrite nth_overflow by exact outside. split; apply bounded_var.
Qed.

Lemma source_head_bound n H j : bounded_hom n H -> term_head_bound (src H j) <= n.
Proof. intro bound. exact (Logic.proj1 (bounded_face_nth n H j bound)). Qed.

Lemma target_head_bound n H j : bounded_hom n H -> term_head_bound (tgt H j) <= n.
Proof. intro bound. exact (Logic.proj2 (bounded_face_nth n H j bound)). Qed.

Lemma bounded_selected_face n H j b :
  bounded_hom n H -> bounded_cel n (face b j H).
Proof.
  intro bound. split; [now apply bounded_upto|].
  destruct b; [now apply target_head_bound|now apply source_head_bound].
Qed.

Local Lemma bounded_replace_faces n m H low up :
  bounded_hom n H -> bounded_face n low ->
  (forall i s, term_head_bound s <= n -> term_head_bound (up i s) <= n) ->
  bounded_hom n (replace_faces m H low up).
Proof.
  intros [sources [target all]] low_bound transformed. split; [exact sources|].
  split; [exact target|].
  cbn [replace_faces faces].
  apply Forall_map, Forall_forall. intros [i [[k s] t]] member.
  apply in_combine_r in member. rewrite Forall_forall in all.
  pose proof (all _ member) as local. cbn [fst snd].
  destruct (i <? m); [exact local|]. destruct (i =? m); [exact low_bound|].
  destruct local as [left right]. split; now apply transformed.
Qed.

Lemma bounded_cmp_fuel n fuel after m t f :
  bounded_cel n t -> bounded_cel n f -> bounded_cel n (cmp_ fuel after m t f).
Proof.
  revert after m t f. induction fuel as [|fuel IH]; intros after m [H t] [K f] left right; [exact left|].
  destruct left as [shape left]. destruct right as [F_shape right].
  cbn [cmp_ hom_of term]. cbv zeta.
  assert (whole : forall H f, bounded_hom n H -> bounded_cel n f ->
    bounded_hom n (replace_faces m H
      (let k := fst (fst (nth m (faces H) dface)) in
        if after then (k, src H m, tgt (hom_of f) m) else (k, src (hom_of f) m, tgt H m))
      (fun i s => term (cmp_face (cmp_ fuel) after m i (Cel (upto i H) s) f)))).
  { intros B z B_bound z_bound. destruct z_bound as [z_shape z_term].
    apply bounded_replace_faces; [exact B_bound| |].
    - destruct after; split; solve [now apply source_head_bound | now apply target_head_bound].
    - intros i s s_bound.
      assert (arg : bounded_cel n (Cel (upto i B) s)) by (split; [now apply bounded_upto|exact s_bound]).
      assert (other : bounded_cel n z) by now split.
      unfold cmp_face. destruct after.
      + exact (Logic.proj2 (IH true m (Cel (upto i B) s) z arg other)).
      + destruct (i =? S m).
        * exact (Logic.proj2 (IH true m z (Cel (upto i B) s) other arg)).
        * exact (Logic.proj2 (IH false m (Cel (upto i B) s) z arg other)). }
  pose (G := generic 0 H).
  pose proof (bounded_generic n 0 H) as G_bound.
  pose (F := with_face (upto m G) (fst (fst (nth m (faces H) dface)))
    (if after then tgt G m else var (S (shape_size H)))
    (if after then var (S (shape_size H)) else src G m)).
  assert (F_bound : bounded_hom n F).
  { unfold F. apply bounded_with_face.
    - now apply bounded_upto.
    - destruct after; [now apply target_head_bound|apply bounded_var].
    - destruct after; [apply bounded_var|now apply source_head_bound]. }
  split.
  - exact (whole H (Cel K f) shape (conj F_shape right)).
  - apply bounded_gencoh.
    + apply Forall_app. split; [apply bounded_generic_ctx|].
      constructor; [now apply bounded_ty_of|].
      constructor; [apply bounded_ty_of; now apply bounded_upto|].
      constructor; [now apply bounded_ty_of|constructor].
    + apply bounded_ty_of.
      exact (whole G (Cel F (var (S (S (shape_size H))))) G_bound
        (conj F_bound (bounded_var n (S (S (shape_size H)))))).
    + apply Forall_app. split; [now apply bounded_shape_args|].
      constructor; [exact left|]. constructor.
      * destruct after; [now apply target_head_bound|now apply source_head_bound].
      * now constructor.
Qed.

Lemma bounded_cmp n m t f :
  bounded_cel n t -> bounded_cel n f -> bounded_cel n (cmp m t f).
Proof. apply bounded_cmp_fuel. Qed.

Lemma bounded_pcmp n m f t :
  bounded_cel n f -> bounded_cel n t -> bounded_cel n (pcmp m f t).
Proof.
  intros left right. unfold pcmp.
  destruct (dim (hom_of t) =? S m); [now apply bounded_cmp|now apply bounded_cmp_fuel].
Qed.

Lemma bounded_seqc n t f :
  bounded_cel n t -> bounded_cel n f -> bounded_cel n (seqc t f).
Proof. apply bounded_cmp. Qed.
