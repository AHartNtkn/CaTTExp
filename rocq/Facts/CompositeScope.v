(* Scope and dimension of composition along a specified face. *)
From CaTTExp.Kernel Require Import Named Scope.
From CaTTExp.Facts Require Import NamedScope ScopeTraversal WhiskScope.
Import ListNotations.

Definition scoped_cel n t := scoped_hom n (hom_of t) /\ scoped_tm n (term t).

Lemma generic_dimension o H : dim (generic o H) = dim H.
Proof.
  unfold dim at 1. cbn [generic faces].
  now rewrite length_map, length_combine, length_seq, Nat.min_id.
Qed.

Lemma upto_dimension i H : dim (upto i H) = Nat.min i (dim H).
Proof. apply length_firstn. Qed.

Lemma with_face_dimension H k t u : dim (with_face H k t u) = S (dim H).
Proof. unfold dim, with_face. cbn [faces]. rewrite length_app. cbn [length]. lia. Qed.

Lemma with_face_scope n H k t u :
  scoped_hom n H -> scoped_tm n t -> scoped_tm n u -> scoped_hom n (with_face H k t u).
Proof.
  intros [base boundary] scope_t scope_u. unfold scoped_hom. cbn [with_face base_of faces].
  rewrite scoped_all_app. cbn [scoped_all]. tauto.
Qed.

Lemma hom_face_scope n H m :
  m < dim H -> scoped_hom n H -> scoped_tm n (src H m) /\ scoped_tm n (tgt H m).
Proof.
  intros valid scoped.
  pose proof (nth_In (faces H) dface valid) as member.
  unfold src, tgt. destruct (nth m (faces H) dface) as [[k t] u].
  exact (scoped_hom_face n H k t u scoped member).
Qed.

Lemma replace_faces_dimension m H low up : dim (replace_faces m H low up) = dim H.
Proof.
  unfold dim at 1. cbn [replace_faces faces].
  now rewrite length_map, length_combine, length_seq, Nat.min_id.
Qed.

Local Lemma replace_faces_scope n m H low up :
  scoped_hom n H ->
  (let '(_,s,t) := low in scoped_tm n s /\ scoped_tm n t) ->
  (forall i s, m < i -> i < dim H -> scoped_tm n s -> scoped_tm n (up i s)) ->
  scoped_hom n (replace_faces m H low up).
Proof.
  intros hom_scope low_scope up_scope. split; [exact (Logic.proj1 hom_scope)|].
  cbn [replace_faces faces]. rewrite scoped_all_map. apply scoped_all_iff_Forall, Forall_forall.
  intros [i [[k s] t]] belongs.
  pose proof belongs as i_range. apply in_combine_l, in_seq in i_range.
  pose proof belongs as face_range. apply in_combine_r in face_range.
  destruct (scoped_hom_face n H k s t hom_scope face_range) as [left right].
  destruct (i <? m) eqn:before; [exact (conj left right)|].
  destruct (i =? m) eqn:same; [exact low_scope|].
  apply Nat.ltb_ge in before. apply Nat.eqb_neq in same.
  split; apply up_scope; try lia; assumption.
Qed.

Lemma cmp_fuel_dimension fuel after m t f :
  dim (hom_of (cmp_ fuel after m t f)) = dim (hom_of t).
Proof. destruct fuel; [reflexivity|apply replace_faces_dimension]. Qed.

Local Lemma composition_tail_levels H m F :
  let G := generic 0 H in let o := shape_size H in
  scoped_hom (o+2) F -> levels_scope o [ty_of G; ty_of (upto m G); ty_of F].
Proof.
  cbn zeta. intros F_scope [|[|[|i]]] A found.
  - injection found as <-. rewrite Nat.add_0_r. apply ty_of_scope, generic_hom_scope.
  - injection found as <-. apply ty_of_scope, scoped_upto.
    apply (scoped_hom_weaken_depth (shape_size H)); [lia|apply generic_hom_scope].
  - injection found as <-. now apply ty_of_scope.
  - destruct i; discriminate.
Qed.

Lemma cmp_fuel_scope fuel after m n t f :
  scoped_cel n t -> scoped_cel n f ->
  m < dim (hom_of t) -> m < dim (hom_of f) ->
  scoped_cel n (cmp_ fuel after m t f).
Proof.
  revert after n t f. induction fuel as [|fuel IH]; intros after n [H t] f tc fc m_H m_f; [exact tc|].
  cbn [hom_of] in m_H.
  destruct tc as [H_scope t_scope]. destruct fc as [f_scope term_f].
  set (ends := fun H F =>
    let k := fst (fst (nth m (faces H) dface)) in
    if after then (k,src H m,tgt F m) else (k,src F m,tgt H m)).
  set (whole := fun H f => replace_faces m H (ends H (hom_of f))
    (fun i s => term (cmp_face (cmp_ fuel) after m i (Cel (upto i H) s) f))).
  assert (whole_scope : forall depth H f,
    scoped_hom depth H -> scoped_cel depth f ->
    m < dim H -> m < dim (hom_of f) -> scoped_hom depth (whole H f)).
  { intros depth U v U_scope v_scope m_U m_v. unfold whole. apply replace_faces_scope.
    - exact U_scope.
    - destruct (hom_face_scope depth U m m_U U_scope) as [src_U tgt_U].
      destruct (hom_face_scope depth (hom_of v) m m_v (Logic.proj1 v_scope)) as [src_v tgt_v].
      unfold ends. destruct after; now split.
    - intros i s after_m valid s_scope.
      assert (m_prefix : m < dim (upto i U)) by (rewrite upto_dimension; lia).
      assert (prefix_scope : scoped_cel depth (Cel (upto i U) s)) by
        (split; [now apply scoped_upto|exact s_scope]).
      unfold cmp_face. destruct after; [|destruct (i =? S m)].
      + exact (Logic.proj2 (IH true depth (Cel (upto i U) s) v prefix_scope v_scope m_prefix m_v)).
      + exact (Logic.proj2 (IH true depth v (Cel (upto i U) s) v_scope prefix_scope m_v m_prefix)).
      + exact (Logic.proj2 (IH false depth (Cel (upto i U) s) v prefix_scope v_scope m_prefix m_v)). }
  set (G := generic 0 H). set (o := shape_size H).
  assert (m_G : m < dim G) by (unfold G; now rewrite generic_dimension).
  assert (G_scope : scoped_hom o G) by apply generic_hom_scope.
  set (F := with_face (upto m G) (fst (fst (nth m (faces H) dface)))
    (if after then tgt G m else var (S o)) (if after then var (S o) else src G m)).
  assert (F_scope : scoped_hom (o+2) F).
  { pose proof (scoped_hom_weaken_depth o (o+2) G ltac:(lia) G_scope) as at_depth.
    destruct (hom_face_scope (o+2) G m m_G at_depth) as [source target].
    unfold F. apply with_face_scope; [now apply scoped_upto| |];
      destruct after; try assumption; cbn [scoped_tm]; lia. }
  change (scoped_hom n (whole H f) /\
    scoped_tm n (gencoh (generic_ctx 0 H ++ [ty_of G;ty_of (upto m G);ty_of F])
      (ty_of (whole G (Cel F (var (S (S o))))))
      (shape_args H ++ [t; if after then tgt (hom_of f) m else src (hom_of f) m; term f]))).
  split; [now apply whole_scope|].
  apply gencoh_scope.
  - apply levels_scope_app; [apply generic_ctx_levels|]. rewrite generic_ctx_length, Nat.add_0_l.
    now apply (composition_tail_levels H m F).
  - rewrite length_app, generic_ctx_length. cbn [length]. fold o.
    apply ty_of_scope, whole_scope; [| |exact m_G|].
    + apply (scoped_hom_weaken_depth o); [lia|exact G_scope].
    + split; [apply (scoped_hom_weaken_depth (o+2)); [lia|exact F_scope]|cbn [term scoped_tm]; lia].
    + cbn [hom_of]. unfold F. rewrite with_face_dimension, upto_dimension. lia.
  - apply scoped_all_app. split; [now apply scoped_shape_arguments|].
    destruct (hom_face_scope n (hom_of f) m m_f f_scope) as [source target].
    cbn [scoped_all]. destruct after; tauto.
Qed.

Lemma cmp_scope m n t f :
  scoped_cel n t -> scoped_cel n f ->
  m < dim (hom_of t) -> m < dim (hom_of f) ->
  scoped_cel n (cmp m t f).
Proof. apply cmp_fuel_scope. Qed.

Lemma cmp_dimension m t f :
  dim (hom_of (cmp m t f)) = dim (hom_of t).
Proof. apply cmp_fuel_dimension. Qed.

Lemma pcmp_scope m n f t :
  scoped_cel n f -> scoped_cel n t ->
  m < dim (hom_of f) -> m < dim (hom_of t) ->
  scoped_cel n (pcmp m f t).
Proof.
  unfold pcmp. destruct (dim (hom_of t) =? S m); [apply cmp_scope|].
  intros f_scope t_scope f_dim t_dim. now apply cmp_fuel_scope.
Qed.
