(* Compare a projected field pair with a native witness over the prescribed path. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution ConstantResultComposition DependentPairApplication DependentPairEvaluation
  DependentPointPair Presupposition DiagonalComparedFields EqualityPathTransport EqualityPointElimination RelativeProjectedTowerInstance
  RelativeProjectedTowerJudgments RelativeProjectedTowerStep RelativeProjectedTowerSyntax ResultTypeFormation
  UnaryPostCongruence UnaryPostWhiskSyntax UnaryPostWhiskTemplate.
Import ListNotations.

Section Compare.
Context (Sigma : list opaque) (Gamma : list ty).
Context (W X B p D d : tm) (level : relative_projected_level).
Local Definition H := relative_raw_hom level.
Local Definition Raw := ty_of H.
Local Definition A := RelativeProjectedTowerSyntax.A D d level.
Local Definition C := RelativeProjectedTowerSyntax.C W X level.
Local Definition R := RelativeProjectedTowerSyntax.R W X B p level.
Local Definition native := RelativeProjectedTowerSyntax.native D d level.
Local Definition F := UnaryPostCongruence.F W X D d (faces H).

Definition relative_projected_pair_at q : Prop :=
  exists e r, derivable Sigma (j_tm Gamma e (C[^ [q]])) /\ derivable Sigma (j_tm Gamma r (R[^ [e;q]])).

Definition relative_projected_native_at q : Prop :=
  exists t over, derivable Sigma (j_tm Gamma t Raw) /\ derivable Sigma (j_tm Gamma over (eqT A (native t) q)).

Theorem relative_projected_pair_native_iff q :
  definitions_ok Sigma ->
  relative_projected_level_typed Sigma Gamma W X B p D d level ->
  relative_projected_level_reflection Sigma Gamma W X B p D d level ->
  derivable Sigma (j_tm Gamma W star) ->
  derivable Sigma (j_tm Gamma X star) ->
  derivable Sigma (j_tm Gamma D star) ->
  derivable Sigma (j_tm Gamma d (mapT X D)) ->
  derivable Sigma (j_tm Gamma q A) ->
  relative_projected_pair_at q <-> relative_projected_native_at q.
Proof.
  intros checked typed (G & unit & eta & G_t & _ & eta_t) Wt Xt Dt dt qt.
  pose proof (relative_level_posted_formed Sigma Gamma W X B p D d level typed) as At.
  pose proof (relative_level_open_over_formed Sigma Gamma W X B p D d level typed) as Rt.
  pose proof (relative_level_open_formed Sigma Gamma W X B p D d level typed) as Ct.
  change (derivable Sigma (j_ty Gamma A)) in At.
  change (derivable Sigma (j_ty (A :: Gamma) C)) in Ct.
  change (derivable Sigma (j_ty (C :: A :: Gamma) R)) in Rt.
  pose proof (relative_level_raw_shape Sigma Gamma W X B p D d level typed) as H_shape. fold H in H_shape.
  assert (F_at : forall t, F[! [t]] = native t).
  { intro t. unfold F,native,RelativeProjectedTowerSyntax.native.
    rewrite UnaryPostCongruence.body_at. exact (f_equal (fun K => term (postc (Cel K t) D d)) (eq_sym H_shape)). }
  assert (A_shape : exists T u v, A = cell Eq 1 T u v).
  { unfold A,RelativeProjectedTowerSyntax.A,RelativeProjectedTowerSyntax.H. fold H. rewrite H_shape.
    pose proof (relative_level_raw_nonempty Sigma Gamma W X B p D d level typed) as positive. fold H in positive.
    pose proof (relative_level_raw_faces Sigma Gamma W X B p D d level typed) as all. fold H in all.
    destruct (faces H) as [|[[k u] v] prefix] using rev_ind; [contradiction|].
    apply Forall_app in all as [_ end_faces]. inversion end_faces as [|? ? same _]. cbn in same. subst k.
    change (exists T l r, ty_of (unary_post_result_hom D d
      (with_face (Hom (Some ([W],X)) 1 prefix) Eq u v)) = cell Eq 1 T l r).
    rewrite unary_post_result_type_snoc. eexists _,_,_. reflexivity. }
  assert (A_eq : forall u v, eqT A u v = cell Eq 1 A u v).
  { destruct A_shape as (T & u & v & same). rewrite same in At |- *.
    intros. exact (formed_higher_equality_type _ _ _ _ _ _ _ _ At). }
  assert (gap : derivable Sigma (j_side (s_gap Eq 1 A))).
  { destruct A_shape as (T & u & v & ->). eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
  split.
  - intros (e & r & et & rt).
    set (t := G[! [q]]).
    assert (tt : derivable Sigma (j_tm Gamma t Raw)).
    { exact (constant_body_instance Sigma Gamma A Raw G q checked G_t qt). }
    pose proof (relative_projected_level_native_typed Sigma Gamma W X B p D d level t
      checked typed Wt Xt Dt dt tt) as nt.
    change (derivable Sigma (j_tm Gamma (native t) A)) in nt.
    change (derivable Sigma (j_tm Gamma e (C[^ [q]]))) in et.
    change (derivable Sigma (j_tm Gamma r (R[^ [e;q]]))) in rt.
    set (body := eqT (wk_ty 1 A) (var 0) (compose_open_terms F G)).
    change (derivable Sigma (j_tm (R :: C :: A :: Gamma) eta (wk_ty 2 body))) in eta_t.
    pose proof (dependent_pair_at_point_typed A C R body eta q Sigma Gamma checked eta_t qt) as partial.
    assert (value : body[^ [q]] = eqT A q (native t)).
    { unfold body. rewrite subst_eqT, EqualityPointElimination.substitute_at_one_weakening, compose_open_terms_instance, F_at.
      reflexivity. }
    change (derivable Sigma (j_tm (dependent_pair_over_at_point R q :: C[^ [q]] :: Gamma)
      (dependent_pair_at_point eta q) (wk_ty 2 (body[^ [q]])))) in partial.
    rewrite value in partial.
    rewrite <- dependent_pair_over_at_point_type in rt.
    pose proof (dependent_pair_apply_typed (C[^ [q]]) (dependent_pair_over_at_point R q) (dependent_pair_at_point eta q)
      Sigma Gamma (eqT A q (native t)) e r checked partial et rt) as forward.
    rewrite A_eq in forward.
    assert (native_id : derivable Sigma (j_tm Gamma (reflT A (native t)) (eqT A (native t) (native t)))).
    { destruct A_shape as (T & u & v & same). rewrite same in At,nt |- *.
      exact (formed_higher_reflexivity_typed _ _ _ _ _ _ _ At nt). }
    rewrite A_eq in native_id.
    pose proof (equality_path_rebase_typed Sigma Gamma false 1 A (native t) (native t) q
      (reflT A (native t)) _ checked At gap nt nt qt native_id forward) as backward.
    rewrite <- A_eq in backward. exists t. eexists; exact (conj tt backward).
  - intros (t & comparison & tt & compare_t).
    pose proof (relative_projected_level_native_typed Sigma Gamma W X B p D d level t
      checked typed Wt Xt Dt dt tt) as nt.
    destruct (relative_projected_level_canonical_at Sigma Gamma W X B p D d level t checked typed tt) as [e_t r_t].
    change (derivable Sigma (j_tm Gamma (RelativeProjectedTowerSyntax.first level t) (C[^ [native t]]))) in e_t.
    change (derivable Sigma (j_tm Gamma (RelativeProjectedTowerSyntax.over level t)
      (R[^ [RelativeProjectedTowerSyntax.first level t;native t]]))) in r_t.
    change (derivable Sigma (j_tm Gamma comparison (eqT A (native t) q))) in compare_t.
    assert (C_shape : exists T u v, C[^ [native t]] = cell Eq 1 T u v).
    { unfold C,RelativeProjectedTowerSyntax.C. rewrite <- ty_of_substitution.
      change (exists T u v, ty_of (RelativeProjectedTowerSyntax.lower_hom W X D d level t) = cell Eq 1 T u v).
      destruct (relative_projected_level_lower_shape W X D d level t) as (prefix & u & v & ->).
      rewrite ReflexivityTemplate.reflexivity_type_add_face. eexists _,_,_. reflexivity. }
    assert (C_gap : derivable Sigma (j_side (s_gap Eq 1 (C[^ [native t]])))).
    { destruct C_shape as (T & u & v & ->). eapply derive; [apply r_side|constructor]; split; [discriminate|reflexivity]. }
    assert (C_eq : forall u v, eqT (C[^ [native t]]) u v = cell Eq 1 (C[^ [native t]]) u v).
    { destruct C_shape as (T & u & v & same). rewrite same in e_t |- *. intros.
      exact (formed_higher_equality_type _ _ _ _ _ _ _ _ (Logic.proj2 (term_presupposition _ _ _ _ checked e_t))). }
    assert (C_cells : C <> star).
    { unfold C,RelativeProjectedTowerSyntax.C,relative_open_hom. rewrite ReflexivityTemplate.reflexivity_type_add_face. discriminate. }
    assert (R_cells : R <> star).
    { unfold R,RelativeProjectedTowerSyntax.R,diagonal_compared_over,eqT. discriminate. }
    rewrite A_eq in compare_t.
    destruct (dependent_point_pair_typed 1 A C R (native t)
      (RelativeProjectedTowerSyntax.first level t) (RelativeProjectedTowerSyntax.over level t) Sigma Gamma q comparison
      checked At Ct Rt nt e_t r_t qt compare_t gap C_gap C_eq C_cells R_cells) as [f_t o_t].
    eexists _,_. exact (conj f_t o_t).
Qed.
End Compare.
