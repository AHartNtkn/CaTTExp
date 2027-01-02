(* Both projections of the first directed-arrow return along the actual coordinate βs. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import FibrationUnaryWhiskering ProductProjectionTyping Presupposition
  PullbackLiftTotalArrow PostedCanonicalCylinderPath ResidualFormation ResultTypeFormation.
From CaTTExp.Derived Require Import ChiRightCoordinatePostcomposition PostedLiftReturnBridge PullbackChiBaseSquares
  PullbackChiRightFirstBaseReturn PullbackChiRightOriginalTotalReturn PullbackChiRightFields
  PullbackChiLeftProjection PullbackChiInverse PullbackChiRightProjection PullbackChiRoundtripCoordinates RightBaseFactorReturn.
Module Raw := PullbackChiRoundtripCoordinates.
Module Project := PullbackChiRightProjection.
Local Opaque thenm postc glue pre.
Section Projections.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition W := Project.W v s S X t G.
Local Definition U := Project.U S X t G.
Local Definition E := Project.E G.
Local Definition V := Project.V v s S X t G.
Local Definition h := Project.h v s S X t G.
Local Definition u := Project.u v s S X t G.
Local Definition a := thenm W V U h u.
Local Definition b := Project.z v s S X t G.
Local Definition m := Project.m v s S X t G.
Local Definition f := thenm W (Raw.A v s S X t G) W (Raw.g v s S X t G) (Raw.f v s S X t G).
Local Definition l := post_chi_coordinate W W V U f h u h (pullback_chi_roundtrip_coordinate v s S X t G false true).
Local Definition r := pullback_chi_roundtrip_coordinate v s S X t G false false.
Local Definition X' (total : bool) := if total then E else S.
Local Definition p' (total : bool) := if total then Project.e S X t G else Project.q S X t G.
Local Definition compare (total : bool) := if total then pullback_chi_right_original_total_return v s S X t G
  else pullback_chi_right_first_base_return v s S X t G.

Definition pullback_chi_right_arrow_return_projection total :=
  posted_lift_return_bridge v s W W U (X' total) f (p' total) a b a b l r m m (compare total).
Definition pullback_chi_right_arrow_return_projection_type total :=
  posted_lift_return_bridge_type v s W W U (X' total) f (p' total) a b a b l r m m.
Local Definition a' := thenm W W U f a.
Local Definition b' := thenm W W U f b.
Local Definition before := pre_lift_cell v s W W U f a b m.
Local Definition after := PullbackLiftTotalArrow.move_lift_leg v s W U a b a' b' l r m.

Definition pullback_chi_right_cylinder_return_projection total :=
  posted_canonical_cylinder_path v s W U (X' total) a' b' before after (p' total)
    (pullback_chi_right_arrow_return_projection total).
Definition pullback_chi_right_cylinder_return_projection_type total :=
  posted_canonical_cylinder_path_type v s W U (X' total) a' b' before after (p' total).

Local Lemma right_return_projections_typed total Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_right_arrow_return_projection total) (pullback_chi_right_arrow_return_projection_type total)) /\
  derivable Σ (j_tm Γ (pullback_chi_right_cylinder_return_projection total) (pullback_chi_right_cylinder_return_projection_type total)).
Proof.
  intros registry St Xt tt family.
  destruct (pullback_chi_right_fields_typed v s S X t G Σ Γ registry St Xt tt family) as (Wt & ht & bt & mt & _).
  destruct (Project.right_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Et & _ & _ & _ & _ & Vt & ut & _).
  destruct (PullbackChiLeftProjection.pullback_chi_left_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Ut & _ & _ & _ & _ & et & _).
  destruct (PullbackChiBaseSquares.pulled_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (_ & qt & _).
  pose proof (pullback_chi_inverse_typed v s S X t G Σ Γ registry St Xt tt family) as it.
  pose proof (pulled_chi_forward_typed Σ Γ v s S X t G registry St Xt tt family) as ft.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] (Raw.A v s S X t G))
    (Logic.proj2 (term_presupposition _ _ _ _ registry it))) as (_ & Jt & _).
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Jt Wt it ft) as composite_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Vt Ut ht ut) as atype.
  pose proof (pullback_chi_roundtrip_coordinate_typed v s S X t G Σ Γ false true registry St Xt tt family) as ht_return.
  pose proof (pullback_chi_roundtrip_coordinate_typed v s S X t G Σ Γ false false registry St Xt tt family) as r_t.
  pose proof (RightBaseFactorReturn.posted_coordinate_typed Σ Γ W W V U f h u h _
    registry Wt Wt Vt Ut composite_t ht ut ht ht_return) as l_t.
  assert (leg : derivable Σ (j_tm Γ (p' total) (mapT U (X' total)))) by (unfold p', X'; destruct total; assumption).
  assert (env : derivable Σ (j_tm Γ (X' total) star)) by (unfold X'; destruct total; assumption).
  assert (cmp_t : derivable Σ (j_tm Γ (compare total)
    (eqT (arrv v s W (X' total) (PostedLiftReturnBridge.nested W W U (X' total) f (p' total) a)
      (PostedLiftReturnBridge.nested W W U (X' total) f (p' total) b))
      (PostedLiftReturnBridge.arrow2 v s W W U (X' total) f (p' total) a b m)
      (PostedLiftReturnBridge.returned_on_nested v s W W U (X' total) f (p' total) a b a b l r m)))).
  { unfold X', p', compare. destruct total.
    - exact (pullback_chi_right_original_total_return_typed v s S X t G Σ Γ registry St Xt tt family).
    - exact (pullback_chi_right_first_base_return_typed v s S X t G Σ Γ registry St Xt tt family). }
  pose proof (posted_lift_return_bridge_typed v s W W U (X' total) f (p' total) a b a b l r m m (compare total) Σ Γ
    registry Wt Wt Ut env composite_t leg atype bt atype bt l_t r_t mt mt cmp_t) as directed.
  split; [exact directed|].
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Wt Ut composite_t atype) as a't.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Wt Ut composite_t bt) as b't.
  pose proof (pre_lift_cell_typed Σ Γ v s W W U f a b m registry Wt Wt Ut composite_t atype bt mt) as before_t.
  pose proof (PullbackLiftTotalArrow.move_lift_leg_typed Σ Γ v s W U a b a' b' l r m Wt Ut atype bt a't b't l_t r_t mt) as after_t.
  exact (posted_canonical_cylinder_path_typed v s W U (X' total) a' b' before after (p' total)
    (pullback_chi_right_arrow_return_projection total) Σ Γ registry Wt Ut env a't b't before_t after_t leg directed).
Qed.

Theorem pullback_chi_right_arrow_return_projection_typed total Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_right_arrow_return_projection total) (pullback_chi_right_arrow_return_projection_type total)).
Proof.
  intros registry St Xt tt family.
  exact (Logic.proj1 (right_return_projections_typed total Σ Γ registry St Xt tt family)).
Qed.

Theorem pullback_chi_right_cylinder_return_projection_typed total Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_right_cylinder_return_projection total) (pullback_chi_right_cylinder_return_projection_type total)).
Proof.
  intros registry St Xt tt family.
  exact (Logic.proj2 (right_return_projections_typed total Σ Γ registry St Xt tt family)).
Qed.
End Projections.
