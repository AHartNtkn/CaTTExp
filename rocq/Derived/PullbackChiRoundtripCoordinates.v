(* The two round trips fix both map coordinates of their cones. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import Presupposition ProductProjectionTyping PullbackChiFrame ResidualFormation
  ResultTypeFormation RoundtripReadback.
From CaTTExp.Derived Require Import ChiConeStructures ChiLeftCoordinates ChiRightCoordinate ChiRightRestrictionTotalCoordinate
  PullbackChiBaseSquares PullbackChiInverse PullbackChiLeftProjection PullbackChiRightFields.
Import ListNotations.

Local Opaque thenm pull_sg.
Section Roundtrip.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition U := PullbackChiFrame.U S X t G.
Local Definition q := PullbackChiFrame.q S X t G.
Local Definition V := PullbackChiFrame.V v s S X t G.
Local Definition u := PullbackChiFrame.u v s S X t G.
Local Definition a := PullbackChiFrame.target v s S X t G.
Local Definition ell := PullbackChiFrame.lift v s S X t G.
Local Definition L := pulled_chi_left v s S X t G.
Local Definition R := pulled_chi_right v s S X t G.
Local Definition A := gen L 0.
Local Definition B := gen R 0.
Local Definition f := pulled_chi_forward v s S X t G.
Local Definition g := pullback_chi_inverse v s S X t G.
Local Definition target (comma_coordinate : bool) := if comma_coordinate then V else U.
Local Definition index (comma_coordinate : bool) := if comma_coordinate then 1 else 2.
Local Definition p coordinate := gen L (index coordinate).
Local Definition r coordinate := gen R (index coordinate).
Local Definition hL := gen L 1.
Local Definition zL := gen L 2.
Local Definition hR := gen R 1.
Local Definition zR := gen R 2.
Local Definition args := chi_arguments v s U S q V u a ell.
Local Definition wR := pullback_chi_inverse_arrow v s S X t G.
Local Definition forward_coordinate (comma_coordinate : bool) :=
  if comma_coordinate then right_coordinate_beta v s U S q V u a ell A hL zL
    (nth 2 args (var 0)) (nth 1 args (var 0)) (nth 0 args (var 0))
  else right_total_beta v s U S q V u a ell A hL zL
    (nth 2 args (var 0)) (nth 1 args (var 0)) (nth 0 args (var 0)).
Local Definition inverse_coordinate coordinate := left_coordinate_beta v s U V a coordinate B hR zR wR.

Definition pullback_chi_roundtrip_coordinate (left_triangle coordinate : bool) :=
  if left_triangle then roundtrip_readback A B (target coordinate) f g (p coordinate) (r coordinate)
    (forward_coordinate coordinate) (inverse_coordinate coordinate)
  else roundtrip_readback B A (target coordinate) g f (r coordinate) (p coordinate)
    (inverse_coordinate coordinate) (forward_coordinate coordinate).

Definition pullback_chi_roundtrip_coordinate_type (left_triangle coordinate : bool) :=
  if left_triangle then eqm A (target coordinate)
    (thenm A A (target coordinate) (thenm A B A f g) (p coordinate)) (p coordinate)
  else eqm B (target coordinate)
    (thenm B B (target coordinate) (thenm B A B g f) (r coordinate)) (r coordinate).

Theorem pullback_chi_coordinate_betas_typed Σ Γ coordinate :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (forward_coordinate coordinate)
    (eqm A (target coordinate) (thenm A B (target coordinate) f (r coordinate)) (p coordinate))) /\
  derivable Σ (j_tm Γ (inverse_coordinate coordinate)
    (eqm B (target coordinate) (thenm B A (target coordinate) g (p coordinate)) (r coordinate))).
Proof.
  intros registry St Xt tt family.
  destruct (PullbackChiBaseSquares.pulled_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Ut & qt & Vt & ut & atype & ellt).
  pose proof (pullback_chi_inverse_typed v s S X t G Σ Γ registry St Xt tt family) as gt.
  destruct (chi_right_structure Σ Γ v s U S q V u a ell registry Ut St qt Vt ut atype ellt) as (signature & fields).
  pose proof (right_coordinate_beta_typed v s U S q V u a ell Σ Γ A hL zL
    (nth 2 args (var 0)) (nth 1 args (var 0)) (nth 0 args (var 0)) registry Vt signature fields) as f_comma.
  pose proof (right_total_beta_typed v s U S q V u a ell Σ Γ A hL zL
    (nth 2 args (var 0)) (nth 1 args (var 0)) (nth 0 args (var 0)) registry Ut signature fields) as f_total.
  destruct (left_lift_coordinate_pair_typed v s U V a Σ Γ B hR zR wR registry Vt Ut atype gt) as [g_comma g_total].
  assert (forward : derivable Σ (j_tm Γ (forward_coordinate coordinate)
    (eqm A (target coordinate) (thenm A B (target coordinate) f (r coordinate)) (p coordinate)))).
  { destruct coordinate; [exact f_comma|exact f_total]. }
  assert (backward : derivable Σ (j_tm Γ (inverse_coordinate coordinate)
    (eqm B (target coordinate) (thenm B A (target coordinate) g (p coordinate)) (r coordinate)))).
  { destruct coordinate; [exact g_comma|exact g_total]. }
  exact (conj forward backward).
Qed.

Theorem pullback_chi_roundtrip_coordinate_typed Σ Γ left_triangle coordinate :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_roundtrip_coordinate left_triangle coordinate)
    (pullback_chi_roundtrip_coordinate_type left_triangle coordinate)).
Proof.
  intros registry St Xt tt family.
  destruct (PullbackChiBaseSquares.pulled_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Ut & _ & Vt & _).
  pose proof (pulled_chi_forward_typed Σ Γ v s S X t G registry St Xt tt family) as ft.
  pose proof (pullback_chi_inverse_typed v s S X t G Σ Γ registry St Xt tt family) as gt.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [A] B)
    (Logic.proj2 (term_presupposition _ _ _ _ registry ft))) as (_ & Bt & As).
  pose proof (Forall_inv As) as At.
  destruct (pullback_chi_coordinate_betas_typed Σ Γ coordinate registry St Xt tt family) as [forward backward].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry forward)) as forward_ty.
  apply typed_cell_endpoints in forward_ty as [_ pt].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry backward)) as backward_ty.
  apply typed_cell_endpoints in backward_ty as [_ rt].
  assert (Ct : derivable Σ (j_tm Γ (target coordinate) star)).
  { destruct coordinate; assumption. }
  destruct left_triangle.
  - exact (roundtrip_readback_typed A B (target coordinate) f g (p coordinate) (r coordinate)
      (forward_coordinate coordinate) (inverse_coordinate coordinate) Σ Γ registry At Bt Ct ft gt pt rt forward backward).
  - exact (roundtrip_readback_typed B A (target coordinate) g f (r coordinate) (p coordinate)
      (inverse_coordinate coordinate) (forward_coordinate coordinate) Σ Γ registry Bt At Ct gt ft rt pt backward forward).
Qed.
End Roundtrip.
