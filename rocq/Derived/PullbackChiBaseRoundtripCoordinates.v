(* The two actual triangles on the two coordinates of its base readout. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import Presupposition ResidualFormation ResultTypeFormation.
From CaTTExp.Derived Require Import BaseRoundtripCoordinatePasting ChiBaseTriangleProjection
  PullbackChiBaseSquareCoordinates PullbackChiBaseSquares.

Module Base := PullbackChiBaseSquares.
Module Square := PullbackChiBaseSquareCoordinates.

Local Opaque thenm postc pre pull_sg glue.
Section Roundtrip.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Context (forward first : bool).
Local Definition W := Square.W v s S X t G forward.
Local Definition J := Square.J v s S X t G forward.
Local Definition B := gen (Base.B v s S X t G) 0.
Local Definition C := Square.C v s S X t G first.
Local Definition p := Square.p v s S X t G first.
Local Definition inv := Square.k v s S X t G forward.
Local Definition fwd := Square.k v s S X t G (negb forward).
Local Definition right := Square.f2 v s S X t G forward.
Local Definition left := Square.f1 v s S X t G forward.
Local Definition z := Square.g0 v s S X t G forward first.
Local Definition y := Square.g1 v s S X t G forward first.
Local Definition zr := Square.e2 v s S X t G forward first.
Local Definition yl := Square.e1 v s S X t G forward first.
Local Definition ib := if forward then pullback_chi_forward_base_square v s S X t G
  else pullback_chi_inverse_base_square v s S X t G.
Local Definition fb := if forward then pullback_chi_inverse_base_square v s S X t G
  else pullback_chi_forward_base_square v s S X t G.
Local Definition ic := Square.ng v s S X t G forward first.
Local Definition fc := Square.ng v s S X t G (negb forward) first.
Local Definition i_natural := pullback_chi_base_square_coordinate v s S X t G forward first.
Local Definition f_natural := pullback_chi_base_square_coordinate v s S X t G (negb forward) first.
Local Definition i_square :=
  relative_final_path_comparison W J B C inv p right left z y zr yl ib ic i_natural.
Local Definition f_square :=
  relative_final_path_comparison J W B C fwd p left right y z yl zr fb fc f_natural.

Definition pullback_chi_base_roundtrip_coordinate :=
  base_roundtrip_coordinate W J W B C inv fwd right left right p z y z ib fb ic fc zr zr yl i_square f_square.
Definition pullback_chi_base_roundtrip_coordinate_type :=
  base_roundtrip_coordinate_type W J W B C inv fwd right left right p z y z ib fb ic fc zr zr.

Theorem pullback_chi_base_roundtrip_coordinate_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_base_roundtrip_coordinate pullback_chi_base_roundtrip_coordinate_type).
Proof.
  intros registry St Xt tt family.
  destruct (base_square_coordinate_inputs v s S X t G forward first Σ Γ registry St Xt tt family)
    as (Wt & Jt & Bt & Ct & invt & pt & _ & lt & rt & zt & yt & _ & ylt & zrt & _ & ict & _).
  destruct (base_square_coordinate_inputs v s S X t G (negb forward) first Σ Γ registry St Xt tt family)
    as (_ & _ & _ & _ & fwdt & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & fct & _).
  pose proof (pullback_chi_inverse_base_square_typed v s S X t G Σ Γ registry St Xt tt family) as inverse.
  pose proof (pullback_chi_forward_base_square_typed v s S X t G Σ Γ registry St Xt tt family) as forward_t.
  assert (ibt : derivable Σ (j_tm Γ ib (eqm W B (thenm W J B inv left) right))).
  { unfold ib, inv, left, right, W, J. destruct forward; assumption. }
  assert (fbt : derivable Σ (j_tm Γ fb (eqm J B (thenm J W B fwd right) left))).
  { unfold fb, fwd, left, right, W, J. destruct forward; assumption. }
  pose proof (pullback_chi_base_square_coordinate_typed v s S X t G forward first Σ Γ registry St Xt tt family) as i_nat.
  pose proof (pullback_chi_base_square_coordinate_typed v s S X t G (negb forward) first Σ Γ registry St Xt tt family)
    as f_nat.
  assert (fwd_typed : derivable Σ (j_tm Γ fwd (mapT J W))).
  { unfold fwd, W, J in *. destruct forward; exact fwdt. }
  assert (fc_typed : derivable Σ (j_tm Γ fc (eqm J C (thenm J W C fwd z) y))).
  { unfold fc, J, W, fwd, z, y, C in *. destruct forward; exact fct. }
  assert (i_shape : pullback_chi_base_square_coordinate_type v s S X t G forward first =
    LastRelativeMapEquationSyntax.relative_map_equation_naturality_type W J B C inv p right left z y zr yl ib ic).
  { unfold W, J, B, C, inv, p, right, left, z, y, zr, yl, ib, ic. now destruct forward. }
  assert (f_shape : pullback_chi_base_square_coordinate_type v s S X t G (negb forward) first =
    LastRelativeMapEquationSyntax.relative_map_equation_naturality_type J W B C fwd p left right y z yl zr fb fc).
  { unfold W, J, B, C, fwd, p, right, left, z, y, zr, yl, fb, fc. now destruct forward. }
  rewrite i_shape in i_nat. rewrite f_shape in f_nat.
  pose proof (relative_final_path_comparison_typed Σ Γ W J B C inv p right left z y zr yl ib ic i_natural
    registry Wt Jt Bt Ct invt pt lt zt yt ylt ict i_nat) as it.
  pose proof (relative_final_path_comparison_typed Σ Γ J W B C fwd p left right y z yl zr fb fc f_natural
    registry Jt Wt Bt Ct fwd_typed pt rt yt zt zrt fc_typed f_nat) as ft.
  exact (base_roundtrip_coordinate_typed Σ Γ W J W B C inv fwd right left right p z y z ib fb ic fc zr zr yl
    i_square f_square Wt Jt Wt Bt Ct invt fwd_typed rt lt rt pt zt yt zt ibt fbt ict fc_typed zrt zrt ylt it ft).
Qed.
End Roundtrip.
