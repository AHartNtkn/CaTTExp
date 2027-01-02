(* The actual right triangle on the two coordinates of its base readout. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import Presupposition ResidualFormation ResultTypeFormation.
From CaTTExp.Derived Require Import BaseRoundtripCoordinatePasting ChiBaseTriangleProjection
  PullbackChiBaseSquareCoordinates PullbackChiBaseSquares.

Module Base := PullbackChiBaseSquares.
Module Square := PullbackChiBaseSquareCoordinates.

Local Opaque thenm postc pre pull_sg glue.
Section Roundtrip.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Context (first : bool).
Local Definition W := Base.Wr v s S X t G.
Local Definition J := Base.Wl v s S X t G.
Local Definition B := gen (Base.B v s S X t G) 0.
Local Definition C := Square.C v s S X t G first.
Local Definition p := Square.p v s S X t G first.
Local Definition inv := Base.inv v s S X t G.
Local Definition fwd := Base.chi v s S X t G.
Local Definition right := Base.right_readback v s S X t G.
Local Definition left := Base.left_readback v s S X t G.
Local Definition z := Square.g0 v s S X t G false first.
Local Definition y := Square.g0 v s S X t G true first.
Local Definition zr := Square.beta_R v s S X t G first.
Local Definition yl := Square.beta_L v s S X t G first.
Local Definition ib := pullback_chi_inverse_base_square v s S X t G.
Local Definition fb := pullback_chi_forward_base_square v s S X t G.
Local Definition ic := Square.ng v s S X t G false first.
Local Definition fc := Square.ng v s S X t G true first.
Local Definition i_natural := pullback_chi_base_square_coordinate v s S X t G false first.
Local Definition f_natural := pullback_chi_base_square_coordinate v s S X t G true first.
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
  destruct (base_square_coordinate_inputs v s S X t G false first Σ Γ registry St Xt tt family)
    as (Wt & Jt & Bt & Ct & invt & pt & _ & lt & rt & zt & yt & _ & ylt & zrt & _ & ict & _).
  destruct (base_square_coordinate_inputs v s S X t G true first Σ Γ registry St Xt tt family)
    as (_ & _ & _ & _ & fwdt & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & fct & _).
  pose proof (pullback_chi_inverse_base_square_typed v s S X t G Σ Γ registry St Xt tt family) as ibt.
  pose proof (pullback_chi_forward_base_square_typed v s S X t G Σ Γ registry St Xt tt family) as fbt.
  pose proof (pullback_chi_base_square_coordinate_typed v s S X t G false first Σ Γ registry St Xt tt family) as i_nat.
  pose proof (pullback_chi_base_square_coordinate_typed v s S X t G true first Σ Γ registry St Xt tt family) as f_nat.
  pose proof (relative_final_path_comparison_typed Σ Γ W J B C inv p right left z y zr yl ib ic i_natural
    registry Wt Jt Bt Ct invt pt lt zt yt ylt ict i_nat) as it.
  pose proof (relative_final_path_comparison_typed Σ Γ J W B C fwd p left right y z yl zr fb fc f_natural
    registry Jt Wt Bt Ct fwdt pt rt yt zt zrt fct f_nat) as ft.
  exact (base_roundtrip_coordinate_typed Σ Γ W J W B C inv fwd right left right p z y z ib fb ic fc zr zr yl
    i_square f_square Wt Jt Wt Bt Ct invt fwdt rt lt rt pt zt yt zt ibt fbt ict fct zrt zrt ylt it ft).
Qed.
End Roundtrip.
