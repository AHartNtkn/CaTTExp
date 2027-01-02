(* The directed left-cone readout is coherent in its map-path argument. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import DirectedArrowEquality ProductProjectionTyping.
From CaTTExp.Derived Require Import ChiLeftArrowReadout ChiSourceChange DirectedPrecompositionPathNaturality
  FibrationCommaTyping LeftConeArrowAtMap LeftConeArrowPathCongruence.

Module R := LeftConeArrowAtMap.
Local Opaque thenm postc pre glue cone_beta PullbackLiftTotalArrow.move_lift_leg.
Section Naturality.
Context (v : sign) (s : side) (X T a W h z m f p q e : tm).
Local Definition L := Lsg v s T X a.
Local Definition U := gen L 0.
Local Definition k := lft L (m :: z :: h :: W :: nil) 0.
Local Definition low := R.a v s X T a.
Local Definition high := R.b v s X T a.
Local Definition gamma := gen L 3.
Local Definition o := R.origin X T a W h.
Local Definition lp := R.l_g v s X T a W h z m.
Local Definition rp := R.r_g v s X T a W h z m.
Local Definition read := left_lift_arrow_readout v s X T a W h z m.
Local Definition source := R.f_on v s X T a W f low.
Local Definition target := R.f_on v s X T a W f high.
Local Definition actual := R.f_gamma v s X T a W f.
Local Definition first := R.result v s X T a W h z m f p.
Local Definition second := R.result v s X T a W h z m f q.
Local Definition tile := left_cone_arrow_path_congruence v s X T a W h z m f p q e.

Definition left_cone_arrow_path_naturality :=
  directed_precomposition_path_naturality v s W U X f k low high o z gamma m lp rp read p q e.
Definition left_cone_arrow_path_naturality_type :=
  eqT (eqT (arrv v s W X source target) actual second)
    (directed_arrow_equality_chain v s W X source target actual first second
      (left_cone_arrow_at_map v s X T a W h z m f p) tile)
    (left_cone_arrow_at_map v s X T a W h z m f q).

Theorem left_cone_arrow_path_naturality_typed Σ Γ :
  definitions_ok Σ ->
  derivable Σ (j_tm Γ X star) -> derivable Σ (j_tm Γ T star) ->
  derivable Σ (j_tm Γ a (mapT T X)) -> derivable Σ (j_tm Γ W star) ->
  derivable Σ (j_tm Γ h (mapT W T)) -> derivable Σ (j_tm Γ z (mapT W X)) ->
  derivable Σ (j_tm Γ m (arrv v s W X o z)) -> derivable Σ (j_tm Γ f (mapT W U)) ->
  derivable Σ (j_tm Γ p (eqm W U f k)) -> derivable Σ (j_tm Γ q (eqm W U f k)) ->
  derivable Σ (j_tm Γ e (eqq W U f k p q)) ->
  derivable Σ (j_tm Γ left_cone_arrow_path_naturality left_cone_arrow_path_naturality_type).
Proof.
  intros registry Xt Tt atype Wt ht zt mt ft pt qt et.
  destruct (lax_comma_generators_typed Σ Γ v s T X a registry Tt Xt atype) as (Ut & first_t & second_t & gamma_t).
  pose proof (thenm_typed _ _ _ _ _ _ _ Ut Tt Xt first_t atype) as low_t.
  pose proof (thenm_typed _ _ _ _ _ _ _ Wt Tt Xt ht atype) as ot.
  pose proof (chi_into_left_typed Σ Γ v s X T a W h z m registry Xt Tt atype Wt ht zt mt) as kt.
  destruct (left_lift_arrow_paths_typed v s X T a W h z m Σ Γ registry Tt Xt atype Wt ht zt mt) as [lt rt].
  pose proof (left_lift_arrow_readout_typed v s X T a W h z m Σ Γ registry Tt Xt atype Wt ht zt mt) as read_t.
  rewrite R.lift_readout_shape in read_t.
  exact (directed_precomposition_path_naturality_typed v s W U X f k low high o z gamma m lp rp read p Σ Γ q e
    registry Wt Ut Xt ft kt low_t second_t ot zt gamma_t mt lt rt read_t pt qt et).
Qed.
End Naturality.
