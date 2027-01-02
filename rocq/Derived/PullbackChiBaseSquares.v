(* Both maps of the actual pullback χ agree with the canonical base readouts. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import CanonicalCylinderPostcomposition CylinderEvaluationPostcomposition DirectedArrowEquality
  FamilyPullbackLiftFields FibrationUnaryWhiskering LiftCarrierFormation Presupposition ProductProjectionTyping PullbackChiFrame
  ResidualFormation ResultTypeFormation RoundtripReadback SelfPullSupportingCoherences TermFormation UnaryArrowTransport UnaryMapEquations.
From CaTTExp.Derived Require Import ChiConeStructures ChiLeftConeBaseProjection ChiLeftConeProjection ChiRightBaseCoordinate
  FibrationCommaTyping PullbackChiInverse PullbackChiLeftProjection PullbackChiRightFields.
Import ListNotations.

Local Opaque thenm pull_sg.
Section Base.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition U := PullbackChiFrame.U S X t G.
Local Definition q := PullbackChiFrame.q S X t G.
Local Definition V := PullbackChiFrame.V v s S X t G.
Local Definition u := PullbackChiFrame.u v s S X t G.
Local Definition f := PullbackChiFrame.target v s S X t G.
Local Definition ell := PullbackChiFrame.lift v s S X t G.
Local Definition fq := thenm V U S f q.
Local Definition cmp := reflT (mapT V S) fq.
Local Definition L := pulled_chi_left v s S X t G.
Local Definition R := pulled_chi_right v s S X t G.
Local Definition B := Lsg v s V S fq.
Local Definition chi := pulled_chi_forward v s S X t G.
Local Definition inv := pullback_chi_inverse v s S X t G.
Local Definition read_leg W h z w := post_lift_cell v s W U S (thenm W V U h f) z w q.
Local Definition left_readback := pullback_chi_left_cone_image v s U S V f fq q cmp (gen L 0) (gen L 1) (gen L 2) (gen L 3).
Local Definition right_readback := right_base_projection v s U S q V u f ell.

Local Definition forward_args := chi_arguments v s U S q V u f ell.
Local Definition Wl := gen L 0.
Local Definition hl := gen L 1.
Local Definition zl := gen L 2.
Local Definition wl := gen L 3.
Local Definition kl := read_leg Wl hl zl wl.
Local Definition forward_point := right_base_cone v s U S q V f Wl hl zl kl.
Local Definition forward_first := right_base_cone_naturality v s U S q V u f ell Wl hl zl
  (nth 2 forward_args (var 0)) kl (nth 0 forward_args (var 0)).
Local Definition forward_second := chi_left_cone_base_readback v s Wl V U S hl f q zl wl kl
  (reflT (arrv v s Wl S (thenm Wl U S (thenm Wl V U hl f) q) (thenm Wl U S zl q)) kl).
Local Definition forward_comp := thenm Wl (gen R 0) (gen B 0) chi right_readback.

Definition pullback_chi_forward_base_square :=
  cylinder_endpoint_chain Wl (gen B 0) forward_comp forward_point left_readback forward_first
    (reverse_map_equality Wl (gen B 0) left_readback forward_point forward_second).

Local Definition Wr := gen R 0.
Local Definition hr := gen R 1.
Local Definition zr := gen R 2.
Local Definition kr := gen R 4.
Local Definition wr := pullback_chi_inverse_arrow v s S X t G.
Local Definition inverse_point := pullback_chi_left_cone_image v s U S V f fq q cmp Wr hr zr wr.
Local Definition inverse_first := pullback_chi_left_projection_naturality v s U S V f fq q cmp Wr hr zr wr.
Local Definition inverse_second := chi_left_cone_base_readback v s Wr V U S hr f q zr wr kr
  (pullback_chi_inverse_arrow_projection v s S X t G false).
Local Definition inverse_comp := thenm Wr (gen L 0) (gen B 0) inv left_readback.

Definition pullback_chi_inverse_base_square :=
  cylinder_endpoint_chain Wr (gen B 0) inverse_comp inverse_point right_readback inverse_first inverse_second.

Local Lemma pulled_frame_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ U star) /\ derivable Σ (j_tm Γ q (mapT U S)) /\ derivable Σ (j_tm Γ V star) /\
  derivable Σ (j_tm Γ u (mapT V U)) /\ derivable Σ (j_tm Γ f (mapT V U)) /\
  derivable Σ (j_tm Γ ell (arrv v s V U u f)).
Proof.
  intros registry St Xt tt family.
  destruct (family_pullback_lift_fields_and_comparison_typed v s S X t G Σ Γ registry Xt St tt family)
    as [fields _].
  pose proof (Forall_inv fields) as Ut.
  pose proof (Forall_inv (Forall_inv_tail fields)) as qt.
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail fields))) as ft.
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail fields))))) as ellt.
  destruct (lax_comma_generators_typed Σ Γ v s U S q registry Ut St qt) as (Vt & ut & _).
  repeat split; assumption.
Qed.

Theorem pullback_chi_forward_base_square_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_forward_base_square (eqm Wl (gen B 0) forward_comp left_readback)).
Proof.
  intros registry St Xt tt family.
  destruct (pulled_frame_typed Σ Γ registry St Xt tt family) as (Ut & qt & Vt & ut & ft & ellt).
  destruct (chi_right_structure Σ Γ v s U S q V u f ell registry Ut St qt Vt ut ft ellt) as (sig & args).
  destruct (lax_comma_generators_typed Σ Γ v s V U f registry Vt Ut ft) as (Wt & ht & zt & wt).
  pose proof (right_base_cone_naturality_typed v s U S q V u f ell Σ Γ Wl hl zl
    (nth 2 forward_args (var 0)) kl (nth 0 forward_args (var 0)) registry Ut St Vt qt ft sig args) as first.
  pose proof (thenm_typed Σ Γ Wl V U hl f Wt Vt Ut ht ft) as hat.
  pose proof (post_lift_cell_typed Σ Γ v s Wl U S (thenm Wl V U hl f) zl wl q
    registry Wt Ut St hat zt wt qt) as kt.
  pose proof (directed_arrow_refl_typed _ _ v s Wl S _ _ kl registry kt) as ident.
  pose proof (chi_left_cone_base_readback_typed v s Wl V U S hl f q zl wl kl _ Σ Γ
    registry Wt Vt Ut St ht ft qt zt ident) as second.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry first)) as first_type.
  apply typed_cell_endpoints in first_type as [comp point].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry second)) as second_type.
  apply typed_cell_endpoints in second_type as [left _].
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [Wl] (gen B 0))
    (Logic.proj2 (term_presupposition _ _ _ _ registry point))) as (_ & Bt & _).
  pose proof (reverse_map_equality_typed Σ Γ Wl (gen B 0) left_readback forward_point forward_second
    Wt Bt left point second) as back.
  exact (cylinder_endpoint_chain_typed _ _ Wl (gen B 0) forward_comp forward_point left_readback
    forward_first _ Wt Bt comp point left first back).
Qed.

Theorem pullback_chi_inverse_base_square_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ pullback_chi_inverse_base_square (eqm Wr (gen B 0) inverse_comp right_readback)).
Proof.
  intros registry St Xt tt family.
  destruct (pulled_frame_typed Σ Γ registry St Xt tt family) as (Ut & qt & Vt & ut & ft & ellt).
  destruct (pullback_chi_right_fields_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Wt & ht & zt & _).
  pose proof (thenm_typed Σ Γ V U S f q Vt Ut St ft qt) as fqt.
  pose proof (UnaryMapEquations.unary_map_refl_typed _ _ V S fq Vt St fqt) as cmp_t.
  pose proof (pullback_chi_inverse_typed v s S X t G Σ Γ registry St Xt tt family) as inv_t.
  change (derivable Σ (j_tm Γ (lft L [wr;zr;hr;Wr] 0) (mapT Wr (gen L 0)))) in inv_t.
  apply term_derivation_iff in inv_t as (ps & row & premises).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & _ & args).
  pose proof (pullback_chi_left_projection_naturality_typed v s U S V f fq q cmp Σ Γ Wr hr zr wr
    registry Ut St Vt ft fqt qt cmp_t args) as first.
  pose proof (pullback_chi_inverse_arrow_projection_typed v s S X t G Σ Γ false registry St Xt tt family) as leg.
  pose proof (chi_left_cone_base_readback_typed v s Wr V U S hr f q zr wr kr _ Σ Γ
    registry Wt Vt Ut St ht ft qt zt leg) as second.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry first)) as first_type.
  apply typed_cell_endpoints in first_type as [comp point].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry second)) as second_type.
  apply typed_cell_endpoints in second_type as [_ right].
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [Wr] (gen B 0))
    (Logic.proj2 (term_presupposition _ _ _ _ registry point))) as (_ & Bt & _).
  exact (cylinder_endpoint_chain_typed _ _ Wr (gen B 0) inverse_comp inverse_point right_readback
    inverse_first inverse_second Wt Bt comp point right first second).
Qed.

Definition pullback_chi_base_roundtrip (first : bool) :=
  if first then
    roundtrip_readback Wl Wr (gen B 0) chi inv left_readback right_readback
      pullback_chi_forward_base_square pullback_chi_inverse_base_square
  else
    roundtrip_readback Wr Wl (gen B 0) inv chi right_readback left_readback
      pullback_chi_inverse_base_square pullback_chi_forward_base_square.

Definition pullback_chi_base_roundtrip_type (first : bool) :=
  if first then eqm Wl (gen B 0)
    (thenm Wl Wl (gen B 0) (thenm Wl Wr Wl chi inv) left_readback) left_readback
  else eqm Wr (gen B 0)
    (thenm Wr Wr (gen B 0) (thenm Wr Wl Wr inv chi) right_readback) right_readback.

Theorem pullback_chi_base_roundtrip_typed Σ Γ first :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) -> Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_base_roundtrip first) (pullback_chi_base_roundtrip_type first)).
Proof.
  intros registry St Xt tt family.
  pose proof (pullback_chi_forward_base_square_typed Σ Γ registry St Xt tt family) as forward.
  pose proof (pullback_chi_inverse_base_square_typed Σ Γ registry St Xt tt family) as inverse.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry forward)) as forward_type.
  apply typed_cell_endpoints in forward_type as [_ lp].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry inverse)) as inverse_type.
  apply typed_cell_endpoints in inverse_type as [_ rp].
  pose proof (pulled_chi_forward_typed Σ Γ v s S X t G registry St Xt tt family) as ct.
  pose proof (pullback_chi_inverse_typed v s S X t G Σ Γ registry St Xt tt family) as it.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [Wl] Wr)
    (Logic.proj2 (term_presupposition _ _ _ _ registry ct))) as (_ & Rt & Ws).
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [Wl] (gen B 0))
    (Logic.proj2 (term_presupposition _ _ _ _ registry lp))) as (_ & Bt & _).
  pose proof (Forall_inv Ws) as Lt.
  destruct first.
  - exact (roundtrip_readback_typed Wl Wr (gen B 0) chi inv left_readback right_readback
      pullback_chi_forward_base_square pullback_chi_inverse_base_square Σ Γ registry Lt Rt Bt ct it lp rp forward inverse).
  - exact (roundtrip_readback_typed Wr Wl (gen B 0) inv chi right_readback left_readback
      pullback_chi_inverse_base_square pullback_chi_forward_base_square Σ Γ registry Rt Lt Bt it ct rp lp inverse forward).
Qed.
End Base.
