(* Coordinate diagrams on the two right-cone steps of the actual forward square. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import LastMapNaturalitySyntax LastRelativeMapEquationSyntax JudgmentPresentations LiftCarrierFormation Presupposition ResidualFormation
  ResultTypeFormation.
From CaTTExp.Derived Require Import ChiCoordinateRouteCongruence ChiForwardTotalNaturality ChiLeftCanonicalCoordinate ChiLeftCoordinates ChiLeftProjectionCanonicalTotal ChiConeStructures PullbackChiLeftProjection PullbackChiBaseSquares ChiRightCarrierProjections ChiRightProjectionCoordinateNaturality
  ChiRightRestrictionPoint PullbackChiForwardArrowComparison PullbackChiForwardSquare PullbackChiRightProjection.

Module Project := PullbackChiRightProjection.
Module Forward := PullbackChiForwardSquare.
Module Coordinate := ChiRightProjectionCoordinateNaturality.
Module Carrier := ChiRightCarrierProjections.ChiRightCarrierCoordinateProjection.
Import ListNotations.

Local Opaque thenm postc pre pull_sg glue.
Section Right.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition E := Project.E G.
Local Definition p := Project.p G.
Local Definition V := Forward.V v s S X t G.
Local Definition u := Project.u v s S X t G.
Local Definition a := Project.a' v s S X t G.
Local Definition ell := Project.ell' v s S X t G.
Local Definition uE := Forward.u v s S X t G.
Local Definition aE := Forward.a v s S X t G.
Local Definition ellE := Forward.ell v s S X t G.
Local Definition src := Project.source_beta v s S X t G.
Local Definition dst := Project.target_beta v s S X t G.
Local Definition cmp := Project.comparison v s S X t G.
Local Definition W := Forward.W v s S X t G.
Local Definition h := Forward.h v s S X t G.
Local Definition z := Forward.z v s S X t G.
Local Definition zE := Forward.zE v s S X t G.
Local Definition ml := Forward.ml v s S X t G.
Local Definition kl := Forward.kl v s S X t G.
Local Definition rl := Forward.rl v s S X t G.

Definition pullback_chi_forward_right_coordinate first :=
  chi_right_projection_coordinate_normalized v s E S X p t V u a ell uE aE ellE src dst cmp first W h z ml kl rl.
Definition pullback_chi_forward_right_coordinate_type first :=
  chi_right_projection_coordinate_normalized_type v s E S X p t V u a ell uE aE ellE src dst cmp first W h z ml kl rl.

Theorem pullback_chi_forward_right_coordinate_typed first Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_forward_right_coordinate first) (pullback_chi_forward_right_coordinate_type first)).
Proof.
  intros registry St Xt tt family.
  pose proof (Project.right_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family) as frame_t.
  destruct frame_t as (Et & _ & _ & pt & _ & Vt & ut & atype & ellt & uEt & aEt & ellEt & srct & dstt & cmpt).
  destruct (PullbackChiBaseSquares.pulled_frame_typed v s S X t G Σ Γ registry St Xt tt family) as (Ut & qt & _).
  destruct (ChiConeStructures.chi_right_structure Σ Γ v s (Project.U S X t G) S (Project.q S X t G)
    V u a ell registry Ut St qt Vt ut atype ellt) as [_ args].
  exact (chi_right_projection_coordinate_normalized_typed v s E S X p t V u a ell uE aE ellE src dst cmp
    first Σ Γ W h z ml kl rl registry ltac:(repeat split; assumption) args).
Qed.

Local Definition m := Forward.m v s S X t G.
Local Definition k := Forward.k v s S X t G.
Local Definition r := Forward.r v s S X t G.
Local Definition m' := Forward.m' v s S X t G.
Local Definition k' := Forward.k' v s S X t G.
Local Definition r' := Forward.r' v s S X t G.
Local Definition mp := Forward.mp v s S X t G.
Local Definition kp := Forward.kp v s S X t G.
Local Definition rp := pullback_chi_forward_top_comparison v s S X t G.
Local Definition RE := Forward.RE v s S X t G.

Definition pullback_chi_forward_middle_coordinate (first : bool) :=
  Carrier.right_cone_carrier_coordinate_projection v s first E X p V uE aE ellE W h zE m k r m' k' r' mp kp rp.
Definition pullback_chi_forward_middle_coordinate_type (first : bool) :=
  Carrier.right_cone_carrier_coordinate_projection_type v s first E X p V uE aE ellE W h zE m k r m' k' r' mp kp rp.

Theorem pullback_chi_forward_middle_coordinate_and_carrier_typed first Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (ChiRightConeCarrierComparison.right_cone_carrier_comparison v s E X p V uE aE ellE W h zE
    m k r m' k' r' mp kp rp) (eqm W (gen RE 0) (Forward.left v s S X t G) (Forward.right v s S X t G))) /\
  derivable Σ (j_tm Γ (pullback_chi_forward_middle_coordinate first) (pullback_chi_forward_middle_coordinate_type first)).
Proof.
  intros registry St Xt tt family.
  destruct (Project.right_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Et & _ & _ & pt & _ & Vt & _ & _ & _ & ut & atype & ellt & _).
  pose proof (pullback_chi_forward_right_readback_typed v s S X t G Σ Γ registry St Xt tt family) as first_t.
  pose proof (pullback_chi_forward_left_readback_typed v s S X t G Σ Γ registry St Xt tt family) as last_t.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry first_t)) as left_eq.
  apply typed_cell_endpoints in left_eq as [_ left_t].
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry last_t)) as right_eq.
  apply typed_cell_endpoints in right_eq as [_ right_t].
  change (derivable Σ (j_tm Γ (lft RE [r;k;m;zE;h;W] 0) (mapT W (gen RE 0)))) in left_t.
  change (derivable Σ (j_tm Γ (lft RE [r';k';m';zE;h;W] 0) (mapT W (gen RE 0)))) in right_t.
  apply term_derivation_iff in left_t as (pls & lr & lps).
  apply term_derivation_iff in right_t as (prs & rr & rps).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ lr lps) as (_ & _ & _ & largs).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ rr rps) as (_ & _ & _ & rargs).
  destruct (read_right_cone Σ Γ v s E X p V uE aE ellE W h zE m k r largs) as (lbase & kt & rt).
  destruct (read_right_cone Σ Γ v s E X p V uE aE ellE W h zE m' k' r' rargs) as (rbase & k't & _).
  destruct (pullback_chi_forward_total_arrow_comparison_typed v s S X t G Σ Γ registry St Xt tt family)
    as [mpt kpt].
  fold mp in mpt. fold kp in kpt.
  rewrite Forward.carrier_total_arrow_type_exact in mpt.
  rewrite Forward.carrier_base_arrow_type_exact in kpt.
  pose proof (pullback_chi_forward_top_comparison_typed v s S X t G Σ Γ registry St Xt tt family) as top_t.
  split.
  { exact (ChiRightConeCarrierComparison.right_cone_carrier_comparison_typed v s E X p V uE aE ellE W h zE
      m k r m' k' r' mp kp rp Σ Γ registry Et Xt pt Vt ut atype ellt lbase kt rt rbase k't mpt kpt top_t). }
  exact (Carrier.right_cone_carrier_coordinate_projection_typed v s first E X p V uE aE ellE W h zE m k r m' k' r'
      mp kp rp Σ Γ registry Et Xt pt Vt ut atype ellt lbase kt rt rbase k't mpt kpt top_t).
Qed.
End Right.
Module Left.
Section Left.
Context (v : sign) (s : side) (S X t : tm) (G : list tm).
Local Definition E := Project.E G.
Local Definition p := Project.p G.
Local Definition V := Forward.V v s S X t G.
Local Definition u := Forward.u v s S X t G.
Local Definition a := Forward.a v s S X t G.
Local Definition ell := Forward.ell v s S X t G.
Local Definition W := Forward.W v s S X t G.
Local Definition h := Forward.h v s S X t G.
Local Definition zE := Forward.zE v s S X t G.
Local Definition suffix := Forward.suffix v s S X t G.
Local Definition L := Forward.LE v s S X t G.
Local Definition R := Forward.RE v s S X t G.
Local Definition B := gen R 0.
Local Definition f := PullbackChiLeftProjection.pullback_chi_left_projection v s S X t G.
Local Definition pt := Forward.right v s S X t G.
Local Definition fwd := FamilyChiLeftRestriction.family_restricted_chi v s S X t G.
Local Definition natural := Forward.last v s S X t G.
Local Definition point_beta (first : bool) :=
  if first then FamilyChiLeftRestriction.point_coordinate_of_forward_restriction v s E X p V u a ell W h zE suffix
  else ChiForwardTotalNaturality.point_coordinate_of_forward_restriction v s E X p V u a ell W h zE suffix.
Local Definition generator_beta (first : bool) :=
  if first then ChiRestrictionCoordinates.chi_first_coordinate v s E X p V u a ell
  else ChiForwardTotalNaturality.chi_total_coordinate v s E X p V u a ell.
Local Definition C (first : bool) := if first then V else E.
Local Definition pi (first : bool) := gen R (if first then 1 else 2).
Local Definition coord (first : bool) := if first then h else zE.
Local Definition gen_coord (first : bool) := gen L (if first then 1 else 2).
Local Definition natural_edge (first : bool) :=
  natural_last_map L [suffix;zE;h;W] (gens L) (lifts L [suffix;zE;h;W] 4) (C first)
    (var (if first then 2 else 1)).
Local Definition canonical_edge (first : bool) := left_coordinate_beta v s E V a first W h zE suffix.
Local Definition compare_edge (first : bool) :=
  if first then left_canonical_coordinate_comparison v s E V a W h zE suffix
  else chi_left_canonical_total v s E V a W h zE suffix.
Local Definition naturality (first : bool) :=
  if first then FamilyChiLeftRestriction.chi_left_lift_coordinate_naturality v s E X p V u a ell W h zE suffix
  else chi_left_lift_total_naturality v s E X p V u a ell W h zE suffix.
Definition pullback_chi_forward_left_coordinate first :=
  relative_coordinate_change W (gen L 0) B (C first) f (pi first) pt fwd (coord first) (gen_coord first)
    (point_beta first) (generator_beta first) natural (natural_edge first) (canonical_edge first) (naturality first) (compare_edge first).
Definition pullback_chi_forward_left_coordinate_type first :=
  relative_map_equation_naturality_type W (gen L 0) B (C first) f (pi first) pt fwd (coord first) (gen_coord first)
    (point_beta first) (generator_beta first) natural (canonical_edge first).
Theorem pullback_chi_forward_left_coordinate_typed first Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ S star) -> derivable Σ (j_tm Γ X star) ->
  derivable Σ (j_tm Γ t (mapT S X)) ->
  Forall (derivable Σ) (families_ok Γ [Fibration X v s G]) ->
  derivable Σ (j_tm Γ (pullback_chi_forward_left_coordinate first) (pullback_chi_forward_left_coordinate_type first)).
Proof.
  intros registry St Xt tt family.
  destruct (Project.right_projection_frame_typed v s S X t G Σ Γ registry St Xt tt family)
    as (Et & _ & _ & pt' & _ & Vt & _ & _ & _ & ut & atype & ellt & _).
  pose proof (pullback_chi_left_projection_typed v s S X t G Σ Γ registry St Xt tt family) as proj.
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry proj)) as proj_t.
  destruct (Logic.proj1 (maps_formation_iff Σ Γ [W] (gen L 0)) proj_t) as (_ & _ & Ws).
  pose proof (Forall_inv Ws) as Wt.
  change (derivable Σ (j_tm Γ (lft L [suffix;zE;h;W] 0) (mapT W (gen L 0)))) in proj.
  apply term_derivation_iff in proj as (ps & row & premises).
  destruct (lift_rule_inputs _ _ _ _ _ _ _ row premises) as (_ & _ & _ & args).
  destruct first.
  - pose proof (FamilyChiLeftRestriction.chi_left_lift_coordinate_naturality_typed v s E X p V u a ell
      Σ Γ W h zE suffix registry Et Xt pt' Vt ut atype ellt args) as nat.
    pose proof (left_canonical_coordinate_comparison_typed Σ Γ v s E V a W h zE suffix registry Et Vt atype args) as compare.
    exact (relative_coordinate_change_typed W (gen L 0) B (C true) f (pi true) pt fwd (coord true) (gen_coord true)
      (point_beta true) (generator_beta true) natural (natural_edge true) (canonical_edge true)
      (naturality true) (compare_edge true) Σ Γ registry Wt Vt nat compare).
  - pose proof (chi_left_lift_total_naturality_typed v s E X p V u a ell
      Σ Γ W h zE suffix registry Et Xt pt' Vt ut atype ellt args) as nat.
    pose proof (chi_left_canonical_total_typed v s E V a W h zE suffix Σ Γ registry Et Vt atype args) as compare.
    exact (relative_coordinate_change_typed W (gen L 0) B (C false) f (pi false) pt fwd (coord false) (gen_coord false)
      (point_beta false) (generator_beta false) natural (natural_edge false) (canonical_edge false)
      (naturality false) (compare_edge false) Σ Γ registry Wt Et nat compare).
Qed.
End Left.
End Left.
