(* Compare the natural total coordinate with the canonical left-lift β. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import LastMapNaturalitySyntax OrdinaryLastLiftFormation PullbackCommaArrowPaths.
From CaTTExp.Derived Require Import ChiLeftCoordinates ChiSourceChange FibrationCommaTyping FullStarCommaCoordinateNaturality.
Import ListNotations.

Section Canonical.
Context (v : sign) (s : side) (U V f W h z m : tm).
Local Definition L := Lsg v s V U f.
Local Definition args := [m;z;h;W].

Definition chi_left_canonical_total :=
  CommaCoordinateNaturality.comma_coordinate_naturality v s V U f args (gens L) (lifts L args 4).
Definition chi_left_canonical_total_type :=
  eqq W U (thenm W (gen L 0) U (lft L args 0) (gen L 2)) z
    (natural_last_map L args (gens L) (lifts L args 4) U (var 1))
    (left_coordinate_beta v s U V f false W h z m).

Theorem chi_left_canonical_total_typed Σ Γ :
  definitions_ok Σ -> derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ V star) ->
  derivable Σ (j_tm Γ f (mapT V U)) -> derivable Σ (j_args Γ args (sg_ctx (entries L))) ->
  derivable Σ (j_tm Γ chi_left_canonical_total chi_left_canonical_total_type).
Proof.
  intros registry Ut Vt ft supplied.
  pose proof (lax_comma_signature_formed Σ Γ v s V U f registry Vt Ut ft) as sig.
  change (signature_over Σ Γ Last (entries L)) in sig.
  destruct (lift_points_formation Σ Γ Last (entries L) args registry sig supplied) as [generators lifts_t].
  assert (shape : Sg Last (entries L) = L) by (unfold L; now rewrite ChiSourceChange.left_chi_shape).
  rewrite shape in generators, lifts_t.
  assert (width : sg_mor L = 4) by (unfold L; rewrite ChiSourceChange.left_chi_shape; reflexivity).
  rewrite width in lifts_t.
  assert (gens_eq : gens L = [gen L 3;gen L 2;gen L 1;gen L 0]).
  { unfold L, gens. rewrite ChiSourceChange.left_chi_shape. reflexivity. }
  rewrite gens_eq in generators, lifts_t.
  pose proof (full_star_comma_coordinate_naturality_typed Σ Γ v s V U f W h z m
    (gen L 0) (gen L 1) (gen L 2) (gen L 3) (lft L args 0) (lft L args 1) (lft L args 2) (lft L args 3)
    registry Vt Ut ft supplied generators lifts_t) as result.
  unfold chi_left_canonical_total, chi_left_canonical_total_type.
  rewrite gens_eq. cbv zeta in result.
  unfold left_coordinate_beta.
  rewrite PullbackCommaArrowPaths.lax_comma_second_beta_span. exact result.
Qed.
End Canonical.
