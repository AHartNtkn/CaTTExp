(* Relative coordinate equations of a left-cone projection. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution FibrationCommaFormation FibrationSubstitution JudgmentPresentations
  LastMapNaturalitySyntax LastRelativeEquationSyntax LastRelativeMapEquationSyntax PasteSubstitution Presupposition ProductProjectionTyping ResidualFormation ResultTypeFormation
  RenamingSound SignatureOverCellPartsSubstitution SourceSubstitution TermFormation TypedRenaming.
From CaTTExp.Derived Require Import ChiConeStructures ChiLeftConeProjection ChiLeftCoordinates ChiLeftInverse ChiSourceChange
  FibrationCommaTyping LastRelativeMapNaturality.
Import ListNotations.

Section Naturality.
Context (v : sign) (s : side) (U E V f g e compare : tm) (first : bool).
Local Definition L := Lsg v s V U f.
Local Definition M := Lsg v s V E g.
Local Definition B := gen M 0.
Local Definition C := if first then V else E.
Local Definition pi := gen M (if first then 1 else 2).
Local Definition frame := sg_ctx (entries L).
Local Definition F := ChiLeftConeProjection.body v s U E V f g e compare.
Local Definition H := if first then var 2 else thenm (var 3) (wk 4 U) (wk 4 E) (var 1) (wk 4 e).
Local Definition at_coordinate W h z := if first then h else thenm W U E z e.
Local Definition image := pullback_chi_left_cone_image v s U E V f g e compare.
Local Definition base_arrow := pullback_chi_left_cone_arrow v s U E V f g e compare.
Local Definition beta W h z m :=
  left_coordinate_beta v s E V g first W h (thenm W U E z e) (base_arrow W h z m).
Local Definition beta_body :=
  left_coordinate_beta v s (wk 4 E) (wk 4 V) (wk 4 g) first (var 3) (var 2)
    (thenm (var 3) (wk 4 U) (wk 4 E) (var 1) (wk 4 e))
    (pullback_chi_left_cone_arrow v s (wk 4 U) (wk 4 E) (wk 4 V) (wk 4 f) (wk 4 g)
       (wk 4 e) (wk 4 compare) (var 3) (var 2) (var 1) (var 0)).
Local Lemma H_at W h z m : H[! [m;z;h;W]] = at_coordinate W h z.
Proof.
  unfold H, at_coordinate. destruct first; [reflexivity|].
  rewrite subst_thenm. now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.
Local Lemma beta_at W h z m : beta_body[! [m;z;h;W]] = beta W h z m.
Proof.
  assert (arrow : (pullback_chi_left_cone_arrow v s (wk 4 U) (wk 4 E) (wk 4 V) (wk 4 f) (wk 4 g)
       (wk 4 e) (wk 4 compare) (var 3) (var 2) (var 1) (var 0))[! [m;z;h;W]] = base_arrow W h z m).
  { pose proof (ChiLeftConeProjection.body_at v s U E V f g e compare W h z m) as shape.
    exact (f_equal (fun j => match j with lft _ (c :: _) _ => c | _ => var 0 end) shape). }
  unfold beta_body, beta, left_coordinate_beta.
  change (Lsg v s (wk 4 V) (wk 4 E) (wk 4 g)) with (comma_sg v s (wk 4 V) (wk 4 E) (wk 4 g)).
  destruct first.
  - rewrite FibrationCommaFormation.first_beta_substitution by reflexivity.
    cbn [sub_args map]. rewrite arrow, subst_thenm. now rewrite !SourceSubstitution.subst_args_cancel_wk.
  - rewrite SignatureOverCellPartsSubstitution.comma_cone_beta_substitution by reflexivity.
    cbn [sub_args map]. rewrite arrow, subst_thenm. now rewrite !SourceSubstitution.subst_args_cancel_wk.
Qed.

Definition chi_left_projection_coordinate W h z m :=
  natural_last_map_equation L [m;z;h;W] B C pi F H beta_body (gens L) (lifts L [m;z;h;W] 4).
Definition chi_left_projection_coordinate_type W h z m :=
  relative_map_equation_naturality_type W (gen L 0) B C (lft L [m;z;h;W] 0) pi
    (image W h z m) (image (gen L 0) (gen L 1) (gen L 2) (gen L 3))
    (at_coordinate W h z) (at_coordinate (gen L 0) (gen L 1) (gen L 2))
    (beta W h z m) (beta (gen L 0) (gen L 1) (gen L 2) (gen L 3))
    (pullback_chi_left_projection_naturality v s U E V f g e compare W h z m)
    (natural_last_map L [m;z;h;W] (gens L) (lifts L [m;z;h;W] 4) C H).

Local Opaque thenm postc pre.
Theorem chi_left_projection_coordinate_typed Σ Γ W h z m :
  definitions_ok Σ -> derivable Σ (j_tm Γ U star) -> derivable Σ (j_tm Γ E star) ->
  derivable Σ (j_tm Γ V star) -> derivable Σ (j_tm Γ f (mapT V U)) ->
  derivable Σ (j_tm Γ g (mapT V E)) -> derivable Σ (j_tm Γ e (mapT U E)) ->
  derivable Σ (j_tm Γ compare (eqm V E (thenm V U E f e) g)) ->
  derivable Σ (j_args Γ [m;z;h;W] frame) ->
  derivable Σ (j_tm Γ (chi_left_projection_coordinate W h z m) (chi_left_projection_coordinate_type W h z m)).
Proof.
  intros registry Ut Et Vt ft gt et cmp supplied.
  destruct (lax_comma_generators_typed Σ Γ v s V E g registry Vt Et gt) as (Bt & p1 & p2 & _).
  assert (Ct : derivable Σ (j_tm Γ C star)) by (unfold C; destruct first; assumption).
  assert (pit : derivable Σ (j_tm Γ pi (mapT B C))) by (unfold C, pi; destruct first; assumption).
  destruct (ChiForwardNaturality.read_left_cone Σ Γ v s U V f W h z m supplied) as (Wt & ht & zt & mt).
  pose proof (pullback_chi_left_cone_image_typed v s U E V f g e compare W h z m
    Σ Γ registry Ut Et Vt ft gt et cmp Wt ht zt mt) as point.
  pose proof (lax_comma_signature_formed Σ Γ v s V U f registry Vt Ut ft) as signed.
  change (signature_over Σ Γ Last (entries L)) in signed.
  pose proof (Logic.proj1 (signature_over_iff _ _ _ _) signed) as signature.
  pose proof (Forall_inv (Forall_inv_tail signature)) as ctx.
  pose proof (ChiLeftConeProjection.body_typed v s U E V f g e compare Σ Γ registry Ut Et Vt ft gt et cmp ctx) as body_t.
  assert (width : length frame = 4) by (unfold frame, L; rewrite ChiSourceChange.left_chi_shape; reflexivity).
  pose proof (fun x A typed => weaken_typed_term_aligned Σ Γ frame x A registry ctx typed) as weak.
  rewrite width in weak.
  pose proof (weak _ _ Et) as Ew.
  pose proof (weak _ _ Vt) as Vw.
  pose proof (weak _ _ gt) as gw.
  assert (Mw : wk_sg 4 M = Lsg v s (wk 4 V) (wk 4 E) (wk 4 g)).
  { unfold M. rewrite ConeSubstitution.wk_sg_as_sub, lsg_substitution. now rewrite <- !SourceSubstitution.wk_as_sub. }
  pose proof body_t as lifted.
  change (derivable Σ (j_tm (frame ++ Γ) F (mapT (var 3) (gen (wk_sg 4 M) 0)))) in lifted.
  rewrite Mw in lifted.
  destruct (left_lift_coordinate_pair_typed v s (wk 4 E) (wk 4 V) (wk 4 g) Σ (frame ++ Γ)
    (var 3) (var 2) (thenm (var 3) (wk 4 U) (wk 4 E) (var 1) (wk 4 e)) _
    registry Vw Ew gw lifted) as [primary secondary].
  assert (bound : derivable Σ (j_tm (frame ++ Γ) beta_body
    (eqm (var 3) (wk 4 C) (thenm (var 3) (wk 4 B) (wk 4 C) F (wk 4 pi)) H))).
  { change (wk 4 B) with (gen (wk_sg 4 M) 0).
    unfold beta_body, C, pi, H. destruct first.
    - change (wk 4 (gen M 1)) with (gen (wk_sg 4 M) 1). now rewrite Mw.
    - change (wk 4 (gen M 2)) with (gen (wk_sg 4 M) 2). now rewrite Mw. }
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ registry bound)) as bound_ty.
  apply typed_cell_endpoints in bound_ty as [_ body_coord].
  set (args := [m;z;h;W]).
  set (later := ChiLeftInverse.left_fields v s U V f).
  assert (shape : Sg Last (later ++ [carrier]) = L) by apply ChiLeftInverse.left_carrier_shape.
  pose proof (last_relative_map_equation_naturality_typed later Σ Γ args B C pi F H beta_body registry) as natural.
  cbv zeta in natural. rewrite shape in natural.
  assert (size : sg_size L = 4) by (unfold L; rewrite ChiSourceChange.left_chi_shape; reflexivity).
  assert (mor : sg_mor L = 4) by (unfold L; rewrite ChiSourceChange.left_chi_shape; reflexivity).
  rewrite size, mor in natural.
  assert (point_F : derivable Σ (j_tm Γ (F[! args]) (mapT W B))).
  { unfold args, F. rewrite ChiLeftConeProjection.body_at. exact point. }
  assert (point_H : derivable Σ (j_tm Γ (H[! args]) (mapT W C))).
  { unfold args. rewrite H_at. unfold at_coordinate, C. destruct first; [exact ht|].
    exact (thenm_typed _ _ _ _ _ _ _ Wt Ut Et zt et). }
  specialize (natural (identity_chi_left_operations v s U V f) signed supplied Bt Ct pit
    point_F point_H body_t body_coord bound).
  assert (known : gens L = [gen L 3;gen L 2;gen L 1;gen L 0]) by (unfold gens; now rewrite size).
  rewrite known in natural. unfold args, F in natural.
  rewrite !ChiLeftConeProjection.body_at, !H_at, !beta_at in natural.
  unfold chi_left_projection_coordinate_type, pullback_chi_left_projection_naturality.
  cbv zeta. rewrite known. exact natural.
Qed.
End Naturality.
