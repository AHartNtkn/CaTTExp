From CaTTExp.Facts Require Import TransportSourceEndpoint.

(* Compare transport after precomposition with restriction of transported data. *)
From CaTTExp.Facts Require Import PullbackPairProjection PullbackConeComparison DependentPairPaths FamilyPairEqualityReadback FullStarCommaPoint.
From CaTTExp.Facts Require Import TransportSourceCommaMorphism TransportSourceArrowPath TransportCommaNaturality TransportCoordinateComparison.
From CaTTExp.Facts Require Import TransportFamilyRestriction FullStarDirectedSource FamilyCommaTransportTemplate.
From CaTTExp.Kernel Require Import Notions.
From CaTTExp.Facts Require Import LastRelativeMapEquationSyntax LastMapNaturalitySyntax.
From CaTTExp.Facts Require Import UnaryArrowTransport EndpointPathNormalForms.
Local Opaque restricted_family_map comma_transport_naturality
  comma_transport_projection_naturality source_change_last_endpoint
  natural_last_map transport projected_congruence moved.

Definition transport_source_pair_square N M E X k p coord finish bX nf ng γ equation
    (vr now_ restricted : pair) : tm :=
  let xx := thenm N M X k coord in
  let f := fst_ restricted in let e := fst_ now_ in
  let old_left := thenm M E X (fst_ vr) p in
  let start := thenm N E X f p in
  let posted := thenm N E X e p in
  let mid := thenm N M X k old_left in
  let paste := wh N M X k old_left coord (snd_ vr) in
  let alpha := assoc3 N M E X k (fst_ vr) p in
  let T := eqm N X start finish in
  let eq_right := three_endpoint_paths N X finish xx mid start ng paste alpha in
  let corrected := projected_congruence (eqm N X xx finish) T ng
    (three_endpoint_paths (wk 1 N) (wk 1 X) (wk 1 finish) (wk 1 xx) (wk 1 mid) (wk 1 start)
      (var 0) (wk 1 paste) (wk 1 alpha)) bX γ in
  let post_nf := FamilyPairEqualityReadback.posted N E X p f e nf in
  let center := PullbackSquarePastingLaws.chain N X start posted finish post_nf (snd_ now_) in
  PullbackConeComparison.square_chain N X start finish center eq_right (snd_ restricted) equation corrected.


Definition transport_source_pair_from_paths N M E X k p coord finish bX nf ng γ equation
    (vr now_ restricted : pair) : tm * tm :=
  let square := transport_source_pair_square N M E X k p coord finish bX nf ng γ equation vr now_ restricted in
  family_pair_from_posted_square true (pT now_) (pS now_) N E X p finish
    (fst_ restricted) (fst_ now_) (snd_ restricted) (snd_ now_) nf square.

Definition transport_source_pair_from_morphism v s (F : family) (H W X a b r h : tm)
    (vr now_ : pair) (m : list tm) : tm * tm :=
  let E := fam_total F in let p := fam_map F in
  let lift_projection := match F with Fam _ _ G => part_of G 2 | _ => var 0 end in
  let lift_square := match F with Fam _ _ G => part_of G 3 | _ => var 0 end in
  let J := comma_sg v s E X p in
  let ha := thenm W H X h a in let hb := thenm W H X h b in
  let hr := prefix_oriented v s W H X h b a r in
  let restricted := restricted_family_map F W H X h a b vr in
  let τ := full_star_comma_point v s E X p H b a r in
  let σ := full_star_comma_point v s E X p W hb ha hr in
  let N := nth 3 σ (var 0) in let M := nth 3 τ (var 0) in let k := nth 3 m (var 0) in
  let nf := comma_transport_naturality J E lift_projection σ τ m in
  let ng := natural_last_map J σ τ m X (var 1) in
  let equation := comma_transport_projection_naturality J E X p lift_projection lift_square σ τ m in
  let bX := source_change_last_endpoint E X p H a b W h in
  let coord := nth 1 τ (var 0) in
  let finish := nth 1 σ (var 0) in
  let γ := transport_coordinate_comparison v s E X p σ τ m bX in
  transport_source_pair_from_paths N M E X k p coord finish bX nf ng γ equation vr now_ restricted.

Definition full_star_transport_source_pair v s G H W X a b r h :=
  let F := Fam v s G in
  let E := fam_total F in let p := fam_map F in
  let ha := thenm W H X h a in let hb := thenm W H X h b in
  let hr := prefix_oriented v s W H X h b a r in
  let vr := comma_pair F H X To b a r in
  let now_ := comma_pair F W X To hb ha hr in
  let m := transport_source_comma_morphism v s E X p H a b r W h in
  transport_source_pair_from_morphism v s F H W X a b r h vr now_ m.
