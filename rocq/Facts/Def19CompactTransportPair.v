From CaTTExp.Facts Require Import Def19SourceComparison TransportSourceEndpoint.

(* Compare transport after precomposition with restriction of transported data. *)
From CaTTExp.Facts Require Import PullbackPairProjection DependentPairPaths FamilyPairEqualityReadback FullStarCommaPoint.
From CaTTExp.Facts Require Import TransportSourceCommaMorphism TransportSourceArrowPath TransportCommaNaturality CommaCoordinateNaturality.
From CaTTExp.Facts Require Import TransportFamilyRestriction.
From CaTTExp.Kernel Require Import Notions.
From CaTTExp.Facts Require Import LastRelativeMapEquationSyntax LastMapNaturalitySyntax.
From CaTTExp.Facts Require Import UnaryArrowTransport EndpointPathNormalForms.
Local Opaque restricted_family_map comma_transport_naturality
  comma_transport_projection_naturality compact_source_comma_morphism source_change_last_endpoint
  natural_last_map comma_coordinate_naturality transport projected_congruence moved.

Definition compact_el_transport_source_pair (symbol : nat) (F : family) (H W X a b r h : tm) : tm * tm :=
  let E := fam_total F in let p := fam_map F in
  let lift_projection := match F with Fam _ _ G => part_of G 2 | _ => var 0 end in
  let lift_square := match F with Fam _ _ G => part_of G 3 | _ => var 0 end in
  let J := comma_sg Cart Before E X p in
  let ha := thenm W H X h a in let hb := thenm W H X h b in
  let hr := term (pre W h (Cel (view (unary_arrow 0 H X a b)) r)) in
  let vr := transport 1 F (view (unary_arrow 0 H X a b)) r in
  let restricted := restricted_family_map F W H X h a b vr in
  let directed := unary_arrow 0 W X ha hb in
  let now_ := transport 1 F (view directed) hr in
  let τ := full_star_comma_point Cart Before E X p H b a r in
  let σ := full_star_comma_point Cart Before E X p W hb ha hr in
  let m := compact_source_comma_morphism symbol E X p H a b r W h in
  let N := nth 3 σ (var 0) in let M := nth 3 τ (var 0) in let k := nth 3 m (var 0) in
  let nf := comma_transport_naturality J E lift_projection σ τ m in
  let ng := natural_last_map J σ τ m X (var 1) in
  let equation := comma_transport_projection_naturality J E X p lift_projection lift_square σ τ m in
  let comp := comma_coordinate_naturality E X p σ τ m in
  let bX := source_change_last_endpoint E X p H a b W h in
  let coord := nth 1 τ (var 0) in
  let xx := thenm N M X k coord in
  let finish := nth 1 σ (var 0) in
  let Q := part_at J σ 2 in
  let args := [nth 2 m (var 0); k; nth 2 τ (var 0); M] in
  let R := span (mH N X) (carried_ Q args) xx finish (nth 1 m (var 0)) (drop_ Q args) in
  let coord_comp := TransportSourceCommaMorphism.coordinate_span_check N X (carried_ Q args) xx finish (drop_ Q args) bX in
  let γ := glue (view (eqm N X xx finish)) [ng; R; bX]
    [(0, 1, comp); (1, 2, coord_comp)] 0 2 in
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
  let square := glue (view T) [center; eq_right; snd_ restricted]
    [(0, 1, equation); (1, 2, corrected)] 0 2 in
  let rev := reverse_map_equality N E f e nf in
  let reversed := FamilyPairEqualityReadback.posted N E X p e f rev in
  let rev_post := reverse_map_equality N X start posted post_nf in
  let pasting := moved_square_pasted N E X p finish e f (snd_ now_) rev in
  let pasting' := glue (H1 N X) [start; posted; finish] [(1, 0, rev_post); (1, 2, snd_ now_)] 0 2 in
  let exchange := projected_congruence (eqm N X posted start) T reversed
    (glue (H1 (wk 1 N) (wk 1 X)) [wk 1 start; wk 1 posted; wk 1 finish]
      [(1, 0, var 0); (1, 2, wk 1 (snd_ now_))] 0 2)
    rev_post (FamilyPairEqualityReadback.posted_reversal N E X p f e nf) in
  (rev, glue (view T)
    [moved (pT now_) (pS now_) e (snd_ now_) f rev; pasting; pasting'; snd_ restricted]
    [(0, 1, moved_square_projection N E X p finish e f (snd_ now_) rev);
     (1, 2, exchange);
     (2, 3, FamilyPairEqualityReadback.beta_square_cancel true N X start posted finish post_nf
       (snd_ now_) (snd_ restricted) square)] 0 3).
