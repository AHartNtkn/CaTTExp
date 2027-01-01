(* The directed component, carrier, and both maps of transport source change. *)
From CaTTExp.Facts Require Import TransportSourcePullback FullStarCommaPoint.
From CaTTExp.Facts Require Import TransportDirectedCoherences TransportSourceSquare TransportSourceCommaMorphism FullStarCommaLowerComponents.
From CaTTExp.Kernel Require Import Notions.
From CaTTExp.Facts Require Import UnaryArrowTransport PullbackConeComparison LaxCommaCellComponent.

Definition source_change_directed_type E X p S_ a b r W h :=
  let J := comma_sg Cart Before E X p in
  let ah := thenm W S_ X h a in let bh := thenm W S_ X h b in
  let rho := term (pre W h (Cel (view (unary_arrow 0 S_ X a b)) r)) in
  let σ := full_star_comma_point Cart Before E X p W bh ah rho in
  let τ := full_star_comma_point Cart Before E X p S_ b a r in
  let components := full_star_transport_lower_components Cart Before E X p S_ b a r W h in
  mor_ty Last (entries J) 3 σ τ components (one_mor Last (entries J) σ).

Definition compact_source_comma_morphism symbol E X p S_ a b r W h :=
  op symbol [h; W; r; b; a; p; X; S_; E] ::
  full_star_transport_lower_components Cart Before E X p S_ b a r W h.
