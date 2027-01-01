From CaTTExp.Facts Require Import Def19SourceComparison FullStarDirectedSource TransportSourcePair UnaryArrowTransport.
From CaTTExp.Facts Require Import FullStarFillerComparison.
From CaTTExp.Tests Require Import OverStar Def19TensorShape Def19RestrictedFullnessClassifier.

Local Opaque transport.

Local Definition compact_el_transport_source_pair (symbol : nat) (F : family) (H W X a b r h : tm) : tm * tm :=
  let E := fam_total F in let p := fam_map F in
  let ha := thenm W H X h a in let hb := thenm W H X h b in
  let hr := prefix_oriented Cart Before W H X h b a r in
  let vr := transport 1 F (view (unary_arrow 0 H X a b)) r in
  let now_ := transport 1 F (view (unary_arrow 0 W X ha hb)) hr in
  let m := compact_source_comma_morphism symbol E X p H a b r W h in
  transport_source_pair_from_morphism Cart Before F H W X a b r h vr now_ m.

Local Opaque compact_el_transport_source_pair.

Definition compact_filler_comparison_in_context (F : family) (X H W h a b d r g square δ δc κ κc : tm) :=
  let ha := thenm W H X h a in let hb := thenm W H X h b in
  let dty := cell To 0 (maps [H] X) a b in
  let rty := cell To 0 (maps [W] X) ha hb in
  let previous := transport 1 F (view dty) d in
  let first := transport 1 F (view rty) (term (pre W h (Cel (view dty) d))) in
  let R := transport 1 F (view rty) r in
  let actual := compact_el_transport_source_pair symbol_count F H W X a b d h in
  full_star_filler_comparison_from_transport F X H W h a b previous first R actual g square δ δc κ κc.
