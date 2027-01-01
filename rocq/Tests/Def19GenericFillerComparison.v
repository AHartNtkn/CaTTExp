From CaTTExp.Facts Require Import Def19SourceComparison FullStarDirectedSource TransportSourcePair UnaryArrowTransport.
From CaTTExp.Facts Require Import FamilyPairEqualityReadback DependentPairPaths.
From CaTTExp.Facts Require Import RestrictedFamilyPairPath.
From CaTTExp.Tests Require Import OverStar Def19TensorShape Def19RestrictedFullnessClassifier.
From CaTTExp.Facts Require Import TransportFamilyRestriction.

Local Opaque restricted_family_pair_path family_pair_complete_readback
  compose_dependent_comparisons composed_path transport restricted_family_map d_value_at.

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
  let E := fam_total F in let p := fam_map F in
  let ha := thenm W H X h a in let hb := thenm W H X h b in
  let dty := cell To 0 (maps [H] X) a b in
  let previous := transport 1 F (view dty) d in
  let actual := compact_el_transport_source_pair symbol_count F H W X a b d h in
  let gd := Pair (pT previous) (pS previous) g square in
  let restricted := restricted_family_pair_path W H E X p a b h
    (fst_ previous) g (snd_ previous) square δ δc in
  let g0 := restricted_family_map F W H X h a b previous in
  let g1 := restricted_family_map F W H X h a b gd in
  let rty := cell To 0 (maps [W] X) ha hb in
  let R := transport 1 F (view rty) r in
  let P := gen (pull_sg E W X p hb) in
  let eqκ := family_pair_complete_readback E W X p ha (P 0) (P 2)
    (fst_ g1) (snd_ g1) (fst_ R) (snd_ R) κ κc in
  let first := transport 1 F (view rty) (term (pre W h (Cel (view dty) d))) in
  let compose (u v w : pair) (l r : tm * tm) : tm * tm :=
    (composed_path (pT R) (fst_ u) (fst_ v) (fst_ w) (fst l) (fst r),
     compose_dependent_comparisons (pT R) (pS R) (fst_ u) (fst_ v) (fst_ w)
       (snd_ u) (snd_ v) (snd_ w) (fst l) (fst r) (snd l) (snd r)) in
  compose first g1 R (compose first g0 g1 actual restricted) eqκ.
