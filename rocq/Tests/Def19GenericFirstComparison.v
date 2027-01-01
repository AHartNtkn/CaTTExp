(* Build only the first component of the full arrow-path comparison. *)
From CaTTExp.Facts Require Import FullStarCommaPoint TransportSourcePullback PullbackPairProjection DependentPairPaths FamilyPairEqualityReadback.
From CaTTExp.Facts Require Import Def19SourceComparison TransportCommaNaturality Def19CompactTransportPair.
From CaTTExp.Tests Require Import OverStar Def19RestrictedFullnessClassifier Def19GenericFillerComparison Def19FillerParameters.
From CaTTExp.Facts Require Import TransportFamilyRestriction.
From CaTTExp.Facts Require Import UnaryArrowTransport.

Local Definition source_change_first F H W X a b r h :=
  let E := fam_total F in let p := fam_map F in
  let projection := match F with Fam _ _ G => part_of G 2 | _ => var 0 end in
  let J := comma_sg Cart Before E X p in
  let ha := thenm W H X h a in let hb := thenm W H X h b in
  let hr := term (pre W h (Cel (view (unary_arrow 0 H X a b)) r)) in
  let v0 := transport 1 F (view (unary_arrow 0 H X a b)) r in
  let a0 := restricted_family_map F W H X h a b v0 in
  let vb := transport 1 F (view (unary_arrow 0 W X ha hb)) hr in
  let τ := full_star_comma_point Cart Before E X p H b a r in
  let σ := full_star_comma_point Cart Before E X p W hb ha hr in
  let m := compact_source_comma_morphism symbol_count E X p H a b r W h in
  let N := nth 3 σ (var 0) in
  let nf := comma_transport_naturality J E projection σ τ m in
  reverse_map_equality N E (fst_ a0) (fst_ vb) nf.

Local Definition restrict_first F W H X a b h f g c ζ :=
  let E := fam_total F in let p := fam_map F in
  let M := pull E H X p b in
  let N := pull E W X p (thenm W H X h b) in
  let w := wk 1 in
  let body := fst_ (restricted_family_map (wk_fam 1 F) (w W) (w H) (w X)
    (w h) (w a) (w b) (Pair star star (var 0) (w c))) in
  projected_congruence (mapT M E) (mapT N E) f body g ζ.

Local Definition readback_first E S_ X p a W z m0 c0 m1 c1 κ :=
  let Q := gen (pull_sg E S_ X p a) in
  let M0 := into_pull E S_ X p a W m0 z c0 in
  let M1 := into_pull E S_ X p a W m1 z c1 in
  let f0 := thenm W (Q 0) E M0 (Q 1) in
  let f1 := thenm W (Q 0) E M1 (Q 1) in
  let e0 := reverse_map_equality W E f0 m0 (cone_beta (pull_sg E S_ X p a) [c0; z; m0; W] 1) in
  let e1 := cone_beta (pull_sg E S_ X p a) [c1; z; m1; W] 1 in
  let e := family_pair_projection_path E S_ X p a W z M0 M1 κ in
  let A := mapT W E in
  composed_path A m0 f1 m1 (composed_path A m0 f0 f1 e0 e) e1.

Definition compact_filler_first (F : family) (X H W h a b d r g square δ κ : tm) :=
  let E := fam_total F in let p := fam_map F in
  let ha := thenm W H X h a in let hb := thenm W H X h b in
  let dty := unary_arrow 0 H X a b in let rty := unary_arrow 0 W X ha hb in
  let previous := transport 1 F (view dty) d in
  let actual := source_change_first F H W X a b d h in
  let gd := Pair (pT previous) (pS previous) g square in
  let restricted := restrict_first F W H X a b h (fst_ previous) g (snd_ previous) δ in
  let g0 := restricted_family_map F W H X h a b previous in
  let g1 := restricted_family_map F W H X h a b gd in
  let R := transport 1 F (view rty) r in
  let P := gen (pull_sg E W X p hb) in
  let eqκ := readback_first E W X p ha (P 0) (P 2)
    (fst_ g1) (snd_ g1) (fst_ R) (snd_ R) κ in
  let first := transport 1 F (view rty) (term (pre W h (Cel (view dty) d))) in
  composed_path (pT R) (fst_ first) (fst_ g1) (fst_ R)
    (composed_path (pT R) (fst_ first) (fst_ g0) (fst_ g1) actual restricted) eqκ.
