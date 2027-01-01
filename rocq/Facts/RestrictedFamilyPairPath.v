(* Action of pulling back the source on a comparison of two family maps. *)
From CaTTExp.Facts Require Import PullbackPairProjection.
From CaTTExp.Facts Require Import TransportFamilyRestriction.
From CaTTExp.Kernel Require Import Notions.
Local Opaque restricted_family_map projected_congruence beta_moved moved transport.

Local Definition restricted_family_path_point W H E X p a b h f c :=
  let P := pull_sg E H X p b in
  let Q := pull_sg E W X p (thenm W H X h b) in
  let M := gen P 0 in let N := gen Q 0 in
  let F := Fam Cart Before (repeat top 6 ++ [p; E]) in
  let A := mapT M E in let A' := mapT N E in
  let family_type (V X E p z : tm) : ty := eqm (wk 1 V) (wk 1 X)
    (thenm (wk 1 V) (wk 1 E) (wk 1 X) (var 0) (wk 1 p)) (wk 1 z) in
  let B := family_type M X E p (thenm M H X (gen P 2) a) in
  let B' := family_type N X E p (thenm N W X (gen Q 2) (thenm W H X h a)) in
  let raw (W H X h a b f c : tm) (F : family) : pair := restricted_family_map F W H X h a b (Pair star star f c) in
  let source := raw W H X h a b f c F in
  let u := fst_ source in
  let C := snd_ source in
  let body := fst_ (raw (wk 1 W) (wk 1 H) (wk 1 X) (wk 1 h)
    (wk 1 a) (wk 1 b) (var 0) (wk 1 c) (wk_fam 1 F)) in
  let map_path (e g : tm) : tm := projected_congruence A A' f body g e in
  let id_f := reflT A f in
  let id_u := reflT A' u in
  let z0 := map_path id_f f in
  let z0_beta := conb (path_from A f)
    (eqm (wk 2 N) (wk 2 E) (wk 2 u) (wk 1 body)) id_u in
  let C0 := B'[^ [u]] in
  let fix_base := projected_congruence (eqT A' u u) C0 z0
    (moved (wk_ty 1 A') (ren_ty (wk_in 1 1) B') (wk 1 u) (wk 1 C) (wk 1 u) (var 0)) id_u z0_beta in
  let c0 := moved A B f c f id_f in
  let compare_rhs := projected_congruence (B[^ [f]]) C0 c0
    (snd_ (raw (wk 1 W) (wk 1 H) (wk 1 X) (wk 1 h)
      (wk 1 a) (wk 1 b) (wk 1 f) (var 0) (wk_fam 1 F))) c (beta_moved A B f c) in
  glue (view C0) [moved A' B' u C u z0; moved A' B' u C u id_u; C; snd_ (raw W H X h a b f c0 F)]
    [(0, 1, fix_base); (1, 2, beta_moved A' B' u C); (3, 2, compare_rhs)] 0 3.

Local Definition restricted_family_path_motive W H E X p a b h f c :=
  let P := pull_sg E H X p b in
  let Q := pull_sg E W X p (thenm W H X h b) in
  let M := gen P 0 in let N := gen Q 0 in
  let F := Fam Cart Before (repeat top 6 ++ [p; E]) in
  let A := mapT M E in let A' := mapT N E in
  let family_type (V X E p z : tm) : ty := eqm (wk 1 V) (wk 1 X)
    (thenm (wk 1 V) (wk 1 E) (wk 1 X) (var 0) (wk 1 p)) (wk 1 z) in
  let B := family_type M X E p (thenm M H X (gen P 2) a) in
  let B' := family_type N X E p (thenm N W X (gen Q 2) (thenm W H X h a)) in
  let raw (W H X h a b f c : tm) (F : family) : pair := restricted_family_map F W H X h a b (Pair star star f c) in
  let source := raw W H X h a b f c F in
  let u := fst_ source in
  let C := snd_ source in
  let body := fst_ (raw (wk 1 W) (wk 1 H) (wk 1 X) (wk 1 h)
    (wk 1 a) (wk 1 b) (var 0) (wk 1 c) (wk_fam 1 F)) in
  let map_path (e g : tm) : tm := projected_congruence A A' f body g e in
  let w := wk 2 in let wt := wk_ty 2 in let wt' := ren_ty (wk_in 1 2) in
  let C' := moved (wt A) (wt' B) (w f) (w c) (var 1) (var 0) in
  let dest' := raw (w W) (w H) (w X) (w h) (w a) (w b) (var 1) C' (wk_fam 2 F) in
  let β := projected_congruence (wt A) (wt A') (w f) (ren (wk_in 1 2) body) (var 1) (var 0) in
  eqT ((wt' B')[^ [fst_ dest']])
    (moved (wt A') (wt' B') (w u) (w C) (fst_ dest') β) (snd_ dest').

Definition restricted_family_pair_path (W H E X p a b h f g c d ζ ξ : tm) : tm * tm :=
  let P := pull_sg E H X p b in
  let Q := pull_sg E W X p (thenm W H X h b) in
  let M := gen P 0 in let N := gen Q 0 in
  let F := Fam Cart Before (repeat top 6 ++ [p; E]) in
  let A := mapT M E in let A' := mapT N E in
  let family_type (V X E p z : tm) : ty := eqm (wk 1 V) (wk 1 X)
    (thenm (wk 1 V) (wk 1 E) (wk 1 X) (var 0) (wk 1 p)) (wk 1 z) in
  let B := family_type M X E p (thenm M H X (gen P 2) a) in
  let B' := family_type N X E p (thenm N W X (gen Q 2) (thenm W H X h a)) in
  let raw (W H X h a b f c : tm) (F : family) : pair := restricted_family_map F W H X h a b (Pair star star f c) in
  let source := raw W H X h a b f c F in
  let dest := raw W H X h a b g d F in
  let u := fst_ source in let z := fst_ dest in
  let C := snd_ source in
  let body := fst_ (raw (wk 1 W) (wk 1 H) (wk 1 X) (wk 1 h)
    (wk 1 a) (wk 1 b) (var 0) (wk 1 c) (wk_fam 1 F)) in
  let map_path (e g : tm) : tm := projected_congruence A A' f body g e in
  let k := map_path ζ g in
  let cm := moved A B f c g ζ in
  let at_path := con (path_from A f) (restricted_family_path_motive W H E X p a b h f c)
    (restricted_family_path_point W H E X p a b h f c) [ζ; g] in
  let step := projected_congruence (B[^ [g]]) (B'[^ [z]]) cm
    (snd_ (raw (wk 1 W) (wk 1 H) (wk 1 X) (wk 1 h)
      (wk 1 a) (wk 1 b) (wk 1 g) (var 0) (wk_fam 1 F))) d ξ in
  (k, glue (view (B'[^ [z]]))
    [moved A' B' u C z k; snd_ (raw W H X h a b g cm F); snd_ dest]
    [(0, 1, at_path); (1, 2, step)] 0 2).
