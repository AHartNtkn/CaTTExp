(* Cancellation against a monic map, with the comparison over the base.
   The supplied diagonal includes its projection to the pullback cell. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Desc Core.FibData Core.Equations Core.Subst Core.PointMorphisms.
From CaTTExp Require Core.PullLifts Core.PullLiftLoops Core.CoverPoints.
Import ListNotations.
Local Abbreviation name := (head Empty_set).
Local Abbreviation T := bare_kernel.
Local Abbreviation n_cell := (@rule Empty_set).
Local Abbreviation v := (@var name).
Local Abbreviation thn := (thn n_cell).
Local Abbreviation path := (path n_cell).
Local Abbreviation turn := (turn n_cell).
Local Abbreviation pre_ := (pre_ n_cell).
Local Abbreviation post_ := (post_ n_cell).
Local Abbreviation assoc := (assoc n_cell).

Section Projection.
Context (h l r p : map_ (K := name)) (d hl hr : eq_ (K := name)).
Definition cancel_path := path hl [pre_ h d; turn hr].
Definition project_path := path (post_ hl p)
  [assoc h l p; pre_ h (post_ d p); turn (assoc h r p); turn (post_ hr p)].
End Projection.

Local Definition h := mpv 0 1 4.
Local Definition l := mpv 1 2 5.
Local Definition r := mpv 1 2 6.
Local Definition p := mpv 2 3 7.
Local Definition d := eqn (v 1) (v 2) (v 5) (v 6) (v 8).
Local Definition hl := eqn (v 0) (v 2) (v 9) (tm (cmp h l)) (v 10).
Local Definition hr := eqn (v 0) (v 2) (v 11) (tm (cmp h r)) (v 12).
Definition projection_context :=
  [star; star; star; star; ob 0 1; ob 1 2; ob 1 2; ob 2 3; eq_ty d;
    ob 0 2; eq_ty hl; ob 0 2; eq_ty hr].
Local Definition projected := post_ (cancel_path h d hl hr) p.
Local Definition expanded := project_path h l r p d hl hr.
Definition cancel_projection : Tm name :=
  FibData.under n_cell projection_context (eq_ty projected)
    (pf projected) (pf expanded) (map v (seq 0 13)).
Lemma cancel_projection_ok :
  ok_tm name T (ctx_of projection_context) cancel_projection
    (eqv (eq_ty projected) (pf projected) (pf expanded)).
Proof. refine (snd (checks_sound name T 60 _ _ _ _)). vm_compute. reflexivity. Qed.

(* Reassociate the projection of a pair of pullback legs. *)
Local Definition finish_side (a b side : eq_ (K := name)) comparison :=
  let A := eqn (v 0) (v 1) (v 2) (v 3) (v 4) in
  let B := eqn (v 0) (v 1) (v 3) (v 5) (v 6) in
  let side_ := eqn (v 0) (v 1) (v 2) (v 5) (v 7) in
  FibData.under n_cell
    [star; star; ob 0 1; ob 0 1; eq_ty A; ob 0 1; eq_ty B; eq_ty side_;
      eqv (eq_ty side_) (pf side_) (pf (thn A B))]
    (eq_ty B) (pf B) (pf (thn (turn A) side_))
    [from a; to a; lhs a; rhs a; pf a; rhs b; pf b; pf side; comparison].

Local Definition comparing_BU (h : map_ (K := name)) (e : eq_ (K := name)) :=
  let h_ := mpv 0 1 3 in
  let e_ := eqn (v 1) (v 2) (v 4) (v 5) (v 6) in
  FibData.under n_cell
    [star; star; star; ob 0 1; ob 1 2; ob 1 2; eq_ty e_]
    (eq_ty (pre_ h_ e_)) (pf (pre_ h_ e_)) (pf (buq h_ e_))
    [dom h; cod_ h; to e; tm h; lhs e; rhs e; pf e].

Local Definition compare_whiskered (h : map_ (K := name)) (e e' : eq_ (K := name)) comparison :=
  let h_ := mpv 0 1 3 in
  let e_ := eqn (v 1) (v 2) (v 4) (v 5) (v 6) in
  let e'_ := eqn (v 1) (v 2) (v 4) (v 5) (v 7) in
  FibData.under n_cell
    [star; star; star; ob 0 1; ob 1 2; ob 1 2; eq_ty e_; eq_ty e_;
      eqv (eq_ty e_) (pf e_) (pf e'_)]
    (eq_ty (pre_ h_ e_)) (pf (pre_ h_ e_)) (pf (pre_ h_ e'_))
    [dom h; cod_ h; to e; tm h; lhs e; rhs e; pf e; pf e'; comparison].

Local Abbreviation st := (@structure Empty_set).
Local Abbreviation I := (v 0).
Local Abbreviation i := (v 2).
Local Abbreviation W := (v 3).
Local Abbreviation B := (v 1).
Local Abbreviation P := (pull st I B i I i).

Local Definition left := mp P I (p_up st I B i I i).
Local Definition right := mp P I (p_down st I B i I i).
Local Definition q := mp W P (pair_ st I B i I i W (v 4) (v 5) (v 6)).
Local Definition pi := mp I B i.
Local Definition cone_top :=
  eqn P B (tm (cmp left pi)) (tm (cmp right pi)) (p_cell st I B i I i).
Local Definition cone_bottom :=
  eqn W B (comp W I (v 4) B i) (comp W I (v 5) B i) (v 6).
Local Definition base_span := [I; B; i; I; i].
Local Definition bottom_cone := [W; v 4; v 5; v 6].
Local Definition lift_l := lk 5 PullLifts.PS base_span bottom_cone 6 I.
Local Definition lift_r := lk 5 PullLifts.PS base_span bottom_cone 7 I.
Local Definition diagonal :=
  eqn P I (tm left) (tm right) (v 7).

Definition monic_cancellation_context : Ctx name :=
  ctx_of [star; star; ob 0 1; star; hom W I; hom W I; eq_ty cone_bottom; eq_ty diagonal;
    eqv (eq_ty cone_top) (pf (post_ diagonal pi)) (pf cone_top)].

Definition monic_cancellation_over_base : Tm name :=
  let ps := base_span in
  let sg := bottom_cone in
  let ta := [P; tm left; tm right; pf cone_top] in
  let sl := PullLifts.se ps sg ta (tm q) lift_l in
  let sr := PullLifts.sx ps sg ta (tm q) lift_r in
  let right_side := PullLiftLoops.sdq (v 5) (tm q) (tm right) i (pf lift_r) [W; P; I; B] in
  let qd := pre_ q (post_ diagonal pi) in
  let qcell := pre_ q cone_top in
  let diag_law := v 8 in
  let projected := post_ (cancel_path q diagonal lift_l lift_r) pi in
  let normalization := subst_tm cancel_projection
    (subs [W; P; I; B; tm q; tm left; tm right; i; pf diagonal;
      v 4; pf lift_l; v 5; pf lift_r]) in
  CoverPoints.calc
    [(0, true, cone_bottom); (1, true, sr); (2, false, buq q cone_top);
     (3, false, assoc q left pi); (1, true, post_ lift_r pi)]
    [(0, 3, sl, (fun g _ => path (g 0) [g 1; turn (g 2)]), PullLifts.lift_agree ps sg);
     (0, 4, post_ lift_l pi, (fun g s => thn (s 0) (turn (g 3))),
        PullLiftLoops.sdr (v 4) (tm q) (tm left) i (pf lift_l) [W; P; I; B]);
     (3, 2, qcell, (fun g _ => g 2), comparing_BU q cone_top);
     (5, 2, assoc q right pi, (fun g _ => thn (turn (g 4)) (g 1)),
        finish_side (post_ lift_r pi) (assoc q right pi) sr right_side);
     (3, 2, qd, (fun _ s => s 2), compare_whiskered q (post_ diagonal pi) cone_top diag_law);
     (0, 1, projected, (fun g s => path (s 1) [g 3; s 4; turn (s 3); turn (g 4)]), normalization)]
    (fun _ s => s 5) (fun g _ => g 0).

Definition monic_cancellation_path : Tm name := pf (cancel_path q diagonal lift_l lift_r).
Definition monic_cancellation_path_type : Ty name := eqv (hom W I) (v 4) (v 5).

Definition monic_cancellation_comparison_type : Ty name :=
  eqv (eq_ty cone_bottom)
    (pf (post_ (eqn W I (v 4) (v 5) monic_cancellation_path) pi)) (v 6).

Lemma monic_cancellation_path_checked :
  checks name T 60 monic_cancellation_context monic_cancellation_path
    monic_cancellation_path_type = true.
Proof. vm_compute. reflexivity. Qed.

Theorem monic_cancellation_path_ok :
  ok_tm name T monic_cancellation_context monic_cancellation_path monic_cancellation_path_type.
Proof. exact (snd (checks_sound name T 60 _ _ _ monic_cancellation_path_checked)). Qed.

Theorem monic_cancellation_over_base_ok :
  ok_tm name T monic_cancellation_context monic_cancellation_over_base
    monic_cancellation_comparison_type.
Proof.
  refine (snd (checks_sound name T 60 _ _ _ _)).
  vm_compute. reflexivity.
Qed.

Theorem monic_cancellation_at D s :
  ok_sub name T D s monic_cancellation_context ->
  (ok_tm name T D (subst_tm monic_cancellation_path s)
     (subst_ty monic_cancellation_path_type s) *
   ok_tm name T D (subst_tm monic_cancellation_over_base s)
     (subst_ty monic_cancellation_comparison_type s))%type.
Proof.
  intros args.
  pose proof (fst (checks_sound name T 60 _ _ _ monic_cancellation_path_checked)) as formed.
  pose proof (ctx_scope name T _ formed) as scope.
  split.
  - exact (tm_subst name T _ _ _ args scope _ _ monic_cancellation_path_ok).
  - exact (tm_subst name T _ _ _ args scope _ _ monic_cancellation_over_base_ok).
Qed.

Print Assumptions cancel_projection_ok.
Print Assumptions monic_cancellation_at.
