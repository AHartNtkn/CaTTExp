(* A retract of a groupoid has ordinary groupoid data. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.FibData Core.Contract Core.Cells Core.Subst Core.Equations Core.CarrierData
  Core.GroupoidFibrations.
From CaTTExp Require Core.ArrowOfPath.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Abbreviation v := (@var K).
Local Definition mpv a b f := mp (v a) (v b) (v f).

Local Definition edge_ty (x y : Tm K) (a b : Tm K) := arr (hom x y) a b.
Local Definition ar (p : eq_ (K := K)) := arrow_of cell (hom (from p) (to p)) (lhs p) (rhs p) (pf p).
Local Definition push (a b : map_ (K := K)) e (h : map_ (K := K)) :=
  whisker (dom a) (cod_ a) (tm a) (tm b) e (cod_ h) (tm h).
Local Definition transport_arrow (a b : eq_ (K := K)) e :=
  carry (from a) (to a) (lhs a) (lhs b) (rhs a) (rhs b) (pf a) (pf b) e.
Local Definition transport_path (a b p : eq_ (K := K)) :=
  path cell a [p; turn cell b].

Local Definition arrow_transport_comparison
    (a b p : eq_ (K := K)) (e e_eq original compatibility : Tm K) :=
  let a0 := eqn (v 0) (v 1) (v 2) (v 4) (v 6) in
  let b0 := eqn (v 0) (v 1) (v 3) (v 5) (v 7) in
  let p0 := eqn (v 0) (v 1) (v 4) (v 5) (v 8) in
  let H := edge_ty (v 0) (v 1) (v 2) (v 3) in
  let H' := edge_ty (v 0) (v 1) (v 4) (v 5) in
  FibData.under cell [star; star; ob 0 1; ob 0 1; ob 0 1; ob 0 1; eq_ty a0; eq_ty b0; eq_ty p0;
    H'; eqv H' (ar p0) (v 9); H; eqv H (v 11) (transport_arrow a0 b0 (v 9))]
    H (ar (transport_path a0 b0 p0)) (v 11)
    [from a; to a; lhs a; lhs b; rhs a; rhs b; pf a; pf b; pf p; e; e_eq; original; compatibility].

Local Definition right_whisker_comparison
    (a b h : map_ (K := K)) (e e' c : Tm K) :=
  let a0 := mpv 0 1 2 in
  let b0 := mpv 0 1 3 in
  let h0 := mpv 1 4 5 in
  let H := edge_ty (v 0) (v 1) (v 2) (v 3) in
  let Q := edge_ty (v 0) (v 4) (tm (cmp a0 h0)) (tm (cmp b0 h0)) in
  FibData.under cell [star; star; ob 0 1; ob 0 1; star; ob 1 4; H; H; eqv H (v 6) (v 7)]
    Q (push a0 b0 (v 6) h0) (push a0 b0 (v 7) h0)
    [dom a; cod_ a; tm a; tm b; cod_ h; tm h; e; e'; c].

Local Definition right_unit_path (a : map_ (K := K)) (e : eq_ (K := K)) :=
  thn cell (pre_ cell a e) (one_r cell a).

Local Definition right_unit_arrow
    (a b : map_ (K := K)) (p : eq_ (K := K)) (e : Tm K) :=
  let a0 := mpv 1 0 2 in
  let b0 := mpv 1 0 3 in
  let H := edge_ty (v 1) (v 0) (v 2) (v 3) in
  let k0 := mpv 0 0 5 in
  let p0 := eqn (v 0) (v 0) (v 5) (tm (id_ (v 0))) (v 6) in
  let left := turn cell (right_unit_path a0 p0) in
  let right := turn cell (right_unit_path b0 p0) in
  FibData.under cell [star; star; ob 1 0; ob 1 0; H; ob 0 0; eq_ty p0]
    H (v 4) (transport_arrow left right (push a0 b0 (v 4) k0))
    [cod_ a; dom a; tm a; tm b; e; lhs p; pf p].

Local Definition associated_arrow
    (a b i r : map_ (K := K)) (e : Tm K) :=
  let a0 := mpv 0 1 4 in
  let b0 := mpv 0 1 5 in
  let H := edge_ty (v 0) (v 1) (v 4) (v 5) in
  let i0 := mpv 1 2 6 in
  let r0 := mpv 2 3 7 in
  let left := assoc cell a0 i0 r0 in
  let right := assoc cell b0 i0 r0 in
  let k := cmp i0 r0 in
  FibData.under cell [star; star; star; star; ob 0 1; ob 0 1; ob 1 2; ob 2 3; H]
    (edge_ty (v 0) (v 3) (lhs left) (lhs right))
    (push (cmp a0 i0) (cmp b0 i0) (push a0 b0 (v 8) i0) r0)
    (transport_arrow left right (push a0 b0 (v 8) k))
    [dom a; cod_ a; cod_ i; cod_ r; tm a; tm b; tm i; tm r; e].

(* Two successive transports along endpoints are the transport along
   their composite, with the specified comparisons on the arrows. *)
Local Definition endpoint_arrow_transport
    (a b c d : eq_ (K := K)) (original middle moved first second : Tm K) :=
  let a0 := eqn (v 0) (v 1) (v 2) (v 5) (v 7) in
  let b0 := eqn (v 0) (v 1) (v 3) (v 6) (v 8) in
  let c0 := eqn (v 0) (v 1) (v 11) (v 5) (v 13) in
  let d0 := eqn (v 0) (v 1) (v 12) (v 6) (v 14) in
  let H := edge_ty (v 0) (v 1) (v 2) (v 3) in
  let I := edge_ty (v 0) (v 1) (v 5) (v 6) in
  let J := edge_ty (v 0) (v 1) (v 11) (v 12) in
  FibData.under cell [star; star; ob 0 1; ob 0 1; H; ob 0 1; ob 0 1; eq_ty a0; eq_ty b0;
    I; eqv H (v 4) (transport_arrow a0 b0 (v 9)); ob 0 1; ob 0 1; eq_ty c0; eq_ty d0;
    J; eqv J (v 15) (transport_arrow c0 d0 (v 9))]
    H (v 4) (transport_arrow (thn cell a0 (turn cell c0)) (thn cell b0 (turn cell d0)) (v 15))
    [from a; to a; lhs a; lhs b; original; rhs a; rhs b; pf a; pf b;
      middle; first; lhs c; lhs d; pf c; pf d; moved; second].

Local Abbreviation P := (v 0).
Local Abbreviation G := (v 1).
Local Definition include_map := mp P G (v 2).
Local Definition retract_map := mp G P (v 3).
Local Definition retract_law := eqn P P (tm (cmp include_map retract_map)) (tm (id_ P)) (v 4).
Definition groupoid_retract_context :=
  ctx_of [star; star; ob 0 1; ob 1 0; eq_ty retract_law; datum_c st G; datum_r st cell G 5].
Local Abbreviation W := (v 7).
Local Definition f := mp W P (v 8).
Local Definition g := mp W P (v 9).
Definition retract_arrow_context :=
  fold_left (@extend K) [star; ob 7 0; ob 7 0; edge_ty W P (tm f) (tm g)] groupoid_retract_context.
Local Abbreviation e := (v 10).
Local Definition fk := cmp f include_map.
Local Definition gk := cmp g include_map.
Local Definition ek := push f g e include_map.
Local Definition groupoid_inv_args := subs [G; v 5; v 6; W; tm fk; tm gk; ek].
Local Definition path_in_G := eqn W G (tm fk) (tm gk) (subst_tm phi_bar groupoid_inv_args).
Local Definition law_in_G := subst_tm phi_eq groupoid_inv_args.
Local Definition twice := push fk gk ek retract_map.
Local Definition twice_path := post_ cell path_in_G retract_map.
Local Definition once := push f g e (cmp include_map retract_map).
Local Definition other_side := push fk gk (ar path_in_G) retract_map.
Local Definition arrow_post_arguments := subs [W; G; tm fk; tm gk; pf path_in_G; P; tm retract_map].
Local Definition arrow_post_comparison :=
  subst_tm (ArrowOfPath.arrow_of_postcomposition (N := Empty_set)) arrow_post_arguments.

Local Definition twice_path_law :=
  let H0 := edge_ty (v 0) (v 1) (v 2) (v 3) in
  FibData.under cell [star; star; ob 0 1; ob 0 1; H0; H0; H0;
    eqv H0 (v 5) (v 4); eqv H0 (v 5) (v 6)] H0 (v 4) (v 6)
    [W; P; lhs twice_path; rhs twice_path; ar twice_path; other_side; twice;
      arrow_post_comparison; right_whisker_comparison fk gk retract_map (ar path_in_G) ek law_in_G].

Local Definition left_assoc := assoc cell f include_map retract_map.
Local Definition right_assoc := assoc cell g include_map retract_map.
Local Definition left_unit := turn cell (right_unit_path f retract_law).
Local Definition right_unit := turn cell (right_unit_path g retract_law).
Local Definition left_endpoint := thn cell left_unit (turn cell left_assoc).
Local Definition right_endpoint := thn cell right_unit (turn cell right_assoc).
Local Definition compatibility :=
  endpoint_arrow_transport left_unit right_unit left_assoc right_assoc e once twice
    (right_unit_arrow f g retract_law e) (associated_arrow f g include_map retract_map e).
Definition retract_arrow_path :=
  pf (transport_path left_endpoint right_endpoint twice_path).
Definition retract_arrow_comparison :=
  arrow_transport_comparison left_endpoint right_endpoint twice_path twice twice_path_law e compatibility.
Definition retract_arrow_comparison_type :=
  eqv (edge_ty W P (tm f) (tm g))
    (arrow_of cell (hom W P) (tm f) (tm g) retract_arrow_path) e.

Theorem retract_arrow_path_ok :
  ok_tm K bare_kernel retract_arrow_context retract_arrow_path (eqv (hom W P) (tm f) (tm g)).
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Theorem retract_arrow_comparison_ok :
  ok_tm K bare_kernel retract_arrow_context retract_arrow_comparison retract_arrow_comparison_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Print Assumptions retract_arrow_path_ok.
Print Assumptions retract_arrow_comparison_ok.

Local Definition universal_retract_arguments :=
  subs (map v (seq 0 7) ++ [cot st P; end_a st P; end_b st P; ucell st P]).
Local Lemma universal_retract_arguments_ok :
  ok_sub K bare_kernel groupoid_retract_context universal_retract_arguments retract_arrow_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.

Definition groupoid_retract_path := subst_tm retract_arrow_path universal_retract_arguments.
Definition groupoid_retract_beta := subst_tm retract_arrow_comparison universal_retract_arguments.

Theorem groupoid_retract_data :
  (ok_tm K bare_kernel groupoid_retract_context groupoid_retract_path (datum_c st P) *
   ok_tm K bare_kernel groupoid_retract_context groupoid_retract_beta
     (subst_ty (datum_r st cell P 7) (sub_extend (ids 7) groupoid_retract_path)))%type.
Proof.
  split.
  - exact (tm_subst K bare_kernel _ _ _ universal_retract_arguments_ok eq_refl _ _ retract_arrow_path_ok).
  - exact (tm_subst K bare_kernel _ _ _ universal_retract_arguments_ok eq_refl _ _ retract_arrow_comparison_ok).
Qed.

Print Assumptions groupoid_retract_data.
