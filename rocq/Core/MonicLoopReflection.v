(* A monic map reflects the identity of a loop. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.ContractInduction Core.Cells Core.FibData Core.Subst Core.Equations
  Core.Desc Core.GroupoidFibrations Core.MonicCancellation.
From CaTTExp Require Import Core.LoopNaturality Core.LoopRecursors Core.LoopTransport Core.PostcompositionArrowPath.
Import ListNotations.
Module N := LoopNaturality.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Empty_set).
Local Abbreviation cell := (@rule Empty_set).
Local Definition A := v 0.
Local Definition B := v 1.
Local Definition m := mp A B (v 2).
Local Definition W := v 5.
Local Definition x := v 6.
Local Definition H := hom W A.
Local Definition alpha := v 7.
Local Definition loop_type := arr H x x.
Local Definition x_m := comp W A x B (tm m).
Local Definition alpha_m := whisker W A x x alpha B (tm m).
Local Definition eta := unit_ (hom W B) x_m.
Local Definition image_type := arr (hom W B) x_m x_m.
Local Definition kernel_pair := pull st A B (tm m) A (tm m).
Local Definition mono := eqn kernel_pair A
  (p_up st A B (tm m) A (tm m)) (p_down st A B (tm m) A (tm m)) (v 3).
Local Definition mono_over := post_ cell mono m.
Definition monic_loop_context :=
  ctx_of [star; star; ob 0 1; eq_ty mono;
    eqv (eq_ty mono_over) (pf mono_over) (p_cell st A B (tm m) A (tm m));
    star; hom W A; loop_type; eqv image_type alpha_m eta].
Local Abbreviation G := monic_loop_context.

Local Definition args e := subs [W; A; x; e].
Local Definition L := subst_tm free_loop (subs [W]).
Local Definition z := subst_tm loop_point (subs [W]).
Local Definition a := subst_tm loop_arrow (subs [W]).
Local Definition constant := unit_ H x.
Local Definition s := mp L A (subst_tm loop_rec (args alpha)).
Local Definition k := mp L A (subst_tm loop_rec (args constant)).
Local Definition s_comp := subst_tm loop_rec_postcomposition (subs [W; A; x; alpha; B; tm m]).
Local Definition k_comp := subst_tm loop_rec_postcomposition (subs [W; A; x; constant; B; tm m]).
Local Definition image_constant := whisker W A x x constant B (tm m).
Local Definition image_constant_law :=
  let h := ob 0 1 in let ha := ob 0 2 in
  let e := unit_ h (v 3) in
  let f := comp (v 0) (v 1) (v 3) (v 2) (v 4) in
  FibData.under cell [star; star; star; h; ob 1 2] (arr ha f f)
    (whisker (v 0) (v 1) (v 3) (v 3) e (v 2) (v 4)) (unit_ ha f)
    [W; A; B; x; tm m].
Local Definition rec_B e := subst_tm loop_rec (subs [W; B; x_m; e]).
Local Definition move_loop a b e :=
  let D : Ctx K := ctx_of [star; star; ob 0 1; arr (ob 0 1) (v 2) (v 2)] in
  let H0 := arr (ob 0 1) (v 2) (v 2) in
  let L0 := free_loop in
  let r x := subst_tm loop_rec (subs [v 0; v 1; v 2; x]) in
  let C := eqv (hom L0 (v 1)) (r (v 3)) (r (v 4)) in
  ind cell D H0 (v 3) C false
    (subs [W; B; x_m; a; b; e; refl_ cell (hom L B) (rec_B a)]).
Local Definition to_const := eqn L B (rec_B alpha_m) (rec_B eta) (move_loop alpha_m eta (v 8)).
Local Definition from_const := eqn L B (rec_B image_constant) (rec_B eta)
  (move_loop image_constant eta image_constant_law).
Local Definition over_s := eqn L B (tm (cmp s m)) (rec_B alpha_m) s_comp.
Local Definition over_k := eqn L B (tm (cmp k m)) (rec_B image_constant) k_comp.
Local Definition compared := path cell over_s [to_const; turn cell from_const; turn cell over_k].
Local Definition cancel_args := subs [A; B; tm m; L; tm s; tm k; pf compared; v 3; v 4].
Local Lemma cancel_args_ok : ok_sub K bare_kernel G cancel_args monic_cancellation_context.
Proof.
  apply (check_sub_sound K bare_kernel (check_premises K bare_kernel 60)
    (check_premises_sound K bare_kernel 60)). vm_compute. reflexivity.
Qed.
Local Definition compare := subst_tm monic_cancellation_path cancel_args.
Local Definition z_s := comp W L z A (tm s).
Local Definition z_k := comp W L z A (tm k).
Local Definition read_s := whisker W L z z a A (tm s).
Local Definition read_k := whisker W L z z a A (tm k).
Local Definition βs := subst_tm loop_rec_point (args alpha).
Local Definition βk := subst_tm loop_rec_point (args constant).
Local Definition read_s_law := subst_tm loop_rec_arrow (args alpha).
Local Definition read_k_law := subst_tm loop_rec_arrow (args constant).
Local Definition z_s_k :=
  pre_ cell (mp W L z) (eqn L A (tm s) (tm k) compare).
Local Definition induced_arrow :=
  subst_tm postcomposition_arrow_path (subs [W; L; A; z; z; a; tm s; tm k; compare]).
Local Definition s_inv := pf (turn cell (eqn W A z_s x βs)).
Local Definition k_inv := pf (turn cell (eqn W A z_k x βk)).
Local Definition transport src dst p t := transport_loop W A src dst p t.
Local Definition read_k_trivial :=
  subst_tm transport_reflects_unit (subs [W; A; x; z_k; k_inv; read_k; read_k_law]).
Local Definition general_congruence p q a b e e' c :=
  let H0 := ob 0 1 in
  let T := arr H0 (v 2) (v 3) in let U := arr H0 (v 4) (v 5) in
  let carry_ f := carry (v 0) (v 1) (v 4) (v 5) (v 2) (v 3) (v 6) (v 7) f in
  FibData.under cell [star; star; H0; H0; H0; H0;
    eqv H0 (v 4) (v 2); eqv H0 (v 5) (v 3); T; T; eqv T (v 8) (v 9)]
    U (carry_ (v 8)) (carry_ (v 9)) [W; A; a; a; b; b; p; q; e; e'; c].
Local Definition unit_s := unit_ H z_s.
Local Definition unit_k := unit_ H z_k.
Local Definition read_s_trivial :=
  N.join_arrows W A z_s z_s read_s (transport z_s z_k (pf z_s_k) read_k) unit_s
    induced_arrow
    (N.join_arrows W A z_s z_s (transport z_s z_k (pf z_s_k) read_k)
      (transport z_s z_k (pf z_s_k) unit_k) unit_s
      (general_congruence (pf z_s_k) (pf z_s_k) z_k z_s read_k unit_k read_k_trivial)
      (subst_tm transport_loop_unit (subs [W; A; z_s; z_k; pf z_s_k]))).
Local Definition s_reversed :=
  let H0 := ob 0 1 in let T := arr H0 (v 2) (v 3) in
  FibData.under cell [star; star; H0; H0; T; T; eqv T (v 4) (v 5)] T (v 5) (v 4)
    [W; A; x; x; transport x z_s s_inv read_s; alpha; read_s_law].
Definition monic_loop_reflection :=
  N.join_arrows W A x x alpha (transport x z_s s_inv read_s) constant s_reversed
    (N.join_arrows W A x x (transport x z_s s_inv read_s)
      (transport x z_s s_inv unit_s) constant
      (general_congruence s_inv s_inv z_s x read_s unit_s read_s_trivial)
      (subst_tm transport_loop_unit (subs [W; A; x; z_s; s_inv]))).
Definition monic_loop_reflection_type := eqv loop_type alpha constant.
Theorem monic_loop_reflection_ok :
  ok_tm K bare_kernel G monic_loop_reflection monic_loop_reflection_type.
Proof. refine (snd (checks_sound K bare_kernel 60 _ _ _ _)). vm_compute. reflexivity. Qed.
Print Assumptions monic_loop_reflection_ok.
