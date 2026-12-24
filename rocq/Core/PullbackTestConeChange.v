(* A change of the test map preserves compatibility of ordinary cones.
   The comparison keeps the displayed higher path between their cells. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Contract Core.Cells Core.FibData Core.Subst Core.Equations.
Import ListNotations.
Local Abbreviation K := (head Empty_set).
Local Abbreviation v := (@var K).
Local Abbreviation cell := (@rule Empty_set).

Definition pullback_test_changed_cone (r g p : map_ (K := K)) (d t : eq_ (K := K)) :=
  path cell d [pre_ cell r t; turn cell (assoc cell r g p)].
Definition pullback_test_changed_comparison (z r' g : map_ (K := K)) (t : eq_ (K := K)) :=
  thn cell (post_ cell t g) (assoc cell z r' g).

Module Whiskering.
Local Definition z := mp (v 0) (v 1) (v 4).
Local Definition r' := mp (v 1) (v 2) (v 5).
Local Definition w := mp (v 2) (v 3) (v 6).
Local Definition res := mp (v 2) (v 3) (v 7).
Local Definition r := mp (v 0) (v 2) (v 9).
Local Definition c := eqn (v 2) (v 3) (tm w) (tm res) (v 8).
Local Definition b := eqn (v 0) (v 2) (tm r) (tm (cmp z r')) (v 10).
Local Definition before :=
  path cell (turn cell (assoc cell z r' w)) [turn cell (post_ cell b w); pre_ cell r c].
Local Definition after :=
  path cell (pre_ cell z (pre_ cell r' c))
    [turn cell (assoc cell z r' res); turn cell (post_ cell b res)].
Local Definition context :=
  ctx_of [star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 2 3; eq_ty c; ob 0 2; eq_ty b].
Local Definition type := eqv (eq_ty before) (pf before) (pf after).
Definition proof := coh_ cell context type (ids 11).
Theorem proof_ok : ok_tm K bare_kernel context proof type.
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
End Whiskering.

Module Reassociate.
Local Definition z := mp (v 0) (v 1) (v 5).
Local Definition r' := mp (v 1) (v 2) (v 6).
Local Definition g := mp (v 2) (v 3) (v 7).
Local Definition t := mp (v 3) (v 4) (v 8).
Local Definition r := mp (v 0) (v 2) (v 9).
Local Definition b := eqn (v 0) (v 2) (tm r) (tm (cmp z r')) (v 10).
Local Definition before :=
  path cell (turn cell (assoc cell z r' (cmp g t)))
    [turn cell (post_ cell b (cmp g t)); turn cell (assoc cell r g t)].
Local Definition after :=
  path cell (pre_ cell z (turn cell (assoc cell r' g t)))
    [turn cell (assoc cell z (cmp r' g) t);
      turn cell (post_ cell (pullback_test_changed_comparison z r' g b) t)].
Local Definition context :=
  ctx_of [star; star; star; star; star; ob 0 1; ob 1 2; ob 2 3; ob 3 4; ob 0 2; eq_ty b].
Local Definition type := eqv (eq_ty before) (pf before) (pf after).
Definition proof := coh_ cell context type (ids 11).
Theorem proof_ok : ok_tm K bare_kernel context proof type.
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
End Reassociate.

Module Distribute.
Local Definition z := mp (v 0) (v 1) (v 3).
Local Definition H : Ty K := ob 1 2.
Local Definition a := eqn (v 1) (v 2) (v 4) (v 5) (v 6).
Local Definition b := eqn (v 1) (v 2) (v 5) (v 7) (v 8).
Local Definition c := eqn (v 1) (v 2) (v 7) (v 9) (v 10).
Local Definition before := pre_ cell z (path cell a [b; c]).
Local Definition after := path cell (pre_ cell z a) [pre_ cell z b; pre_ cell z c].
Local Definition context :=
  ctx_of [star; star; star; ob 0 1; H; H; eq_ty a; H; eq_ty b; H; eq_ty c].
Local Definition type := eqv (eq_ty before) (pf before) (pf after).
Definition proof := coh_ cell context type (ids 11).
Theorem proof_ok : ok_tm K bare_kernel context proof type.
Proof. refine (snd (checks_sound K bare_kernel 65 _ _ _ _)); vm_compute; reflexivity. Qed.
End Distribute.

Local Definition D := v 0.
Local Definition E := v 1.
Local Definition A := v 2.
Local Definition W := v 3.
Local Definition V := v 4.
Local Definition S0 := v 5.
Local Definition z := mp D E (v 6).
Local Definition a := mp A S0 (v 7).
Local Definition w := mp W S0 (v 8).
Local Definition t := mp V S0 (v 9).
Local Definition g := mp W V (v 10).
Local Definition l := mp D A (v 11).
Local Definition r := mp D W (v 12).
Local Definition l' := mp E A (v 13).
Local Definition r' := mp E W (v 14).
Local Definition left := eqn D A (tm l) (tm (cmp z l')) (v 15).
Local Definition right := eqn D W (tm r) (tm (cmp z r')) (v 16).
Local Definition change_test := eqn W S0 (tm w) (tm (cmp g t)) (v 17).
Local Definition d' := eqn E S0 (tm (cmp l' a)) (tm (cmp r' w)) (v 18).
Local Definition d := eqn D S0 (tm (cmp l a)) (tm (cmp r w)) (v 19).
Local Definition solved :=
  path cell (post_ cell left a)
    [assoc cell z l' a; pre_ cell z d'; turn cell (assoc cell z r' w); turn cell (post_ cell right w)].
Definition pullback_test_cone_change_context :=
  ctx_of [star; star; star; star; star; star; ob 0 1; ob 2 5; ob 3 5; ob 4 5; ob 3 4;
    ob 0 2; ob 0 3; ob 1 2; ob 1 3; eq_ty left; eq_ty right; eq_ty change_test; eq_ty d'; eq_ty d;
    eqv (eq_ty d) (pf d) (pf solved)].
Local Definition right_new := pullback_test_changed_comparison z r' g right.
Local Definition source_new := pullback_test_changed_cone r g t d change_test.
Local Definition target_new := pullback_test_changed_cone r' g t d' change_test.
Local Definition solved_new :=
  path cell (post_ cell left a)
    [assoc cell z l' a; pre_ cell z target_new; turn cell (assoc cell z (cmp r' g) t);
      turn cell (post_ cell right_new t)].

Definition pullback_test_cone_change_type := eqv (eq_ty source_new) (pf source_new) (pf solved_new).
Local Definition adjusted_solved := pullback_test_changed_cone r g t solved change_test.
Local Definition normalized_context := Brep.take 19 pullback_test_cone_change_context.
Local Definition normalized_type := eqv (eq_ty source_new) (pf adjusted_solved) (pf solved_new).
Local Definition normalize_whisker :=
  subst_tm Whiskering.proof
    (subs [D; E; W; S0; tm z; tm r'; tm w; tm (cmp g t); pf change_test; tm r; pf right]).
Local Definition normalize_tail :=
  subst_tm Reassociate.proof (subs [D; E; W; V; S0; tm z; tm r'; tm g; tm t; tm r; pf right]).
Local Definition normalize_distribute :=
  let b := pre_ cell r' change_test in
  let c := turn cell (assoc cell r' g t) in
  subst_tm Distribute.proof
    (subs [D; E; S0; tm z; lhs d'; rhs d'; pf d'; rhs b; pf b; rhs c; pf c]).
Local Definition edge0 i j p := eqn (v 0) (v 1) (v i) (v j) (v p).
Local Definition replace_three (initial a b c final replacement : eq_ (K := K)) comparison :=
  let e := edge0 in
  let T := ob 0 1 in
  let full := eqv T (v 2) (v 7) in
  let triple := path cell (e 3 4 9) [e 4 5 10; e 5 6 11] in
  FibData.under cell [star; star; T; T; T; T; T; T; eq_ty (e 2 3 8);
    eq_ty (e 3 4 9); eq_ty (e 4 5 10); eq_ty (e 5 6 11); eq_ty (e 6 7 12);
    eq_ty (e 3 6 13); eqv (eq_ty triple) (pf triple) (v 13)] full
    (pf (path cell (e 2 3 8) [e 3 4 9; e 4 5 10; e 5 6 11; e 6 7 12]))
    (pf (path cell (e 2 3 8) [e 3 6 13; e 6 7 12]))
    [D; S0; lhs initial; rhs initial; rhs a; rhs b; rhs c; rhs final;
      pf initial; pf a; pf b; pf c; pf final; pf replacement; comparison].
Local Definition associate_three (p a b c q : eq_ (K := K)) :=
  let e := edge0 in
  let T := ob 0 1 in
  FibData.under cell [star; star; T; T; T; T; T; T; eq_ty (e 2 3 8);
    eq_ty (e 3 4 9); eq_ty (e 4 5 10); eq_ty (e 5 6 11); eq_ty (e 6 7 12)]
    (eqv T (v 2) (v 7))
    (pf (path cell (e 2 3 8) [path cell (e 3 4 9) [e 4 5 10; e 5 6 11]; e 6 7 12]))
    (pf (path cell (e 2 3 8) [e 3 4 9; e 4 5 10; e 5 6 11; e 6 7 12]))
    [D; S0; lhs p; rhs p; rhs a; rhs b; rhs c; rhs q; pf p; pf a; pf b; pf c; pf q].

Local Definition norm_first := thn cell (post_ cell left a) (assoc cell z l' a).
Local Definition norm_third := pre_ cell z d'.
Local Definition norm_fourth := turn cell (assoc cell z r' w).
Local Definition norm_fifth := turn cell (post_ cell right w).
Local Definition norm_sixth := pre_ cell r change_test.
Local Definition norm_seventh := turn cell (assoc cell r g t).
Local Definition norm_moved_label := pre_ cell z (pre_ cell r' change_test).
Local Definition norm_middle := turn cell (assoc cell z r' (cmp g t)).
Local Definition norm_final_relabel := turn cell (post_ cell right (cmp g t)).
Local Definition norm_reassoc := pre_ cell z (turn cell (assoc cell r' g t)).
Local Definition norm_reassoc' := turn cell (assoc cell z (cmp r' g) t).
Local Definition norm_last := turn cell (post_ cell right_new t).
Local Definition norm_first' := thn cell norm_first norm_third.
Local Definition norm_group := path cell norm_moved_label [norm_middle; norm_final_relabel].
Local Definition norm_tail_group := path cell norm_reassoc [norm_reassoc'; norm_last].
Local Definition norm_step_one := replace_three norm_first' norm_fourth norm_fifth norm_sixth norm_seventh norm_group normalize_whisker.
Local Definition norm_step_two := associate_three norm_first' norm_moved_label norm_middle norm_final_relabel norm_seventh.
Local Definition norm_front := thn cell norm_first' norm_moved_label.
Local Definition norm_step_three :=
  let j := edge0 in let F := ob 0 1 in
  let triple := path cell (j 3 4 8) [j 4 5 9; j 5 6 10] in
  FibData.under cell [star; star; F; F; F; F; F;
    eq_ty (j 2 3 7); eq_ty (j 3 4 8); eq_ty (j 4 5 9); eq_ty (j 5 6 10);
    eq_ty (j 3 6 11); eqv (eq_ty triple) (pf triple) (v 11)] (eqv F (v 2) (v 6))
    (pf (path cell (j 2 3 7) [j 3 4 8; j 4 5 9; j 5 6 10]))
    (pf (thn cell (j 2 3 7) (j 3 6 11)))
    [D; S0; lhs norm_front; rhs norm_front; rhs norm_middle; rhs norm_final_relabel;
      rhs norm_seventh; pf norm_front; pf norm_middle; pf norm_final_relabel; pf norm_seventh;
      pf norm_tail_group; normalize_tail].
Local Definition e i j := eqv (eqv (ob 0 1) (v 2) (v 3)) (v i) (v j).
Local Definition norm_end0 := path cell norm_first' [norm_group; norm_seventh].
Local Definition norm_end1 := path cell norm_front [norm_middle; norm_final_relabel; norm_seventh].
Local Definition norm_end2 := thn cell norm_front norm_tail_group.
Local Definition norm_end3 := path cell norm_front [norm_reassoc; norm_reassoc'; norm_last].
Local Definition norm_end4 := path cell norm_first [pre_ cell z target_new; norm_reassoc'; norm_last].
Local Definition norm_E0 := eqv (ob 0 1) (v 2) (v 3).
Local Definition norm_step_four :=
    let j := edge0 in let F := ob 0 1 in
    FibData.under cell [star; star; F; F; F; F; F;
      eq_ty (j 2 3 7); eq_ty (j 3 4 8); eq_ty (j 4 5 9); eq_ty (j 5 6 10)]
      (eqv F (v 2) (v 6))
      (pf (path cell (j 2 3 7) [path cell (j 3 4 8) [j 4 5 9; j 5 6 10]]))
      (pf (path cell (j 2 3 7) [j 3 4 8; j 4 5 9; j 5 6 10]))
      [D; S0; lhs norm_front; rhs norm_front; rhs norm_reassoc; rhs norm_reassoc'; rhs norm_last; pf norm_front; pf norm_reassoc; pf norm_reassoc'; pf norm_last].
Local Definition norm_step_five :=
    let j := edge0 in let F := ob 0 1 in
    let grouped := path cell (j 3 4 9) [j 4 5 10; j 5 6 11] in
    FibData.under cell [star; star; F; F; F; F; F; F; eq_ty (j 2 3 8);
      eq_ty (j 3 4 9); eq_ty (j 4 5 10); eq_ty (j 5 6 11); eq_ty (j 6 7 12);
      F; eq_ty (j 7 13 14); eq_ty (j 3 6 15); eqv (eq_ty grouped) (v 15) (pf grouped)]
      (eqv F (v 2) (v 13))
      (pf (path cell (j 2 3 8) [j 3 4 9; j 4 5 10; j 5 6 11; j 6 7 12; j 7 13 14]))
      (pf (path cell (j 2 3 8) [j 3 6 15; j 6 7 12; j 7 13 14]))
      [D; S0; lhs norm_first; rhs norm_first; rhs norm_third; rhs norm_moved_label; rhs norm_reassoc; rhs norm_reassoc';
       pf norm_first; pf norm_third; pf norm_moved_label; pf norm_reassoc; pf norm_reassoc'; rhs norm_last; pf norm_last;
       pf (pre_ cell z target_new); normalize_distribute].
Local Definition higher_join b x y p q :=
  FibData.under cell [star; star; ob 0 1; ob 0 1; norm_E0; norm_E0; norm_E0; e 4 5; e 5 6]
    norm_E0 (v 4) (v 6)
    [D; S0; lhs norm_first; rhs norm_last; b; x; y; p; q].
Local Definition joined_start :=
  higher_join (pf adjusted_solved) (pf norm_end0) (pf norm_end1) norm_step_one norm_step_two.
Local Definition joined_middle :=
  higher_join (pf norm_end1) (pf norm_end2) (pf norm_end3) norm_step_three norm_step_four.
Local Definition joined_end :=
  higher_join (pf norm_end1) (pf norm_end3) (pf norm_end4) joined_middle norm_step_five.
Local Definition normalized :=
  higher_join (pf adjusted_solved) (pf norm_end1) (pf norm_end4) joined_start joined_end.

Local Lemma normalized_ok : ok_tm K bare_kernel normalized_context normalized normalized_type.
Proof. refine (snd (checks_sound K bare_kernel 75 _ _ _ _)); vm_compute; reflexivity. Qed.

Local Definition combined_context :=
  let H0 := ob 0 1 in let F := eqv H0 (v 2) (v 3) in
  [star; star; H0; H0; H0; H0; F; F;
   eqv F (v 6) (v 7); eqv H0 (v 3) (v 4); eqv H0 (v 4) (v 5);
   eqv H0 (v 2) (v 5);
   eqv (eqv H0 (v 2) (v 5))
     (pf (path cell (edge0 2 3 7) [edge0 3 4 9; edge0 4 5 10])) (v 11)].
Definition pullback_test_cone_change :=
  FibData.under cell combined_context (eqv (ob 0 1) (v 2) (v 5))
    (pf (path cell (edge0 2 3 6) [edge0 3 4 9; edge0 4 5 10])) (v 11)
    [D; S0; lhs d; rhs d; rhs (pre_ cell r change_test); rhs source_new;
      pf d; pf solved; v 20; pf (pre_ cell r change_test); pf (turn cell (assoc cell r g t));
      pf solved_new; normalized].
Theorem pullback_test_cone_change_ok :
  ok_tm K bare_kernel pullback_test_cone_change_context pullback_test_cone_change pullback_test_cone_change_type.
Proof. refine (snd (checks_sound K bare_kernel 75 _ _ _ _)); vm_compute; reflexivity. Qed.
Print Assumptions pullback_test_cone_change_ok.
