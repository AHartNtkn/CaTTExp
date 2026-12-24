(* Restrict the evaluation of a family map along changes of both label bases. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.Kernel
  Core.Desc Core.Structures Core.StructureNames Core.FibData Core.Equations
  Core.UniverseFamilyMaps Core.CommaMaps.
From CaTTExp Require Core.Fill.
Import ListNotations.

Local Abbreviation K := Fill.K.
Local Abbreviation v := (@var K).
Local Abbreviation st := (@structure Fill.fill_name).
Local Abbreviation cell := (@rule Fill.fill_name).
Local Abbreviation A := (v 0).
Local Abbreviation B := (v 1).
Local Abbreviation f := (v 2).
Local Abbreviation F := (v 3).
Local Abbreviation C := (v 4).
Local Abbreviation q := (v 5).
Local Abbreviation W := (v 6).
Local Abbreviation R := (v 7).
Local Abbreviation u := (v 8).
Local Abbreviation x := (v 9).
Local Abbreviation S := (v 10).
Local Abbreviation w := (v 11).
Local Abbreviation y := (v 12).
Local Definition x_B := cmp (mp W R x) (mp R B u).
Local Definition y_C := cmp (mp W S y) (mp S C w).
Local Abbreviation V := (source_extension A B f W (tm x_B)).
Local Definition label_V := mp V W (extension_label A B f W (tm x_B)).
Local Definition old_evaluation := mp V F (v 13).
Local Definition old_triangle :=
  eqn V C (tm (cmp old_evaluation (mp F C q))) (tm (cmp label_V y_C)) (v 14).
Definition family_evaluation_restriction_context : Ctx K :=
  ctx_of [star; star; ob 0 1; star; star; ob 3 4; star; star; ob 7 1; ob 6 7;
    star; ob 10 4; ob 6 10; hom V F; eq_ty old_triangle].

Local Abbreviation P := (pull st A B f R u).
Local Abbreviation U := (source_extension P R (p_down st A B f R u) W x).
Local Abbreviation Y := (pull st F C q S w).
Local Definition label_U := mp U W (extension_label P R (p_down st A B f R u) W x).
Local Definition source_restriction_arguments := subs [A; B; f; W; R; u; x].
Local Definition source_map :=
  mp U V (subst_tm restricted_comma_map source_restriction_arguments).
Local Definition source_label_comparison :=
  eqn U W (tm (cmp label_U (id_ W))) (tm (cmp source_map label_V))
    (subst_tm (restricted_comma_map_label Fill.fill_eqb) source_restriction_arguments).
Local Definition source_triangle :=
  thn cell (turn cell (one_r cell label_U)) source_label_comparison.
Local Definition target_evaluation := cmp source_map old_evaluation.
Local Definition target_label := cmp label_U (mp W S y).
Local Definition target_triangle :=
  let out := mp F C q in
  path cell (assoc cell source_map old_evaluation out)
    [pre_ cell source_map old_triangle; turn cell (assoc cell source_map label_V y_C);
      post_ cell (turn cell source_triangle) y_C;
      turn cell (assoc cell label_U (mp W S y) (mp S C w))].

Definition restricted_family_evaluation :=
  pair_ st F C q S w U (tm target_evaluation) (tm target_label) (pf target_triangle).
Definition restricted_family_evaluation_label :=
  pair_down st cell F C q S w U (tm target_evaluation) (tm target_label) (pf target_triangle).

Theorem restricted_family_evaluation_ok :
  ok_tm K Fill.base family_evaluation_restriction_context restricted_family_evaluation (hom U Y).
Proof. refine (snd (checks_sound K Fill.base 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Theorem restricted_family_evaluation_label_ok :
  ok_tm K Fill.base family_evaluation_restriction_context restricted_family_evaluation_label
    (eqv (hom U S) (tm target_label)
      (comp U Y restricted_family_evaluation S (p_down st F C q S w))).
Proof. refine (snd (checks_sound K Fill.base 60 _ _ _ _)). vm_compute. reflexivity. Qed.

Print Assumptions restricted_family_evaluation_ok.
Print Assumptions restricted_family_evaluation_label_ok.
