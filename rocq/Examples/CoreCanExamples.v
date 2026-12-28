(* Examples of Core/CoreCan.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Brep Core.Multimap Core.StructureNames Core.Structures Core.ShapeInputs Core.MultimapStructures Core.Products Core.Kernel Core.MultimapStructuresExamples.
From CaTTExp Require Core.ConeLists.
Import ListNotations.
From CaTTExp Require Import Core.CoreCan.
Local Abbreviation K := mhead.
Local Abbreviation n_cl := (@cone_list Empty_set).
Local Abbreviation n_pr := (@product Empty_set).

Example residual_parts : (checks empty II star, checks empty ev (arr star (tl_ [II; D1]) D1), checks empty oneI (arr star (tl_ []) II)) = (true, true, true).
Proof. vm_compute. reflexivity. Qed.
Example point_parts : (checks empty e0inv (eqv star Top Un), checks empty top2u (arr star Top Un),
  checks GX x2top (arr star X Top), checks empty u2II (arr star Un II)) = (true, true, true, true).
Proof. vm_compute. reflexivity. Qed.
Example f_typed : checks GX f (arr star X II) = true.
Proof. vm_compute. reflexivity. Qed.
Example multimaps_typed : (checks GX m1 (arr star (tl_ [X; D1]) X), checks GX m2 (arr star (tl_ [X; D1]) D1)) = (true, true).
Proof. vm_compute. reflexivity. Qed.
Example projections_typed : (checks GX p1 (arr star (tenAt X D1) X), checks GX p2 (arr star (tenAt X D1) D1)) = (true, true).
Proof. vm_compute. reflexivity. Qed.
Example can_typed : checks GX can (arr star (tenAt X D1) (prodAt X D1)) = true.
Proof. vm_compute. reflexivity. Qed.
Example core_with_can : checks (ctx [star]) (hl s_form 1 1 Ecore2 (ids 1)) star = true /\ ncx_ok 1 Ecore2 7 = true /\
  checks Ecore2 (hl s_lift 1 1 Ecore2 (ids 7)) (arr star (var 1) (hl s_form 1 1 Ecore2 (ids 1))) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.
Example core_entries :
  (checks (ctx [star]) (cgen 2) (arr star CoreC (var 0)),
   checks (ctx [star]) (cgen 3) (arr star CI CtI),
   checks (ctx [star]) (cgen 4) (arr star CI CtI),
   checks (ctx [star]) (cgen 5) (eqv (arr star CI CI) (comp CI CtI (cgen 3) CI canC) (one CI)),
   checks (ctx [star]) (cgen 6) (eqv (arr star Cl CtI) (comp Cl CtI etaC CtI (comp CtI CI canC CtI (cgen 4))) etaC))
  = (true, true, true, true, true).
Proof. vm_compute. reflexivity. Qed.
