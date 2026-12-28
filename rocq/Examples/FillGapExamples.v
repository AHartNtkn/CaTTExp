(* Examples of Core/FillGap.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.ContractInduction Core.Brep Core.Multimap Core.StructureNames Core.Structures Core.MultimapStructures Core.Kernel Core.MultimapStructuresExamples Core.FibData Core.Equations Core.LastLifts Core.FillFormers.
Import ListNotations.
From CaTTExp Require Import Core.FillGap.
Local Abbreviation K := mhead.
Local Notation v := (@var K).
Local Notation under := (FibData.under m_rule).
Local Notation path := (path m_rule).
Local Notation turn := (turn m_rule).
Local Notation pre_ := (pre_ m_rule).
Local Notation post_ := (post_ m_rule).
Local Notation assoc := (assoc m_rule).

Example f1 : checks (add Elift [hT; eqv hT (v 10) (v 11)]) (fact1 g6 s5 (v 11) (v 12)) (PsT g6 s5 (Row 6 4 ++ [v 11])) = true.
Proof. vm_compute. reflexivity. Qed.
Example f2 : checks (add Elift [lT; eqv lT (v 9) (v 11)]) (fact2 g6 s5 (v 11) (v 12)) (PsT g6 s5 (with_l g6 s5 (v 11) (v 12))) = true.
Proof. vm_compute. reflexivity. Qed.
Example f3 : checks (add Elift [yT; eqv yT (v 7) (v 11)]) (fact3 g6 s5 (v 11) (v 12)) (PsT g6 s5 (with_y g6 s5 (v 11) (v 12))) = true.
Proof. vm_compute. reflexivity. Qed.
Example gap_ok : checks (ctx_of Fc) gap (hom GN L) = true.
Proof. vm_compute. reflexivity. Qed.
Example c1 : checks Gg (fact3 par s1 (v 9) (pf (u_ (v 8) (v 9)))) (PsT par s1 s2) = true. Proof. vm_compute. reflexivity. Qed.
Example c2 : checks Gg (fact2 par s2 (l2 (v 8) (v 9) (v 10)) (pf (k1 (v 8) (v 9) (v 10)))) (PsT par s2 s3) = true. Proof. vm_compute. reflexivity. Qed.
Example c3 : checks Gg (fact1 par s3 (nt s4 4) (theta_ (Gcell ++ [V8; v 8; tm (cod_ (v 8) (v 10)); v 9]))) (PsT par s3 s4) = true. Proof. vm_compute. reflexivity. Qed.
Example c4 : checks Gg (fact2 par s4 (v 11) (pf k2)) (PsT par s4 s5') = true. Proof. vm_compute. reflexivity. Qed.
Example c5 : checks Gg (fact1 par s5' (v 12) (rho_ (Gcell ++ [V8; v 11; tm cy8; v 12]))) (PsT par s5' w5) = true. Proof. vm_compute. reflexivity. Qed.
Example chain_ok : checks Gg (pf chain) (PsT par s1 w5) = true. Proof. vm_compute. reflexivity. Qed.
(* sect ; gap ≡ 1 *)
Example section_ok : checks Gc (pf eps) (eqv (hom L L) (comp L GN sect L gap) (one L)) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
