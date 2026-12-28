(* Examples of Core/FibDataExamples.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Contract Core.Side Core.Cells Core.Maps Core.Definitions Core.Brep Core.Structures Core.Telescope Core.FibData.
Import ListNotations.
From CaTTExp Require Import Core.FibDataExamples.

Example comma_covered : signature (K := name) n_st Kernel.rule Kernel.bare_same Kernel.multimap false 3 comma_sig = true. Proof. reflexivity. Qed.
Example out_covered : signature (K := name) n_st Kernel.rule Kernel.bare_same Kernel.multimap false 3 out_sig = true. Proof. reflexivity. Qed.
Example cocart_covered : signature (K := name) n_st Kernel.rule Kernel.bare_same Kernel.multimap false 7 cocart_sig = true. Proof. reflexivity. Qed.
Example forth_accepted : checks name T 60 (extend (with_l l_ty) star) (var 7) star = true. Proof. vm_compute. reflexivity. Qed.
Example back_refused : checks name T 60 (extend (with_l (match l_ty with arr B a b => arr B b a | _ => star end)) star) (var 7) star = false. Proof. vm_compute. reflexivity. Qed.
Example chosen_arrow_accepted : checks name T 60 (extend (with_arrow (var 3) (var 5)) star) (var 9) star = true. Proof. vm_compute. reflexivity. Qed.
Example other_arrow_refused : let C := comma n_st (var 1) (var 0) (var 2) in let q := pr n_st (var 1) (var 0) (var 2) in
  checks name T 60 (extend (with_arrow q (coh (ctx_of [star; star; ob 0 1]) (arr (ob 0 1) (var 2) (var 2)) (subs [C; var 1; q]))) star) (var 9) star = false.
Proof. vm_compute. reflexivity. Qed.
