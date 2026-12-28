(* Examples of Core/KernelDecidable.v, checked by computation. No theorem uses them, so they are
   built by _RocqExamples and not by the default build (rocq/README.md). *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.CellsTyped Core.Contract Core.ContractTable Core.Maps Core.Definitions Core.Registry Core.Multimap Core.StructureNames Core.CheckerComplete Core.RuleDecidable Core.DefinitionsDecidable Core.ConeListsDecidable Core.MultimapDecidable Core.StructuresDecidable Core.ShapeInputs Core.ShapeInputsDecidable Core.Desc Core.Shared Core.Kernel.
From CaTTExp Require Core.ConeLists Core.Products.
Import ListNotations.
From CaTTExp Require Import Core.StructuresExamples.
From CaTTExp Require Import Core.KernelDecidable.
Local Notation K := (head N).
Local Notation KT := (kernel eq_name eq_sound).
Local Notation K := (head Empty_set).
Local Notation K := (head nat).
Local Notation K := (head Empty_set).

Example middle_gap : (map (fun g => run g g) [0; 1; 2; 3], run 2 0) = ([true; true; true; false], false).
Proof. vm_compute. reflexivity. Qed.
Example residual : (dec two form star, dec two ev (ev_ty [form; var 1]), dec E (at_ (ConeLists.cl_cell 2 1 0) (ids 4)) cell_ty) = (true, true, true).
Proof. vm_compute. reflexivity. Qed.
Example residual_refused : (dec two ev (ev_ty [var 1; form]), dec two (former (cone_list (ConeLists.cl_form 2)) (d_ctx (src [var 2; var 2]) [] d_nil) (ids 2)) star) = (false, false).
Proof. vm_compute. reflexivity. Qed.
Example named_graft : map (kernel_list_dec Nat.eqb sound) [[(defined 1, second); (defined 0, first)]; [(defined 1, second)]; [(product (Products.pr_eqv 1), first)]] = [true; false; false].
Proof. vm_compute. reflexivity. Qed.
Example natural_numbers : (dec P1 U star, dec P1 zero (arr star (var 0) U), dec Enat lift (arr star U (var 1))) = (true, true, true).
Proof. vm_compute. reflexivity. Qed.
Example zero_refused : dec P1 zero (arr star U (var 0)) = false.
Proof. vm_compute. reflexivity. Qed.
Example lift_at_succ : option_map (fun A => (dec Enat at_succ A, dec Enat at_succ (arr star U (var 1)))) (candidate _ T Enat at_succ) = Some (true, false).
Proof. vm_compute. reflexivity. Qed.
Example product_runs : (dec empty e (eqv star unit_ top_), dec empty e (eqv star top_ unit_)) = (true, false).
Proof. vm_compute. reflexivity. Qed.
Example shape_runs : (dec A01 l (fmap structure multimap 0 0 1), dec A01 l (mty multimap 0 1)) = (true, false).
Proof. vm_compute. reflexivity. Qed.
Example descent_runs : option_map (fun A => (dec G first_datum A, dec G first_datum star)) (candidate _ T G first_datum) = Some (true, false).
Proof. vm_compute. reflexivity. Qed.
