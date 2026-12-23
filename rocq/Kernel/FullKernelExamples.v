From Stdlib Require Import Lists.List.
From CaTTExp Require Import Syntax TypingWith GrayMarks Kernel.Rules Kernel.Brep Kernel.BrepPhi
  Kernel.Full Kernel.Names.
Import ListNotations.

(* FULL in the kernel of Kernel/Names.v, at ⊤ = lim_ε (BrepPhi.top_tm). *)
Definition T : Tm kernel_name := top_tm brep_phi.
Definition ctx (As : list (Ty kernel_name)) := fold_left (@extend kernel_name) As empty.
Definition Q := ctx [star].
Definition A0 : Ty kernel_name := arr star T (var 0).
Definition ixF := full_ix Q [] T (var 0) A0 (var 1).
Definition Fu ms (L : Tm kernel_name) := full_at full ms ixF (subs [L]).
Definition Io ms (L : Tm kernel_name) := iota_at full ms ixF (subs [L]).
Definition infer ms G t := infer_term (kernel_fuel G t) no_definitions ms G t.
Definition judge ms G t := judge_term no_definitions ms G t.

Example full_typed : infer [] Q (Fu [inv] (var 0)) = Some star /\
  infer [] Q (Io [inv] (var 0)) = Some (arr star (Fu [inv] (var 0)) (var 0)).
Proof. split; vm_compute; reflexivity. Qed.
(* (FULL-mark) through the kernel's hook: u ; ι is inv for a point u : ⊤ → Full *)
Definition G1 := ctx [star; arr star T (Fu [inv] (var 0))].
Definition p1 := comp T (Fu [inv] (var 0)) (var 1) (var 0) (Io [inv] (var 0)).
Example point_marked : infer [] G1 p1 = Some (arr star T (var 0)) /\ jinv (judge [] G1 p1) = true.
Proof. split; vm_compute; reflexivity. Qed.
(* A T that is not ⊤ is refused *)
Example full_needs_top : primitive_rule (full (mk_full f_form [inv]))
  (full_ix (ctx [star; star]) [] (var 1) (var 0) (arr star (var 1) (var 0)) (var 2)) = None.
Proof. reflexivity. Qed.
Print Assumptions point_marked.
