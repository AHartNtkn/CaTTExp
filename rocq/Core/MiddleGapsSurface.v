(* The surface model in a middle gap (S127 (i)).

   A cell c : a ≡ b between cells a, b in gap 2 of a binary map (MiddleGapsJ.v, G 2) has a
   type that is not of first or last gaps. refl_a is typed there, and its value in the
   generic environment is the identity of a, as SurfaceWords.v ([refl_has]) gives in every
   gap. So the words theorems, clause_sorted, clause_plain and clause_via no longer ask first
   or last gaps.

   |c| of the words (SortedWords.v, [bar]) has the type a → b of gap 0, which is not typed
   here; the typed |c| is the form at gap 2 (MiddleGapsJ.v, [arrow_at]). Both have the value
   of c ([bar_has] holds in every gap, and values do not see gaps), but the words do not
   contain the forms at a gap yet, nor composites of cells in a middle gap. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Cells Core.Contract Core.Multimap Core.Kernel Core.MiddleGapsJ.
From CaTTExp Require Core.SurfaceValue Surface.NormalForm.
From CaTTExp Require Import Core.KernelFaithful.
Import ListNotations.

Definition value_in D (t : Tm K) A := let e := SurfaceValue.generic_env (@rule_name nat) D in SurfaceValue.tm_value (@rule_name nat) t e (SurfaceValue.ty_value (@rule_name nat) A e).
Definition rfl := refl_ (@rule nat) (B 2) (var 5).
Definition bar_c := arrow_of (@rule nat) (B 2) (var 5) (var 6) (var 7).
Definition bar_at := arrow_at 2 (B 2) (var 5) (var 6) (var 7).
(* The type is not of first or last gaps *)
Example not_low : low_gaps (B 2) = false. Proof. reflexivity. Qed.
(* refl_a and the form of |c| at gap 2 are typed, |c| of the words is not *)
Example typed : ck (G 2) rfl (eqv (B 2) (var 5) (var 5)) = true /\ ck (G 2) bar_at (arrg (B 2) (var 5) (var 6) 2) = true /\ ck (G 2) bar_c (arr (B 2) (var 5) (var 6)) = false.
Proof. repeat split; vm_compute; reflexivity. Qed.
(* They are terms of the coherence rule: their contraction exists *)
Example coherence_terms : SurfaceValue.head (@rule_name nat) rfl <> None /\ SurfaceValue.head (@rule_name nat) bar_at <> None.
Proof. split; vm_compute; discriminate. Qed.
(* refl_a has the identity of a as value, and |c| the value of c *)
Example refl_value : value_in (G 2) rfl (eqv (B 2) (var 5) (var 5)) = NormalForm.Unit (SurfaceValue.leaf (SurfaceValue.generic 5 2)).
Proof. vm_compute. reflexivity. Qed.
Example bar_value : value_in (G 2) bar_at (arrg (B 2) (var 5) (var 6) 2) = SurfaceValue.leaf (SurfaceValue.generic 7 3) /\
  value_in (G 2) bar_c (arr (B 2) (var 5) (var 6)) = SurfaceValue.leaf (SurfaceValue.generic 7 3).
Proof. split; vm_compute; reflexivity. Qed.
