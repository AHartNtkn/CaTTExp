(* Dump PC(Θ) and, per entry of Θ, the kernel's precomposite pieces, for gen.py.
   Copy into rocq/Kernel/, set the diagram on the last line, and run
     rocq compile -Q . CaTTExp Kernel/Export.v > dump.txt
   from rocq/ (old kernel, rocq/Kernel/BrepPhi.v). Then
     python3 gen.py dump.txt qs > qs.v *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From CaTTExp Require Import Syntax Kernel.Names Kernel.Cones Kernel.BrepPhi Kernel.BrepPhiHigher.
Import ListNotations.
Local Notation K := kernel_name.
Section E.
Variable Θ : Ctx K.
Definition n := len Θ.
Definition PCx := precomp_ctx kernel_name_eqb [] Θ.
Definition CC := cone_ctx kernel_name_eqb [] Θ.
Definition tyx G i : Ty K := match lookup G i with Some A => A | None => star end.
(* per entry t: q_t (objects and arrows), the associator a2 (arrows), a1 = L ∗₀ p_t, and p_t's type in Cone(Θ; c) *)
Definition row (t : nat) : Tm K * Tm K * Tm K * Ty K :=
  let C := PCx in
  let L := var (2 * n + 2) in let TL := ty_of C L in
  let p := var (n + 1 + t) in
  let T := tyx Θ t in
  let q := match T with
    | star => whisker 0 0 TL L (ty_of C p) p
    | arr star _ _ => pc_comp kernel_name_eqb [] Θ [] t
    | _ => var 0 end in
  let a2 := match T with
    | arr star (var x) (var y) => coh (assoc_ctx) (assoc_ty) (subs_of [var (2 * n + 1); var n; L; var x; var (n + 1 + x); var y; var t])
    | _ => var 0 end in
  let a1 := whisker 0 (dim K T) TL L (ty_of C p) p in
  (q, a2, a1, tyx CC (n + 1 + t)).
Definition dump := (map (tyx PCx) (seq 0 (len PCx)), map row (seq 0 n)).
End E.
Eval vm_compute in dump D3.
