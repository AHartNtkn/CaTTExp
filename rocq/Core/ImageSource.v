(* A source M ×_H M of an entry, where p : M → H is an earlier entry: a former at entries that are
   not carriers. It is the source of the last entry of the image of a map a : G → H
   (spec/kernel-summary.md §6, (fill)),
     (M; p : M → H; η : G → M; t : pr₁ ≡ pr₂ : M ×_H M → M),
   at its carriers and operations. The signature is one of (nat), whose context at t is typed
   ([image_nat_context]): S(h) at M ×_H M is 1⟨h⟩ over the entries M and p ([image_prefix]).
   p ends over Γ, so the first structure itself asks for a base with a cell pr₁ ≡ pr₂ over H (S138). *)
From Stdlib Require Import Lists.List Bool.Bool.
From CaTTExp Require Import Core.Syntax Core.Typing Core.StructureNames Core.Structures Core.Kernel Core.Desc Core.StructuresExamples.
Import ListNotations.
(* G, H, a : G → H, then M, p, η, t *)
Definition MM : Tm name := pull n_st (var 3) (var 1) (var 4) (var 3) (var 4).
Definition pr1 : Tm name := p_up n_st (var 3) (var 1) (var 4) (var 3) (var 4).
Definition pr2 : Tm name := p_down n_st (var 3) (var 1) (var 4) (var 3) (var 4).
Definition Eimage := ctx [star; star; ar 0 1; star; ar 3 1; ar 0 3; eqv (arr star MM (var 3)) pr1 pr2].
Example image_context : ctx_ok Eimage = true.
Proof. vm_compute. reflexivity. Qed.
Example image_signature : any_signature (K := name) n_st bare_same Kernel.multimap true 3 Eimage = true.
Proof. vm_compute. reflexivity. Qed.
Example image_prefix : classify (K := name) n_st bare_same Kernel.multimap 3 Eimage MM = Some p_open /\ open_top 3 MM = 5.
Proof. vm_compute. split; reflexivity. Qed.
Example image_nat_context : ctx_ok (ncx 3 Eimage 7) = true.
Proof. vm_compute. reflexivity. Qed.
(* An argument that is no entry: M ×_H M along the composite 1 ; p is refused *)
Definition along : Tm name := comp (var 3) (var 3) (one (var 3)) (var 1) (var 4).
Definition Eimage_term := ctx [star; star; ar 0 1; star; ar 3 1; arr star (pull n_st (var 3) (var 1) along (var 3) along) (var 3)].
Example image_term_refused : ctx_ok Eimage_term = true /\ any_signature (K := name) n_st bare_same Kernel.multimap true 3 Eimage_term = false.
Proof. vm_compute. split; reflexivity. Qed.
