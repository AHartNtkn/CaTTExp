(* Checks of Core/PlanarCoh.v, in a table with only its rows. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Side Core.Contract Core.Multimap Core.PlanarCoh.
Import ListNotations.

Local Abbreviation K := mm_name.
Definition pc_table : table K := {|
  term_rows := planar_rows (fun p => p) Some; type_rows := fun _ _ => None;
  same_name := mm_eqb; same_name_sound := mm_eqb_sound;
  pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation |}.
Definition accepts := checks K pc_table 3.
Definition typed G t := infer K pc_table (check_premises K pc_table 3) G t.
(* Controls: a refusal below must not come from an ill-typed context or type *)
Definition ctx_ok G := check_ctx K pc_table (check_premises K pc_table 3) G.
Definition ty_ok G A := andb (ctx_ok G) (check_ty K pc_table (check_premises K pc_table 3) G A).

Definition sl (ts : list (Tm K)) : Sub K := fold_left (@sub_extend K) ts sub_empty.
Definition lst vs : Tm K := objlist (fun p => p) vs.
Definition hom vs z : Ty K := arr star (lst vs) (var z).
Definition psub a b c ts : Tm K := former (mm_psub a b c) d_nil (sl ts).
(* The labels: every cell that can be contracted, as Core/Contract.v chooses them *)
Definition slot (P : Ctx K) (A : Ty K) : Tm K := former slot_coh (d_ctx P (labels_for (prefl (fun p => p)) P) (d_ty A d_nil)) (ids (len P)).

(* x y z = 0 1 2, f : x → y (3), g : y → z (4), h : x → z (5) *)
Definition base : Ctx K := extend (extend (extend (stars 3) (hom [0] 1)) (hom [1] 2)) (hom [0] 2).
Definition gf : Tm K := psub 0 0 0 [var 1; var 0; var 2; var 4; var 3].
Example gf_typed : accepts base gf (hom [0] 2) = true.
Proof. vm_compute. reflexivity. Qed.

(* c : g ∘ f ≡ h (6). A node equal to a composite contracts: h := g ∘ f. *)
Definition E : Ctx K := extend base (eqv (hom [0] 2) gf (var 5)).
Definition h_to_gf : Ty K := arr (hom [0] 2) (var 5) gf.
Example node_equal_to_composite : accepts E (slot E h_to_gf) h_to_gf = true.
Proof. vm_compute. reflexivity. Qed.
(* The same at the type ≡ *)
Definition h_eq_gf : Ty K := eqv (hom [0] 2) (var 5) gf.
Example node_equal_to_composite_eqv : accepts E (slot E h_eq_gf) h_eq_gf = true.
Proof. vm_compute. reflexivity. Qed.
(* Without c, h and g ∘ f are not joined *)
Example without_the_cell_control : ty_ok base h_to_gf = true.
Proof. vm_compute. reflexivity. Qed.
Example without_the_cell_refused : typed base (slot base h_to_gf) = None.
Proof. vm_compute. reflexivity. Qed.
(* A cell in the other direction, h ≡ g ∘ f, contracts too *)
Definition E' : Ctx K := extend base (eqv (hom [0] 2) (var 5) gf).
Example other_direction : accepts E' (slot E' h_to_gf) h_to_gf = true.
Proof. vm_compute. reflexivity. Qed.

(* (P4): an ≡ between objects is refused. x y = 0 1, c : x ≡ y, f : x → y *)
Definition O : Ctx K := extend (extend (stars 2) (eqv star (var 0) (var 1))) (hom [0] 1).
Example object_eqv_control : ty_ok O (arr (hom [0] 1) (var 3) (var 3)) = true.
Proof. vm_compute. reflexivity. Qed.
Example object_eqv_refused : typed O (slot O (arr (hom [0] 1) (var 3) (var 3))) = None.
Proof. vm_compute. reflexivity. Qed.

(* Both ends composites: no contraction, so refused (the rewriting form is not
   in the kernel). x y z = 0 1 2, f f' : x → y (3, 4), g : y → z (5),
   c : g ∘ f ≡ g ∘ f' (6), type g ∘ f ⇒ g ∘ f'. *)
Definition C2 : Ctx K := extend (extend (extend (extend (stars 3) (hom [0] 1)) (hom [0] 1)) (hom [1] 2))
  (eqv (hom [0] 2) (psub 0 0 0 [var 1; var 0; var 2; var 5; var 3]) (psub 0 0 0 [var 1; var 0; var 2; var 5; var 4])).
Example composite_ends_control :
  ty_ok C2 (arr (hom [0] 2) (psub 0 0 0 [var 1; var 0; var 2; var 5; var 3]) (psub 0 0 0 [var 1; var 0; var 2; var 5; var 4])) = true.
Proof. vm_compute. reflexivity. Qed.
Example composite_ends_refused :
  typed C2 (slot C2 (arr (hom [0] 2) (psub 0 0 0 [var 1; var 0; var 2; var 5; var 3]) (psub 0 0 0 [var 1; var 0; var 2; var 5; var 4]))) = None.
Proof. vm_compute. reflexivity. Qed.

(* The bare cases of Core/MultimapExamples.v are unchanged: interchange *)
Definition P : Ctx K := extend (extend (extend (stars 5) (hom [0; 1] 2)) (hom [3] 0)) (hom [4] 1).
Definition g_first := psub 1 0 0 [var 3; var 1; var 4; var 2; psub 0 0 1 [var 0; var 1; var 3; var 2; var 5; var 6]; var 7].
Definition h_first := psub 0 0 1 [var 0; var 4; var 3; var 2; psub 1 0 0 [var 0; var 1; var 4; var 2; var 5; var 7]; var 6].
Definition interchange : Ty K := arr (hom [3; 4] 2) g_first h_first.
Example interchange_typed : accepts P (slot P interchange) interchange = true.
Proof. vm_compute. reflexivity. Qed.
(* Now also as an ≡ *)
Example interchange_eqv : accepts P (slot P (eqv (hom [3; 4] 2) g_first h_first)) (eqv (hom [3; 4] 2) g_first h_first) = true.
Proof. vm_compute. reflexivity. Qed.
(* Two different nodes are still not joined *)
Definition Q : Ctx K := extend (extend (stars 2) (hom [0] 1)) (hom [0] 1).
Example distinct_control : ty_ok Q (arr (hom [0] 1) (var 2) (var 3)) = true.
Proof. vm_compute. reflexivity. Qed.
Example distinct_refused : typed Q (slot Q (arr (hom [0] 1) (var 2) (var 3))) = None.
Proof. vm_compute. reflexivity. Qed.


(* A dropped impure end. x y z f g = 0 … 4, β : g ∘ f ⇒ g ∘ f (5), and
   c : u ≡ β (6) with u the planar coherence g ∘ f ⇒ g ∘ f itself, which is not
   a head of §8.1. Contraction puts β := u and drops it, so slot_side alone
   accepts; the check of heads before contraction refuses. *)
Definition fg : Ctx K := extend (extend (stars 3) (hom [0] 1)) (hom [1] 2).
Definition loop : Ty K := arr (hom [0] 2) gf gf.
Definition u : Tm K := slot fg loop.
Definition D' : Ctx K := extend (extend fg loop) (eqv loop u (var 5)).
Example dropped_end_control : ctx_ok D' = true.
Proof. vm_compute. reflexivity. Qed.
Example dropped_end_slot_side :
  match pcontract (fun p => p) D' (labels_for (prefl (fun p => p)) D') with
  | Some (D0, kappa, _) => slot_side Some D0 (subst_ty loop kappa)
  | None => false end = true.
Proof. vm_compute. reflexivity. Qed.
Example dropped_end_refused : planar_accept (fun p => p) Some D' (labels_for (prefl (fun p => p)) D') loop = false.
Proof. vm_compute. reflexivity. Qed.
Example dropped_end_untyped : typed D' (slot D' loop) = None.
Proof. vm_compute. reflexivity. Qed.
