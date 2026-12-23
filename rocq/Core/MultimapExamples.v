(* Checks of Core/Multimap.v, in a table with only its rows, at the kernel's
   side conditions for (coh). From Kernel/MultimapExamples.v and
   Kernel/SlotCohExamples.v, restated. *)
From Stdlib Require Import Lists.List.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Side Core.Multimap.
Import ListNotations.

Local Abbreviation K := mm_name.
Definition mm_table : table K := {|
  term_rows := mm_rows (fun p => p) Some; type_rows := fun _ _ => None;
  same_name := mm_eqb; same_name_sound := mm_eqb_sound;
  pasting := is_pasting; coherence_case := gray_coherence; operation_case := gray_operation |}.
Definition accepts := checks K mm_table 3.
Definition typed G t := infer K mm_table (check_premises K mm_table 3) G t.

Definition sl (ts : list (Tm K)) : Sub K := fold_left (@sub_extend K) ts sub_empty.
Definition lst vs : Tm K := objlist (fun p => p) vs.
Definition hom vs z : Ty K := arr star (lst vs) (var z).
Definition psub a b c ts : Tm K := former (mm_psub a b c) d_nil (sl ts).
Definition slot (P : Ctx K) (A : Ty K) : Tm K := former slot_coh (d_ctx P [] (d_ty A d_nil)) (ids (len P)).

(* ---- Lists and planar substitution ---- *)

(* f : ⟪A, X, B⟫ → Z and g : ⟪C, D⟫ → X give ⟪A, C, D, B⟫ → Z.
   A X B C D Z f g = 0 … 7. *)
Definition G : Ctx K := extend (extend (stars 6) (hom [0; 1; 2] 5)) (hom [3; 4] 1).
Definition composite : Tm K := psub 1 1 1 (map var [0; 1; 2; 3; 4; 5; 6; 7]).
Example composite_typed : accepts G composite (hom [0; 3; 4; 2] 5) = true.
Proof. vm_compute. reflexivity. Qed.
(* f's input list in the wrong order *)
Definition G_bad : Ctx K := extend (extend (stars 6) (hom [1; 0; 2] 5)) (hom [3; 4] 1).
Example wrong_slot_refused : typed G_bad composite = None.
Proof. vm_compute. reflexivity. Qed.
(* A singleton list is the object itself: g : ⟪C, D⟫ → X into f : X → Z *)
Definition G1 : Ctx K := extend (extend (stars 4) (hom [0] 3)) (hom [1; 2] 0).
Example unary_typed : accepts G1 (psub 0 1 0 (map var [0; 1; 2; 3; 4; 5])) (hom [1; 2] 3) = true.
Proof. vm_compute. reflexivity. Qed.
(* The list former is never applied to one object *)
Example singleton_refused : typed (stars 1) (former (mm_list 0) d_nil (sl [var 0])) = None.
Proof. vm_compute. reflexivity. Qed.

(* ---- (SLOT-coh) ---- *)

(* Interchange of disjoint slots. X Y Z A B = 0 … 4, f : ⟪X, Y⟫ → Z,
   g : A → X, h : B → Y. *)
Definition P : Ctx K := extend (extend (extend (stars 5) (hom [0; 1] 2)) (hom [3] 0)) (hom [4] 1).
Definition g_first := psub 1 0 0 [var 3; var 1; var 4; var 2; psub 0 0 1 [var 0; var 1; var 3; var 2; var 5; var 6]; var 7].
Definition h_first := psub 0 0 1 [var 0; var 4; var 3; var 2; psub 1 0 0 [var 0; var 1; var 4; var 2; var 5; var 7]; var 6].
Definition interchange : Ty K := arr (hom [3; 4] 2) g_first h_first.
Example interchange_typed : accepts P (slot P interchange) interchange = true.
Proof. vm_compute. reflexivity. Qed.
(* At a larger context, by substitution *)
Definition P' : Ctx K := extend P star.
Example interchange_at : accepts P' (former slot_coh (d_ctx P [] (d_ty interchange d_nil)) (ids 8)) interchange = true.
Proof. vm_compute. reflexivity. Qed.
Example faces_typed : accepts P g_first (hom [3; 4] 2) = true.
Proof. vm_compute. reflexivity. Qed.

(* Two different nodes are not joined: f, g : X → Z, type f ⇒ g *)
Definition Q : Ctx K := extend (extend (stars 2) (hom [0] 1)) (hom [0] 1).
Definition distinct : Ty K := arr (hom [0] 1) (var 2) (var 3).
Example distinct_well_formed : accepts Q (var 3) (hom [0] 1) = true.
Proof. vm_compute. reflexivity. Qed.
Example distinct_refused : typed Q (slot Q distinct) = None.
Proof. vm_compute. reflexivity. Qed.
(* The type must be a cell type between multimaps *)
Example reversal_refused : typed (stars 1) (slot (stars 1) (arr star (var 0) (var 0))) = None.
Proof. vm_compute. reflexivity. Qed.
(* Fullness: a node that occurs in neither face *)
Definition S : Ctx K := extend P (hom [3] 0).
Example unused_refused : typed S (slot S interchange) = None.
Proof. vm_compute. reflexivity. Qed.
(* A labelled cell variable is not in this file: an index with a label is refused *)
Example labelled_refused : typed P (former slot_coh (d_ctx P [(5, inv)] (d_ty interchange d_nil)) (ids 8)) = None.
Proof. vm_compute. reflexivity. Qed.
(* An ≡-type is not a cell type of the bare form *)
Example eqv_refused : typed P (slot P (eqv (hom [3; 4] 2) g_first h_first)) = None.
Proof. vm_compute. reflexivity. Qed.

(* A list object used as one input is not read as several leaves *)
Definition M : Ctx K := extend (extend (stars 1) (hom [0; 0] 0)) (hom [0] 0).
Definition OO := lst [0; 0].
Definition u := psub 0 0 1 [var 0; var 0; OO; var 0; var 1; var 1].
Definition t1 := psub 1 0 0 [OO; var 0; var 0; var 0; u; var 2].
Definition fh := psub 1 0 0 [var 0; var 0; var 0; var 0; var 1; var 2].
Definition t2 := psub 0 0 1 [var 0; var 0; OO; var 0; var 1; fh].
Definition src : Tm K := former (mm_list 0) d_nil (sl [OO; var 0]).
Definition mixed : Ty K := arr (arr star src (var 0)) t1 t2.
Example mixed_faces_typed : accepts M t1 (arr star src (var 0)) = true /\ accepts M t2 (arr star src (var 0)) = true.
Proof. split; vm_compute; reflexivity. Qed.
Example mixed_refused : typed M (slot M mixed) = None.
Proof. vm_compute. reflexivity. Qed.

(* Planar substitution and L's composite agree: g : A → X, f : X → Z *)
Definition C : Ctx K := extend (extend (stars 3) (hom [0] 1)) (hom [1] 2).
Definition planar := psub 0 0 0 [var 1; var 0; var 2; var 4; var 3].
Definition ambient : Tm K := coh (chain_ctx 2) (chain_ty 2) (sl [var 0; var 1; var 3; var 2; var 4]).
Definition agree : Ty K := arr (hom [0] 2) planar ambient.
Example ambient_typed : accepts C ambient (hom [0] 2) = true.
Proof. vm_compute. reflexivity. Qed.
Example agree_typed : accepts C (slot C agree) agree = true.
Proof. vm_compute. reflexivity. Qed.
