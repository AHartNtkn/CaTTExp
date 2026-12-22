From Stdlib Require Import Bool.Bool Lists.List PArith.BinPos.
From CaTTExp Require Import Syntax TypingWith GrayMarks GrayMarksSubst CheckWith Kernel.Marks Kernel.Names Kernel.Definitions
  Kernel.Library Naturality.Glue Naturality.Cylinder Naturality.Lid Naturality.LidTwo Naturality.Named
  Naturality.LidThree Naturality.LidThreeCheckTwo Naturality.LidThreeCheckPsi Naturality.LidThreeCheckNext
  Naturality.LidThreeCheckLid Naturality.LidThreeCheckFiller.
Import ListNotations.
(* The theorems of LidThree.v, run by slow-checks.sh and not in _RocqProject.

   Context: the cylinder over the boundary of the 3-disc (Cylinder.v), all of its
   cells inv, and a 3-cell F over the source of the cylinder. For each cell of
   the boundary, in order, there are the source copy, the target copy and the
   cell between them. So the 0-cells are at 0 to 5, the 1-cells at 6 to 11, the
   2-cells at 12 to 17, and F : 12 ⇛ 15 is at 18. The lid is 13 ⇛ 16. *)
Local Notation K := kernel_name.
Local Notation "a ∗ b" := (cc 0 a b) (at level 40, left associativity).

Definition whole_cylinder : Ctx K := cyl_ctx Kf (disc 3) (repeat true 7).
Definition entry_at i : cell := V i (match lookup whole_cylinder i with Some T => T | None => star end).
Definition over_sphere : Ctx K :=
  extend (cyl_ctx Kf (match disc 3 with extend G _ => G | empty => empty end) (repeat true 6)) (snd (entry_at 18)).
Definition cylinder_marks : marks := marked [2; 5; 8; 11; 14; 17].

Definition ex := entry_at 2. Definition ey := entry_at 5.
Definition s := entry_at 8.  Definition t := entry_at 11.
Definition lid_args : list (Tm K) :=
  let W c := fst (cc 1 (c ∗ ey) t) in
  hom_args (adjoint_at ex) (entry_at 7) (entry_at 10) ++ [var 13; var 16; from s] ++
  skipn 2 (adjoint_args (adjoint_in_hom s)) ++
  [W (entry_at 12); W (entry_at 15); var 14; var 17; W (entry_at 18)].
Definition lid3 : cell := inst lid3_body lid_args.
Definition filler3 : cell := use 14 filler3_body lid_args.
(* The type of the last entry of the cylinder, with the lid as the target copy *)
Definition filler3_ty : Ty K := subst_ty (snd (entry_at 20)) (sub_extend (id_sub_n K 19) (fst lid3)).

Theorem table3_checked : check_library table3 = true.
Proof.
  unfold table3. apply add_entry; [|exact filler3_checked]. apply add_entry; [|exact lid3_plain_checked].
  apply add_entry; [|exact lid3_checked]. apply add_entry; [|exact psi3_checked].
  apply add_entry; [|exact triangle_checked]. unfold table2.
  apply add_entry; [|exact omega_nat_checked]. apply add_entry; [|exact psi_nat_checked]. exact table1_checked.
Qed.
Definition definitions3 : kernel_definitions := library table3.
Theorem definitions3_registered : kernel_registered definitions3.
Proof. exact (library_registered _ table3_checked). Qed.

Theorem lid3_typed : kernel_typed definitions3 cylinder_marks over_sphere (fst lid3) (arr (snd (entry_at 13)) (var 13) (var 16)).
Proof.
  apply library_typed.
  refine (fst (instance_typed [filler3_entry] 17 _ _ _ _ (of_list sub_empty lid_args) _ table3_checked _)).
  apply (infer_term_sound 1). vm_compute. reflexivity.
Qed.
Lemma jinv_grows u v : verdict_le u v -> jinv u = true -> jinv v = true.
Proof. intros [invertible _]. exact invertible. Qed.
(* The lid is inv when F is. *)
Theorem lid3_inv : jinv (judge_term definitions3 ((18, inv) :: cylinder_marks) over_sphere (fst lid3)) = true.
Proof.
  apply (jinv_grows _ _ (library_judge _ _ _ _)).
  refine (jinv_grows _ _ (snd (instance_typed [filler3_entry; lid3_plain_entry] 15 _ _ _ _
    (of_list sub_empty lid_args) (arr (snd (entry_at 13)) (var 13) (var 16)) table3_checked _)) eq_refl).
  apply (infer_term_sound 1). vm_compute. reflexivity.
Qed.
Theorem filler3_typed : kernel_typed definitions3 cylinder_marks over_sphere (fst filler3) filler3_ty *
  (jinv (judge_term definitions3 cylinder_marks over_sphere (fst filler3)) = true).
Proof.
  split.
  - apply library_typed, (infer_term_sound 1). vm_compute. reflexivity.
  - apply (jinv_grows _ _ (library_judge _ _ _ _)). vm_compute. reflexivity.
Qed.

(* The marks of the cylinder are needed. *)
Example filler3_needs_marks :
  refuted_term 1 (interfaces table3) (marked [2; 5; 8; 11; 14]) over_sphere (fst filler3) filler3_ty = true.
Proof. vm_compute. reflexivity. Qed.

(* Without definitions: the same terms with every definition unfolded *)
Definition lid3_unfolds := kernel_conservative _ definitions3_registered _ _ _ _ lid3_typed.
Definition filler3_unfolds := kernel_conservative _ definitions3_registered _ _ _ _ (fst filler3_typed).
