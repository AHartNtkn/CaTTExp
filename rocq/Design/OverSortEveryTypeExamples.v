(* The two facts that Design/OverSortEveryType.v asks for, for signatures of Design/OverSortExamples.v and for X ↓ X. So (unit) and
   its β, and for the first signatures (nat) and its β, are well typed there at every type C that they accept:
     E0  X over ⋆ alone;    E1  with z : ⊤ → X over N;    E3  with s : X → X over El;    hom_sig  X ↓ X (last, (unit) only).
   Not checked: signatures with a cell r and its o_r, and larger ones. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From CaTTExp Require Core.Kernel.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Brep Core.StructureNames Core.Structures Core.Telescope Core.FibData Core.Desc Core.StructuresExamples Design.OverSort Design.Remembering Design.OverSortExamples Design.OverSortFull Design.OverSortEveryType.
Import ListNotations.
Definition row_at k first q E C := star_rows (mk_st k first q 0) (d_ctx E [] (d_ty C d_nil)).
Definition ready (E M : Ctx name) (L : Sub name) : bool := remembers star_table [is_ctx E; is_ctx M; is_sub E L M].
Lemma ready_sound E M L : ready E M L = true -> ok_ctx name star_table E * ok_ctx name star_table M * ok_sub name star_table E L M.
Proof.
  intros h%remembers_sound. inversion h as [|? ? a l1]; subst. inversion l1 as [|? ? b l2]; subst. inversion l2 as [|? ? c _]; subst.
  inversion a; inversion b; inversion c; subst. repeat split; assumption.
Qed.
(* the kernel has no row at the signature, whatever C is *)
Definition apart_ k first q E := forall C : Ty name, term_rows name T (n_st (mk_st k first q 0)) (d_ctx E [] (d_ty C d_nil)) = None.
Section Every.
Context (first : bool) (q : nat) (E : Ctx name).
Theorem every_unit : apart_ s_unit first q E -> ready E (ucx_x first q E) (lift_sub_x first q E) = true ->
  forall C k r, k = s_unit \/ k = s_unit_beta -> ok_ty name star_table (ucx_x first q E) C -> row_at k first q E C = Some r -> typed_row r.
Proof.
  intros a [[wE wM] p]%ready_sound C k r h dC row. unfold row_at in row. destruct k; try (exfalso; destruct h; discriminate).
  - exact (unit_typed first q E C wE wM p dC r row).
  - exact (unit_beta_typed first q E C wE (a C) wM p dC r row).
Qed.
Theorem every_nat : apart_ s_nat true q E -> ready E (ncx_x q E) (one_sub_x q E) = true ->
  forall C k r, k = s_nat \/ k = s_nat_beta -> ok_ty name star_table (ncx_x q E) C -> row_at k true q E C = Some r -> typed_row r.
Proof.
  intros a [[wE wM] p]%ready_sound C k r h dC row. unfold row_at in row. destruct k; try (exfalso; destruct h; discriminate).
  - exact (nat_typed q E C wE wM p dC r row).
  - exact (nat_beta_typed q E C wE (a C) wM p dC r row).
Qed.
End Every.
Definition E0 : Ctx name := over_star_ (ctx []).
Ltac kernel_none := intros C; vm_compute; reflexivity.
Lemma apart_unit : apart_ s_unit true 0 E0 /\ apart_ s_unit true 2 E1 /\ apart_ s_unit true 1 E3 /\ apart_ s_unit false 9 hom_sig. Proof. repeat split; kernel_none. Qed.
Lemma apart_nat : apart_ s_nat true 0 E0 /\ apart_ s_nat true 2 E1 /\ apart_ s_nat true 1 E3. Proof. repeat split; kernel_none. Qed.
Definition unit_ready first q E := ready E (ucx_x first q E) (lift_sub_x first q E).
Definition nat_ready q E := ready E (ncx_x q E) (one_sub_x q E).
Example ready_small : unit_ready true 0 E0 && nat_ready 0 E0 && unit_ready false 9 hom_sig = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Example ready_E1 : unit_ready true 2 E1 && nat_ready 2 E1 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Example ready_E3 : unit_ready true 1 E3 && nat_ready 1 E3 = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Print Assumptions every_nat.
