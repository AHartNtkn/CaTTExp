(* The duality D at the kernel's coherence rows (notes/open-issues.md S129,
   step (2)). The kernel's rows give the typing direction (`kernel_globular`),
   the shape of a plain row, the shapes of refl and |c|, and D keeps the deep
   condition. The reading direction is the claim (H), which is open: it is the
   one hypothesis on the rows here, [kernel_reads]. From it, the images of the first and the
   second form and of (eqv) are typed at the kernel. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.Pure Core.Side Core.Maps Core.DualCoh Core.Contract Core.ContractDeep Core.ContractStrict Core.ContractDual Core.ContractDualSide Core.ContractDualDeep Core.ContractDualRow Core.ContractDualImages Core.ContractDuality Core.Kernel.
Import ListNotations.

Section KernelDual.
Context {N : Type} (eq_name : N -> N -> bool) (eq_sound : forall a b, eq_name a b = true -> a = b) (eq_refl_ : forall a, eq_name a a = true).
Local Abbreviation H := (head N).
Local Abbreviation T := (kernel eq_name eq_sound).
Local Abbreviation same := (same_name H T).
Definition kernel_name_of (k : H) : option coh_name := match k with rule c => Some c | _ => None end.
Lemma kernel_name_of_cell c : kernel_name_of (rule c) = Some c. Proof. reflexivity. Qed.
Lemma kernel_name_of_sound k c : kernel_name_of k = Some c -> k = rule c. Proof. destruct k; cbn; try discriminate. now intros [= ->]. Qed.
Lemma kernel_name_refl k : same k k = true. Proof. exact (same_head_refl eq_name eq_refl_ k). Qed.
Lemma kernel_sides : (pasting H T = is_pasting) /\ (coherence_case H T = gray_coherence) /\ (operation_case H T = gray_operation).
Proof. now repeat split. Qed.
Lemma kernel_writes c ix r : coh_rows rule same c ix = Some r -> deep_index rule same c ix = true -> term_rows H T (rule c) ix = Some r.
Proof. exact (kernel_globular eq_name eq_sound c ix r). Qed.
Lemma kernel_shapes : shapes_good rule T.
Proof. exact (shapes rule T kernel_writes kernel_name_refl). Qed.
(* A plain row of the kernel has the Δ and A of its index, planar or not *)
Lemma kernel_row_parts ix r : term_rows H T (rule plain_name) ix = Some r -> arity r = arity_of ix /\ result r = result_of ix.
Proof.
  cbn [term_rows T kernel kernel_rows]. unfold coh_rows_with.
  destruct ix as [|D [|? ?] [| |A [|G0 [|? ?] [| |A0 [| | | |keep [| | | |]]| |]| | |]| |]| | |]; try discriminate.
  destruct (full_contraction rule D) as [[[G k] l]|]; [|discriminate]. destruct (_ && _); [|discriminate]. intros [= <-]. now split.
Qed.

Context (terms : H -> Data H -> Data H -> option (nat * Tm H)).
Hypothesis solid_terms : forall k ix0 ix n t, terms k ix0 ix = Some (n, t) -> is_var t = false.
Local Abbreviation dual := (dual rule T kernel_name_of terms).
Lemma kernel_wide_dual ix r : coh_rows rule same plain_name ix = Some r -> deep_index rule same plain_name ix = true ->
  deep_index rule same plain_name (general_dual ix (map_data dual ix)) = true.
Proof. intros _. exact (deep_dual rule T kernel_name_refl kernel_name_of kernel_name_of_cell terms ix). Qed.
Lemma kernel_writes_wide ix r : coh_rows rule same plain_name ix = Some r -> deep_index rule same plain_name ix = true -> term_rows H T (rule plain_name) ix = Some r.
Proof. apply kernel_writes. Qed.

(* (H), at the strict test: a plain row of the kernel whose index has a Δ of
   variables only, every cell in the last gap, and an A with coherence heads all
   the way down, and whose premises are typed, is the globular row. Open; without the condition on Δ it is false
   (Core/KernelDualExamples.v). *)
Hypothesis kernel_reads : forall ix r, negb true || wm_data rule same true ix = true -> term_rows H T (rule plain_name) ix = Some r -> ok_all H T (given r) -> coh_rows rule same plain_name ix = Some r.

Theorem kernel_plain_image ix r : term_rows H T (rule plain_name) ix = Some r -> wm_data rule same true ix = true -> deep_index rule same plain_name ix = true ->
  ok_all H T (given r) -> ok_all H T (map (map_premise dual) (given r)) ->
  (dual_image rule T kernel_name_of terms (rule plain_name) ix (map_data dual ix) = Some (len (arity r), plain_dual rule T ix (map_data dual ix))) *
  ok_tm H T (map_ctx dual (arity r)) (plain_dual rule T ix (map_data dual ix)) (map_ty dual (result r)).
Proof.
  intros typed hd wi. exact (plain_image_w rule T kernel_name_refl kernel_sides kernel_shapes kernel_name_of kernel_name_of_cell terms solid_terms true kernel_reads kernel_writes
    (deep_index rule same plain_name) kernel_writes_wide kernel_wide_dual ix r (or_introl eq_refl) typed hd wi).
Qed.
(* The contraction of Δ is read through refl at the types of Δ's cells ≡, whose sphere
   D keeps in the first and last gaps; in a middle gap it is open (notes/open-issues.md, S127) *)
Theorem kernel_via_image co ix r : low_ctx (arity_of ix) = true -> coh_rows rule same (via_name co) ix = Some r -> wm_tm rule same true (via_pattern ix) = true ->
  ok_all H T (given r) -> ok_all H T (map (map_premise dual) (given r)) ->
  (dual_image rule T kernel_name_of terms (rule (via_name co)) ix (map_data dual ix) = Some (len (arity r), via_dual rule co ix (map_data dual ix))) *
  ok_tm H T (map_ctx dual (arity r)) (via_dual rule co ix (map_data dual ix)) (map_ty dual (result r)).
Proof.
  intros lD found hb. exact (via_image_w rule T kernel_name_refl kernel_sides kernel_shapes kernel_name_of kernel_name_of_cell terms solid_terms true kernel_reads kernel_writes kernel_row_parts co ix r (or_introl lD) found hb).
Qed.
Theorem kernel_eqv_image co G r : coh_rows rule same (eqv_name co) (d_ty G d_nil) = Some r -> ok_all H T (given r) -> ok_all H T (map (map_premise dual) (given r)) ->
  (dual_image rule T kernel_name_of terms (rule (eqv_name co)) (d_ty G d_nil) (map_data dual (d_ty G d_nil)) = Some (len (arity r), swapped rule T kernel_name_of terms G co)) *
  ok_tm H T (map_ctx dual (arity r)) (swapped rule T kernel_name_of terms G co) (map_ty dual (result r)).
Proof. exact (eqv_image_w rule T kernel_name_refl kernel_sides kernel_name_of kernel_name_of_cell terms kernel_writes co G r). Qed.
End KernelDual.
