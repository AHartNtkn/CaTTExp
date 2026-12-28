(* The duality D at the kernel's coherence rows (notes/open-issues.md S129,
   step (2)). The kernel's rows give the typing direction (`kernel_globular`),
   the shape of a plain row, the shapes of refl and |c|, and D keeps the deep
   condition. The reading direction is the claim (H), proved here as
   [kernel_reads]. From it, the images of the first and the
   second form and of (eqv) are typed at the kernel. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From CaTTExp Require Import Core.Syntax Core.Typing Core.Subst Core.Cells Core.Pure Core.Side Core.Maps Core.DualCoh Core.Contract Core.ContractDeep Core.ContractStrict Core.ContractDual Core.ContractDualSide Core.ContractDualDeep Core.ContractDualRow Core.ContractDualImages Core.ContractDuality Core.ContractRun Core.Kernel.
From CaTTExp Require Core.PlanarTree Core.PlanarRule.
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
   the way down is the globular row. Its Γ₀ and A₀ then have coherence heads only,
   in the last gap ([wm_full]), and there the planar rule reads a pattern as the
   globular one (Core/PlanarTree.v, [classic]; the sheet's "with one input this is
   §2"). Without the condition on Δ it is false (Core/KernelDualExamples.v). *)
Local Abbreviation wctx := (wm_ctx rule same true). Local Abbreviation wty := (wm_ty rule same true). Local Abbreviation wsub := (wm_sub rule same true).
Lemma wm_context As : forall G, wctx G = true -> Forall (fun A => wty A = true) As -> wctx (fold_left extend As G) = true.
Proof. induction As as [|A As IH]; intros G h all; cbn; [exact h|]. inversion all; subst. apply IH; [cbn [wm_ctx]; now rewrite h|assumption]. Qed.
Lemma wm_lookup G i A : wctx G = true -> lookup G i = Some A -> wty A = true.
Proof. induction G as [|G IH B]; cbn [wm_ctx lookup]; [discriminate|]. intros h. apply andb_true_iff in h as [h1 h2]. destruct (Nat.eqb i (len G)); [now intros [= <-]|auto]. Qed.
Lemma wm_full D G k l : wctx D = true -> full_contraction rule D = Some (G, k, l) -> wctx G = true /\ wsub k = true.
Proof.
  intros w. unfold full_contraction. destruct (contraction rule all D) as [[[G1 k1] l1]|] eqn:c; [|discriminate]. cbn [option_map].
  pose proof (wm_contraction rule same kernel_name_refl true _ _ _ _ _ w c) as wk.
  assert (wG : wctx G1 = true).
  { pose proof c as c'. apply contract_names in c' as (s0 & xs & _ & _ & _ & _ & ek & ->). apply wm_context; [reflexivity|].
    apply Forall_map, Forall_forall. intros x _. apply (wm_subst rule same true); [now apply wm_entry|exact wk]. }
  unfold arranged. destruct (is_pasting G1 || negb (pure_ctx G1)); [intros [= <- <- _]; now split|].
  intros [= <- <- _]. split.
  - apply wm_context; [reflexivity|]. apply Forall_map, Forall_forall. intros y _.
    destruct (lookup G1 _) as [B|] eqn:lb; [|reflexivity]. apply (wm_subst rule same true); [exact (wm_lookup _ _ _ wG lb)|]. unfold reordering. now apply wm_arguments.
  - apply (wm_subst rule same true); [exact wk|]. unfold reordering. now apply wm_arguments.
Qed.
Lemma wm_mixed_none_ctx G : wctx G = true -> mixed_ctx_with rule same (fun _ => false) G = true.
Proof. intros h. rewrite mixed_none_ctx. exact (wm_mixed_ctx rule same true G h). Qed.
Lemma wm_mixed_none_ty A : wty A = true -> mixed_ty_with rule same (fun _ => false) A = true.
Proof. intros h. rewrite mixed_none_ty. exact (proj1 (wm_mixed rule same true) A h). Qed.
Lemma kernel_reads : forall ix r, negb true || wm_data rule same true ix = true -> term_rows H T (rule plain_name) ix = Some r -> ok_all H T (given r) -> coh_rows rule same plain_name ix = Some r.
Proof.
  intros ix r hs found _. cbn [negb orb] in hs. cbn [term_rows T kernel kernel_rows] in found. unfold coh_rows, coh_rows_with in found |- *.
  destruct ix as [|D [|? ?] [| |A [|G0 [|? ?] [| |A0 [| | | |keep [| | | |]]| |]| | |]| |]| | |]; try discriminate.
  cbn [wm_data] in hs. apply andb_true_iff in hs as [vD wA].
  pose proof (v_wm_ctx rule same true D vD) as wD.
  destruct (full_contraction rule D) as [[[G k] l]|] eqn:c; [|discriminate]. destruct (wm_full _ _ _ _ wD c) as [wG wk].
  match type of found with context [if ?b then _ else _] => destruct b eqn:test; [|discriminate] end.
  rewrite !andb_true_iff in test. destruct test as (ek & eG & eA & _ & _ & _ & acc).
  pose proof (proj1 (proj2 (proj2 (eqb_sound _ _ (same_name_sound H T)))) _ _ eG) as <-.
  pose proof (proj1 (eqb_sound _ _ (same_name_sound H T)) _ _ eA) as <-.
  assert (wA0 : wty (subst_ty A k) = true) by (apply (proj1 (wm_subst rule same true)); assumption).
  assert (cl : PlanarTree.Generic.classic rule (same_head eq_name) G (subst_ty A k) = true).
  { unfold PlanarTree.Generic.classic. change (wctx G && wty (subst_ty A k) = true). now rewrite wG, wA0. }
  unfold Kernel.accept, PlanarTree.Generic.tree_accept in acc. rewrite cl in acc. cbn [negb andb] in acc. rewrite orb_false_r in acc.
  unfold PlanarRule.globular_half_with in acc. rewrite !andb_true_iff in acc. destruct acc as (_ & _ & ga).
  try rewrite c; cbn beta iota. assert (ek2 : eqb_sub H same keep l = true) by exact ek. rewrite ek2, ga, (wm_mixed_none_ctx _ wD), (wm_mixed_none_ctx _ wG), (wm_mixed_none_ty _ wA), (proj1 (proj2 (proj2 (eqb_refl _ _ kernel_name_refl)))), (proj1 (eqb_refl _ _ kernel_name_refl)).
  exact found.
Qed.


Theorem kernel_plain_image ix r : term_rows H T (rule plain_name) ix = Some r -> wm_data rule same true ix = true -> deep_index rule same plain_name ix = true ->
  ok_all H T (given r) -> ok_all H T (map (map_premise dual) (given r)) ->
  (dual_image rule T kernel_name_of terms (rule plain_name) ix (map_data dual ix) = Some (len (arity r), plain_dual rule T ix (map_data dual ix))) *
  ok_tm H T (map_ctx dual (arity r)) (plain_dual rule T ix (map_data dual ix)) (map_ty dual (result r)).
Proof.
  intros typed hd wi. exact (plain_image_w rule T kernel_name_refl kernel_sides kernel_shapes kernel_name_of kernel_name_of_cell terms solid_terms true kernel_reads kernel_writes
    (deep_index rule same plain_name) kernel_writes_wide kernel_wide_dual ix r (or_introl eq_refl) typed hd wi).
Qed.
(* The contraction of Δ is read through refl at the types of the cells ≡ that it
   contracts, whose sphere D keeps in the first and last gaps; in a middle gap it is
   open (notes/open-issues.md, S127). Other cells of Δ may be in any gap. *)
Theorem kernel_via_image co ix r : via_low ix -> coh_rows rule same (via_name co) ix = Some r -> wm_tm rule same true (via_pattern ix) = true ->
  ok_all H T (given r) -> ok_all H T (map (map_premise dual) (given r)) ->
  (dual_image rule T kernel_name_of terms (rule (via_name co)) ix (map_data dual ix) = Some (len (arity r), via_dual rule co ix (map_data dual ix))) *
  ok_tm H T (map_ctx dual (arity r)) (via_dual rule co ix (map_data dual ix)) (map_ty dual (result r)).
Proof.
  intros lD found hb. exact (via_image_w rule T kernel_name_refl kernel_sides kernel_shapes kernel_name_of kernel_name_of_cell terms solid_terms true kernel_reads kernel_writes kernel_row_parts co ix r (or_introl lD) found hb).
Qed.
(* (con): D reads refl at the type B of y, so B is in the first and last gaps; the type C
   may be in any gap. The image of (con-β) is it turned round, and that needs refl at C. *)
Theorem kernel_con_image co ix r : con_low ix -> coh_rows rule same (con_name co) ix = Some r -> ok_all H T (given r) -> ok_all H T (map (map_premise dual) (given r)) ->
  (co = true -> forall A p a, map_ty dual (result r) = eqv A p a -> ok_tm H T (map_ctx dual (arity r)) a A -> ok_tm H T (map_ctx dual (arity r)) (refl_ rule A a) (eqv A a a)) ->
  (dual_image rule T kernel_name_of terms (rule (con_name co)) ix (map_data dual ix) = Some (len (arity r), con_dual rule T co (map_data dual ix))) *
  ok_tm H T (map_ctx dual (arity r)) (con_dual rule T co (map_data dual ix)) (map_ty dual (result r)).
Proof. exact (con_image_w rule T kernel_name_refl kernel_sides kernel_name_of kernel_name_of_cell terms kernel_writes co ix r). Qed.
Theorem kernel_eqv_image co G r : coh_rows rule same (eqv_name co) (d_ty G d_nil) = Some r -> ok_all H T (given r) -> ok_all H T (map (map_premise dual) (given r)) ->
  (dual_image rule T kernel_name_of terms (rule (eqv_name co)) (d_ty G d_nil) (map_data dual (d_ty G d_nil)) = Some (len (arity r), swapped rule T kernel_name_of terms G co)) *
  ok_tm H T (map_ctx dual (arity r)) (swapped rule T kernel_name_of terms G co) (map_ty dual (result r)).
Proof. exact (eqv_image_w rule T kernel_name_refl kernel_sides kernel_name_of kernel_name_of_cell terms kernel_writes co G r). Qed.
End KernelDual.
