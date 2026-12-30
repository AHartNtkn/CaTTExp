(* Transport certified values and the assignments in their coherence
   evaluations along an ambient renaming. *)
From Stdlib Require Import Lists.List.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.Facts Require Import CoherenceDomain CoherenceValueRenaming
  ContractionChecks SimultaneousWhiskValueImages PlanarCellImage ValueImageSubstitution.
Import ListNotations.

Local Lemma piece_domain_inclusion D xs ys :
  incl xs ys ->
  (forall G ins out, piece D xs G ins out -> piece D ys G ins out) /\
  (forall Gs ins outs, pieces D xs Gs ins outs -> pieces D ys Gs ins outs).
Proof.
  intro contains. apply piece_pieces_ind.
  - intros X declared object. constructor; [now apply contains|exact object].
  - intros c ins out Gs inputs declared output base directed _ children.
    eapply piece_vertex; [now apply contains|now apply contains|exact base|exact directed|exact children].
  - constructor.
  - intros. now constructor.
Qed.

Local Lemma variable_value_domain_inclusion D xs ys x z :
  incl xs ys -> value_of D xs (var x) z -> value_of D ys (var x) z.
Proof.
  intros contains raw.
  inversion raw as [D' xs' X declared object|D' xs' c ins out declared inputs output base directed|]; subst.
  - constructor; [now apply contains|exact object].
  - eapply value_var with (Y := out); [now apply contains| |now apply contains|exact base|exact directed].
    eapply Forall_impl; [|exact inputs]. apply contains.
Qed.

Section RenameAssignments.
Context (D E : look) (xs ys : list nat) (rho : nat -> nat).
Context (domain : Permutation (map rho xs) ys).
Context (lookup : forall x, In x xs -> E (rho x) = ren_ty rho (D x)).

Local Lemma image_assignment_rename_sources C cs sigma v :
  generator_image_assignment C cs D xs sigma v ->
  generator_image_assignment C cs E ys (fun x => rho (sigma x))
    (fun x => map (rename_generator rho) (v x)).
Proof.
  intro formed. constructor.
  - intros X declared object.
    destruct (generator_object_image C cs D xs sigma v formed X declared object)
      as (known & middle_type & value).
    split.
    + apply (Permutation_in _ domain). now apply in_map.
    + split.
      * now rewrite lookup, middle_type by exact known.
      * now rewrite value.
  - intros c ins out declared base directed.
    apply Forall_map.
    eapply Forall_impl; [|exact (generator_chain_image C cs D xs sigma v formed c ins out declared base directed)].
    intros G (shape & grade & fits).
    assert (supported_G : supported xs G) by exact (proj1 (pieces_supported D xs) _ _ _ shape).
    split.
    + rewrite <- map_map.
      apply (proj1 (piece_domain_inclusion E (map rho xs) ys (fun x present => Permutation_in x domain present))).
      exact (proj1 (CoherenceValueRenaming.rename_piece_both D E xs rho lookup) _ _ _ shape).
    + split.
      * now rewrite (CoherenceValueRenaming.rename_degree D E xs rho lookup G supported_G).
      * exact (proj2 (CoherenceValueRenaming.rename_stands D E xs rho lookup G _ _ supported_G) fits).
Qed.

Theorem assigned_value_rename t z :
  assigned_value_of D xs t z ->
  assigned_value_of E ys (ren rho t) (map (rename_generator rho) z).
Proof.
  induction 1 as [x z raw|Θ B s st sigma v z width contracted witness formed _ IH].
  - apply assigned_variable.
    apply (variable_value_domain_inclusion E (map rho xs) ys).
    + intros name present. exact (Permutation_in name domain present).
    + exact (proj1 (CoherenceValueRenaming.rename_values rho) D xs (var x) z raw
        (complete_value_var x) E lookup).
  - change (assigned_value_of E ys (coh Θ B (map (ren rho) s))
      (map (rename_generator rho) (flat_map (image v) z))).
    rewrite CoherenceValueRenaming.map_flat_map_cell.
    replace (flat_map (fun G => map (rename_generator rho) (image v G)) z) with
      (flat_map (image (fun x => map (rename_generator rho) (v x))) z).
    2:{ apply flat_map_ext. apply CoherenceValueRenaming.rename_image. }
    eapply assigned_coherence; [now rewrite length_map|exact contracted|exact witness| |].
    + exact (image_assignment_rename_sources (now Θ st) (rest st) sigma v formed).
    + intros x present.
      assert (bound : x < length s).
      { rewrite width. exact (contracts_rest_in_range Θ st (proj1 contracted) x present). }
      rewrite (nth_indep _ (var 0) (ren rho (var 0))) by now rewrite length_map.
      rewrite map_nth. now apply IH.
Qed.
End RenameAssignments.
