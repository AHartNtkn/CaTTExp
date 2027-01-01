(* Transport's source check needs the input of its map type, independently of
   the transported map, the square, and their higher comparisons. *)
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import NamedScope PlaceChecks.
From CaTTExp.Checker Require Import Check.
From Stdlib Require Import List Bool Arith.
Import ListNotations.

Fixpoint projected_transport_inputs n F H :=
  match n with
  | 0 => []
  | S k =>
      match rev (faces H) with
      | [] => []
      | [(_, a, b)] =>
          let W := nth 0 (inputs H) (var 0) in
          let Y := output H in
          let endpoint := match F with Fam Cart _ _ => b | _ => a end in
          [pull (fam_total F) W Y (fam_map F) endpoint]
      | _ :: _ :: _ => projected_transport_inputs k F (upto k H)
      end
  end.

Local Lemma inputs_view_eqT A u w :
  inputs (view (eqT A u w)) = inputs (view A).
Proof.
  unfold eqT, eq_, inputs at 1. cbn [view].
  rewrite view_ty_of_base. unfold last_gap, inputs.
  destruct (faces (view A)); reflexivity.
Qed.

Theorem projected_transport_inputs_exact n F H r :
  projected_transport_inputs n F H = inputs (view (pT (transport n F H r))).
Proof.
  revert H r. induction n as [|n IH]; intros H r; [reflexivity|].
  cbn [projected_transport_inputs transport].
  destruct (rev (faces H)) as [|[[k a] b] [|next rest]]; [reflexivity| |].
  - destruct F as [[|] side G|x]; reflexivity.
  -  cbn [pT]. unfold eq_fst at 1. rewrite inputs_view_eqT. apply IH.
Qed.

Definition projected_cell_inputs es :=
  let '(A, _, _) := declared es in
  let H := view A in
  projected_transport_inputs (dim H) (target_fam es A) H.

Lemma projected_cell_inputs_exact es :
  projected_cell_inputs es = inputs (view (pT (cell_transport es))).
Proof.
  unfold projected_cell_inputs, cell_transport.
  destruct (declared es) as [[A l] i].
  apply projected_transport_inputs_exact.
Qed.

From CaTTExp.Checker Require Import FreeVariableTests.
From CaTTExp.Facts Require Import FreeVariableTestsCorrect.

Local Definition checked_source_record es t r :=
  match r with
  | None => fast_over_last (total entry_size es) t
  | Some m => (m <=? length es) &&
      fast_over_last (total entry_size (firstn (length es - m) es)) t
  end.

Definition projected_cell_fits_fast es (i : option (list tm)) r :=
  let A := fst (fst (declared es)) in match A with
  | cell k g A' _ _ =>
      (match i with Some inverse => length inverse =? match k, A' with Eq, maps _ _ => 2 | _, _ => 0 end | None => true end) &&
      match el_of es (target_of A) with Some (Fam _ s _) => g =? gap_at s | _ => false end
  | _ => false
  end && forallb (fun t => checked_source_record es t r) (projected_cell_inputs es).

Theorem projected_cell_fits_fast_exact es i r :
  projected_cell_fits_fast es i r = cell_fits es i r.
Proof.
  unfold projected_cell_fits_fast, cell_fits.
  rewrite projected_cell_inputs_exact, cell_transport_inputs_exact.
  assert (same : forall t, checked_source_record es t r = recorded_b es t r).
  { intro t. unfold checked_source_record, recorded_b.
    destruct r; now rewrite fast_over_last_eq. }
  destruct (declared es) as [[A l] o].
  destruct A; cbn [fst].
  all: generalize (inputs (view (pT (cell_transport es)))); intros xs;
    induction xs as [|x xs IH]; cbn [forallb]; [reflexivity|];
    rewrite same; now destruct (recorded_b es x r).
Qed.
