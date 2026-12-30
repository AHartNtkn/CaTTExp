(* The two component bases of transport depend on the lowest face. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Places.
From CaTTExp.Facts Require Import PartSourceArity StructuredSecondTargets.
Import ListNotations.

Definition transport_low_source F H :=
  match faces H with
  | (_, u, v) :: _ => pull (fam_total F) (nth 0 (inputs H) (var 0)) (output H) (fam_map F)
      (match F with Fam Cart _ _ => v | _ => u end)
  | [] => var 0
  end.

Local Lemma transport_low_source_upto F H n :
  0 < n -> transport_low_source F (upto n H) = transport_low_source F H.
Proof. destruct n, H as [base gap [|f fs]]; intros; try lia; reflexivity. Qed.

Theorem transport_exact_bases n F H r :
  n = dim H -> 0 < n ->
  let W := transport_low_source F H in
  base_of (view (pT (transport n F H r))) = Some ([W], fam_total F) /\
  base_of (view (pS (transport n F H r))) = Some ([wk 1 W], wk 1 (output H)).
Proof.
  revert H r.
  induction n as [|n IH]; intros H r depth positive; [lia|].
  pose proof (length_rev (faces H)) as width.
  unfold dim in depth. rewrite <- depth in width.
  cbn [transport].
  destruct (rev (faces H)) as [|[[k a] b] [|face rest]] eqn:order;
    cbn [length] in width; [discriminate| |].
  - assert (faces_one : faces H = [(k,a,b)]).
    { pose proof (f_equal (@rev (kind * tm * tm)) order) as faces_one.
      now rewrite rev_involutive in faces_one. }
    unfold transport_low_source. rewrite faces_one.
    destruct F as [[|] s G|w]; cbn beta iota zeta.
    all: split; [reflexivity|apply eqT_base].
  - assert (depth_cut : n = dim (upto n H)).
    { unfold dim, upto. cbn [faces]. rewrite length_firstn, <- depth. lia. }
    assert (short_positive : 0 < n) by lia.
    destruct (IH (upto n H) a depth_cut short_positive) as [left _].
    destruct (IH (upto n H) b depth_cut short_positive) as [_ right].
    cbn [pT pS]. cbv zeta.
    rewrite transport_low_source_upto in left, right by exact short_positive.
    change (output (upto n H)) with (output H) in right.
    split.
    + unfold eq_fst. rewrite eqT_base. exact left.
    + now apply eq_snd_over_keeps_weakened_base.
Qed.

Theorem over_cell_exact_bases es A R o k g B t u F w c inverses record :
  declared es = (A, R, o) -> A = cell k g B t u ->
  el_of es (target_of A) = Some F ->
  let W := transport_low_source F (view A) in
  let full := over_cell w c inverses record in let short := over_cell_first w record in
  base_of (view (part_ty es full 0)) = Some ([W], fam_total F) /\
  base_of (view (part_ty es full 1)) = Some ([wk 1 W], wk 1 (output (view A))) /\
  base_of (view (part_ty es short 0)) = Some ([W], fam_total F) /\
  (forall j, part_sources es full j = [of_ty (wk j W) record]) /\
  part_sources es short 0 = [of_ty (wk 0 W) record].
Proof.
  intros declaration cell_type family W full short.
  assert (transported : cell_transport es = transport (dim (view A)) F (view A) (var o)).
  { unfold cell_transport. rewrite declaration. unfold target_fam. now rewrite family. }
  assert (positive : 0 < dim (view A)).
  { rewrite cell_type. unfold dim. cbn [view faces]. rewrite length_app. cbn [length]. lia. }
  destruct (transport_exact_bases (dim (view A)) F (view A) (var o) eq_refl positive) as [left right].
  rewrite <- transported in left, right. fold W in left, right.
  assert (inputs : inputs (view (pT (cell_transport es))) = [W]).
  { unfold inputs. now rewrite left. }
  repeat split.
  - unfold full. cbn [part_ty cell_over]. unfold eq_fst. now rewrite eqT_base.
  - unfold full. cbn [part_ty cell_over].
    apply eq_snd_over_keeps_weakened_base. exact right.
  - unfold short. cbn [part_ty]. now rewrite eqT_base.
  - intro j. unfold full. cbn [part_sources]. now rewrite inputs.
  - unfold short. cbn [part_sources]. now rewrite inputs.
Qed.
