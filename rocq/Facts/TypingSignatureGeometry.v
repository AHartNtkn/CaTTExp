(* The coefficients for generated declaration types depend on the numbers
   of inputs and faces, which variable actions preserve. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import TypingSyntaxRank.

Lemma traversed_type_geometry V v up f A :
  type_geometry (tr_ty V v up f A) = type_geometry A.
Proof.
  induction A as [|Xs Z|k g A IH t u]; cbn [tr_ty type_geometry];
    [reflexivity|now rewrite length_map|now rewrite IH].
Qed.

Lemma traversed_entry_geometry V v up f e :
  entry_geometry (tr_entry V v up f e) = entry_geometry e.
Proof. destruct e; try reflexivity. apply traversed_type_geometry. Qed.

Lemma traversed_prefix_geometry V v up f d es :
  sum_sizes entry_geometry (entries (tr_sg V v up f (Sg d es))) = sum_sizes entry_geometry es.
Proof.
  induction es as [|e es IH]; [reflexivity|].
  change (entry_geometry (tr_entry V v up (up (total entry_size es) f) e) +
    sum_sizes entry_geometry (entries (tr_sg V v up f (Sg d es))) =
    entry_geometry e + sum_sizes entry_geometry es).
  now rewrite traversed_entry_geometry, IH.
Qed.

Lemma traversed_prefix_multiplier V v up f width d e es :
  entry_prefix_multiplier (tr_entry V v up (up width f) e) (entries (tr_sg V v up f (Sg d es))) =
  entry_prefix_multiplier e es.
Proof.
  unfold entry_prefix_multiplier, full_transport_declaration_limit, transported_prefix_template_limit.
  rewrite traversed_prefix_geometry. now destruct e.
Qed.

Lemma traversed_prefix_charge_basis V v up f e own prefix :
  entry_prefix_charge_basis (tr_entry V v up f e) own prefix = entry_prefix_charge_basis e own prefix.
Proof. now destruct e. Qed.
