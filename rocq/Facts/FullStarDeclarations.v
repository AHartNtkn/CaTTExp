(* The chosen filler and its comparison over the carrier's El (Def 19, §8). *)
From CaTTExp.Kernel Require Import FullStar.
From CaTTExp.Facts Require Import FullStarFillers FullStarFillerComparison FullStarSourceRecords SignatureScope.

Definition full_star_chosen_filler (es : list entry) (v : sign) (s : side) (X : tm) (G : list tm) : list entry :=
  let e := full_star_filler_type v s X G 3 (var 2) in
  let next := record es (field e []) :: es in
  let '(w, o) := full_star_filler_value v s G X 3 (var 2) (var 1) (var 0) in
  full_star_comparison_annotation next w o :: next.

Definition full_star_chosen_entries (es : list entry) (i : nat) : option (list entry) :=
  match el_of es i, full_star_chosen_arrow es i with
  | Some (Fam v s G), Some arrows => Some (full_star_chosen_filler arrows v s (var i) G)
  | _, _ => None
  end.

Lemma full_star_chosen_entries_present es i F :
  el_of es i = Some F ->
  exists filled, full_star_chosen_entries es i = Some filled.
Proof.
  intros lookup.
  destruct (SignatureScope.el_family_shape es i F lookup) as (v & s & G & -> & _).
  unfold full_star_chosen_entries, full_star_chosen_arrow. rewrite lookup.
  cbv beta iota zeta.
  lazymatch goal with
  | |- context[full_star_classifier_value ?P ?X ?F] => destruct (full_star_classifier_value P X F)
  end.
  eexists. reflexivity.
Qed.
