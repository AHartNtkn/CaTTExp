(* Comparing two directed terms when their pasting has exactly one inhabitant. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import ContractionIdentity ContractionReflexivityTyping
  PlanarAssignments ResultTypeFormation SimultaneousWhiskLookup Substitution TypedArgumentCertificates
  TermFormation TypedAssignedValues TypedValueUniqueness ValueImageSubstitution.
Import ListNotations.

Theorem directed_unique_value_comparison Sigma Gamma g h A a b l r :
  definitions_ok Sigma ->
  let D := tyat Gamma in let names := seq 0 (length Gamma) in
  ct Gamma (State var names) -> pasting D names ->
  Forall operation_free_ty Gamma -> operation_free_ty (cell To g A a b) ->
  operation_free l -> operation_free r ->
  derivable Sigma (j_tm Gamma l (cell To g A a b)) ->
  derivable Sigma (j_tm Gamma r (cell To g A a b)) ->
  SC D names (cell To g A a b) ->
  coherent Gamma (cell Eq h (cell To g A a b) l r).
Proof.
  intros checked D names contract pasted free_context free_type free_l free_r lt rt [z fill].
  destruct (typed_operation_free_assigned_value _ _ _ _ checked pasted lt free_l)
    as (lz & lvalue & ins_l & out_l & al & bl & lbase & left_l & right_l & lpossible).
  destruct (typed_operation_free_assigned_value _ _ _ _ checked pasted rt free_r)
    as (rz & rvalue & ins_r & out_r & ar & br & rbase & left_r & right_r & rpossible).
  pose proof (Logic.proj2 (term_presupposition _ _ _ _ checked lt)) as formed.
  destruct (reflexivity_cell_premises _ _ _ _ _ _ _ formed) as [_ [atype [bt _]]].
  inversion free_type as [| |? ? ? ? ? _ afree bfree]; subst.
  inversion fill as [|? ? ? ? ? ? ins out av bv ? base left right unique|]; subst.
  assert (endpoints_unique : forall ins' out' av' bv',
    base_of (view A) = Some (map var ins',var out') ->
    value_of D names a av' -> value_of D names b bv' ->
    ins' = ins /\ out' = out /\ Permutation av' av /\ Permutation bv' bv).
  { intros ins' out' av' bv' profile left' right'.
    rewrite base in profile. injection profile as inputs output.
    split.
    - symmetry. apply (f_equal (map (fun t => match t with var i => i | _ => 0 end))) in inputs. now rewrite !map_map, !map_id in inputs.
    - split; [now symmetry|]. split.
      + exact (typed_operation_free_value_unique _ _ _ _ _ _ _ _ checked atype afree left' left).
      + exact (typed_operation_free_value_unique _ _ _ _ _ _ _ _ checked bt bfree right' right). }
  assert (unique_value : forall ins' out' av' bv' v,
    base_of (view A) = Some (map var ins',var out') ->
    value_of D names a av' -> value_of D names b bv' ->
    is_cell D names g ins' out' (S (levels A)) av' bv' v ->
    Permutation z v).
  { intros ins' out' av' bv' v profile left' right' possible.
    destruct (endpoints_unique _ _ _ _ profile left' right') as [-> [-> [pa pb]]].
    destruct unique as [_ unique]. apply unique.
    destruct possible as (inputs & output & allowed & boundary).
    repeat split; try assumption.
    transitivity (part D false v ++ av').
    - apply Permutation_app_head. now symmetry.
    - etransitivity; [exact boundary|]. now apply Permutation_app_head. }
  pose proof (unique_value _ _ _ _ _ lbase left_l right_l lpossible) as same_l.
  pose proof (unique_value _ _ _ _ _ rbase left_r right_r rpossible) as same_r.
  split; [discriminate|]. split; [exact free_context|].
  split; [now constructor|].
  exists (State var names). split; [exact contract|].
  exists []. change (the_cell (now Gamma (State var names)) names (sub_ty var (cell Eq h (cell To g A a b) l r)) []).
  rewrite sub_ty_identity by (intro i; reflexivity).
  eapply the_cell_equal_lookup.
  - intro i. symmetry. apply ContractionIdentity.initial_lookup.
  - eapply one_eq.
    + exact (assigned_value_is_value _ _ _ _ lvalue).
    + exact (assigned_value_is_value _ _ _ _ rvalue).
    +
    etransitivity; [symmetry; exact same_l|exact same_r].
Qed.

Theorem directed_cell_replace_endpoints D names g A B a b a' b' l r z :
  base_of (view A) = base_of (view B) -> levels A = levels B ->
  (forall l', value_of D names a l' -> Permutation l' l) ->
  (forall r', value_of D names b r' -> Permutation r' r) ->
  value_of D names a' l -> value_of D names b' r ->
  the_cell D names (cell To g A a b) z -> the_cell D names (cell To g B a' b') z.
Proof.
  intros base shape left_unique right_unique left' right' fill.
  inversion fill as [|? ? ? ? ? ? ins out av bv ? profile left right exact|]; subst.
  eapply one_cell with (Xs:=ins) (Z:=out); [now rewrite <- base|exact left'|exact right'|].
  rewrite <- shape.
  assert (pa := left_unique _ left).
  assert (pb := right_unique _ right).
  assert (move : forall z',
    is_cell D names g ins out (S (levels A)) av bv z' <->
    is_cell D names g ins out (S (levels A)) l r z').
  { intro z'. unfold is_cell. split; intros (inputs & output & degree & balance); repeat split; try assumption.
    - transitivity (part D false z' ++ av); [now apply Permutation_app_head; symmetry|].
      transitivity (part D true z' ++ bv); [exact balance|now apply Permutation_app_head].
    - transitivity (part D false z' ++ l); [now apply Permutation_app_head|].
      transitivity (part D true z' ++ r); [exact balance|now apply Permutation_app_head; symmetry]. }
  destruct exact as [inhabited unique].
  split; [now apply move|]. intros z' member. apply unique. now apply move.
Qed.

Theorem map_unique_value_comparison Sigma Gamma g ins out l r :
  definitions_ok Sigma ->
  let D := tyat Gamma in let names := seq 0 (length Gamma) in
  let A := maps (map var ins) (var out) in
  ct Gamma (State var names) -> pasting D names ->
  Forall operation_free_ty Gamma -> operation_free l -> operation_free r ->
  derivable Sigma (j_tm Gamma l A) -> derivable Sigma (j_tm Gamma r A) ->
  SC D names A ->
  coherent Gamma (cell Eq g A l r).
Proof.
  intros checked D names A contract pasted free_context free_l free_r lt rt [z fill].
  destruct (typed_operation_free_assigned_value _ _ _ _ checked pasted lt free_l)
    as (lz & lvalue & ins_l & out_l & left_ins & left_out & left).
  destruct (typed_operation_free_assigned_value _ _ _ _ checked pasted rt free_r)
    as (rz & rvalue & ins_r & out_r & right_ins & right_out & right).
  inversion fill as [? ? ins' out' ? unique| |]; subst.
  assert (inputs : forall ins0, map var ins = map var ins0 -> ins = ins0).
  { intros ins0 eq.
    apply (f_equal (map (fun t => match t with var i => i | _ => 0 end))) in eq.
    now rewrite !map_map, !map_id in eq. }
  apply inputs in left_ins,right_ins. subst ins_l ins_r.
  injection left_out as <-. injection right_out as <-.
  assert (same : ins' = ins) by (symmetry; apply inputs; congruence). subst ins'.
  destruct unique as [_ unique].
  split; [discriminate|]. split; [exact free_context|].
  split.
  { apply free_cell; try assumption. apply free_maps; [|constructor].
    apply Forall_map,Forall_forall. intros. constructor. }
  exists (State var names). split; [exact contract|].
  exists []. change (the_cell (now Gamma (State var names)) names (sub_ty var (cell Eq g A l r)) []).
  rewrite sub_ty_identity by (intro i; reflexivity).
  eapply the_cell_equal_lookup.
  - intro i. symmetry. apply ContractionIdentity.initial_lookup.
  - eapply one_eq.
    + exact (assigned_value_is_value _ _ _ _ lvalue).
    + exact (assigned_value_is_value _ _ _ _ rvalue).
    + transitivity z; [symmetry; exact (unique _ left)|exact (unique _ right)].
Qed.
