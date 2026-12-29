(* Thm 7 for a context with no equality declarations. *)
From CaTTExp.Kernel Require Import Rules.
From CaTTExp.Facts Require Import Substitution TypedSubstitutionLaws.
From CaTTExp.FreeStructure Require Import PlanarPieces.

Scheme globular_induction := Induction for globular Sort Prop
  with globulars_induction := Induction for globulars Sort Prop.
Combined Scheme globular_mutual_induction from globular_induction, globulars_induction.

Local Lemma globular_lookup D E g :
  (forall x, D x = E x) ->
  forall A P, globular D g A P -> globular E g A P.
Proof.
  intros same. refine (Logic.proj1 (globular_mutual_induction D g
    (fun A P _ => globular E g A P)
    (fun A x Ps _ => globulars E g A x Ps) _ _ _)).
  - intros A x Ps type _ typed. constructor; [now rewrite <- same|exact typed].
  - intros. constructor.
  - intros A x P y Ps _ head type _ tail. constructor; [exact head|now rewrite <- same|exact tail].
Qed.

Local Lemma pasting_lookup D E xs :
  (forall x, D x = E x) -> pasting D xs -> pasting E xs.
Proof.
  intros same (T & typed & names). exists T. split; [|exact names]. clear names.
  induction T as [X|P g Y Ts IH] using nested_tree_ind.
  - inversion typed as [? type|]; subst. constructor. now rewrite <- same.
  - inversion typed as [|? ? ? ? type gap local branches]; subst.
    constructor; [now rewrite <- same|exact gap|eapply globular_lookup; eassumption|].
    rewrite Forall_forall in IH, branches |- *.
    intros child inside. exact (IH child inside (branches child inside)).
Qed.

Local Lemma initial_lookup D x :
  now D (State var (seq 0 (length D))) x = tyat D x.
Proof.
  unfold now. apply sub_ty_identity. intros n. reflexivity.
Qed.

Local Lemma initial_no_eq D :
  Forall (fun A => ~ is_eq A) D ->
  forall x, In x (seq 0 (length D)) -> ~ is_eq (tyat D x).
Proof.
  intros no_equalities x inside. unfold tyat.
  destruct (nth_error D x) as [A|] eqn:found; [|cbn; tauto].
  apply nth_error_In in found. apply Forall_forall with (x := A) in no_equalities;
    [|exact found].
  destruct A as [|Xs Z|[|] g B t u]; cbn [wk_ty ren_ty tr_ty is_eq] in *; tauto.
Qed.

Theorem equality_free_contraction D st :
  Forall (fun A => ~ is_eq A) D ->
  (ct D st <->
   st = State var (seq 0 (length D)) /\ pasting (tyat D) (seq 0 (length D))).
Proof.
  intros no_equalities.
  assert (no_step : forall next, ~ step D (State var (seq 0 (length D))) next).
  { intros next contracted.
    inversion contracted as [st' c y u g B l r c_inside y_inside eq_type]; subst st'.
    rewrite initial_lookup in eq_type.
    apply (initial_no_eq D no_equalities c c_inside). rewrite eq_type. exact I. }
  split.
  - intros [[run _] pasted].
    inversion run as [start | start next finish first later]; subst.
    + split; [reflexivity|].
      eapply pasting_lookup; [apply initial_lookup|exact pasted].
    + contradiction (no_step _ first).
  - intros [-> pasted]. split.
    + split; [constructor|].
      intros x inside. rewrite initial_lookup. exact (initial_no_eq D no_equalities x inside).
    + eapply pasting_lookup; [|exact pasted].
      intros x. symmetry. apply initial_lookup.
Qed.

Theorem equality_free_contraction_typed Σ D st :
  definitions_ok Σ ->
  derivable Σ (j_ctx D) ->
  Forall (fun A => ~ is_eq A) D ->
  ct D st ->
  derivable Σ (j_sub D (map (kappa st) (seq 0 (length D))) D).
Proof.
  intros checked formed no_equalities contracted.
  apply (equality_free_contraction D st no_equalities) in contracted as [-> _].
  exact (typed_substitution_identity Σ checked D formed).
Qed.
