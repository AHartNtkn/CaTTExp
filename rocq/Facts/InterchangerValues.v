(* Values of the named paths in the two-arrow orientation test. *)
From Stdlib Require Import Lists.List Lia.
From CaTTExp.Kernel Require Import Coherence.
From CaTTExp.FreeStructure Require Import GlobeInterchanger.
From CaTTExp.Facts Require Import InterchangerRefusal.
From CaTTExp.Checker Require Import CoherenceChoices CoherenceEvalRank.
From CaTTExp.Facts Require Import CoherenceDecision CoherenceDomain CoherenceEvalRank CoherenceSound
  ContractionChecks ContractionIdentity SimultaneousWhiskLookup Substitution.
Import ListNotations.

Definition fixed_value D xs t z :=
  value_of D xs t z /\ forall w, value_of D xs t w -> Permutation w z.

Local Lemma fixed_variable D xs x z :
  value_of D xs (var x) z -> fixed_value D xs (var x) z.
Proof.
  intros valued. split; [exact valued|].
  intros w other.
  apply (eval_var_complete 0) in valued, other.
  rewrite valued in other. injection other as ->. reflexivity.
Qed.

Local Definition template_names (Θ : list ty) := seq 0 (length Θ).
Local Definition template_cell_choices Θ A :=
  one_all (coherence_fuel ct_all (eval_type A)) (tyat Θ) (template_names Θ) A.

Local Lemma fixed_coherence D xs Θ A s ws z :
  Forall (fun B => ~ is_eq B) Θ ->
  pasting (tyat Θ) (template_names Θ) ->
  template_cell_choices Θ A = [z] ->
  length ws = length Θ ->
  Forall2 (fixed_value D xs) s ws ->
  fixed_value D xs (coh Θ A s) (flat_map (image (fun x => nth x ws [])) z).
Proof.
  intros no_eq pasted computed width values.
  set (st := State var (template_names Θ)).
  assert (contraction : ct Θ st) by
    (apply (proj2 (equality_free_contraction _ _ no_eq)); now split).
  assert (lookups : forall x, now Θ st x = tyat Θ x) by
    (intro x; unfold st, now; apply sub_ty_identity; intro; reflexivity).
  assert (contracted_type : sub_ty (kappa st) A = A) by
    (apply sub_ty_identity; intro; reflexivity).
  assert (each : forall x, In x (template_names Θ) ->
    fixed_value D xs (nth x s (var 0)) (nth x ws [])).
  { intros x inside. unfold template_names in inside. apply in_seq in inside as [_ bound].
    rewrite <- width, Nat.add_0_l in bound. clear -values bound. revert x bound. induction values as [|t w ts ws head _ IH].
    - intros x bound. cbn [length] in bound. lia.
    - intros [|x] bound; [exact head|].
      apply IH. cbn [length] in bound. lia. }
  set (fuel := coherence_fuel ct_all (eval_type A)).
  assert (covered : coherence_fuel_covers ct_all fuel (eval_type A)).
  { apply coherence_fuel_covers_all_outcomes.
    intros Θ' st' listed. exact (proj1 (proj1 (ct_all_sound Θ' st' listed))). }
  assert (z_cell : the_cell (tyat Θ) (template_names Θ) A z).
  { apply (proj2 (eval_all_one_all_sound fuel)).
    - unfold template_names. apply seq_NoDup.
    - exact pasted.
    - change (In z (template_cell_choices Θ A)). rewrite computed. now left. }
  split.
  - eapply value_coh with (st := st) (z := z).
    + exact contraction.
    + rewrite contracted_type. eapply the_cell_equal_lookup; [|exact z_cell].
      intro x. symmetry. apply lookups.
    + intros x inside. exact (proj1 (each x inside)).
  - intros w evaluated. inversion evaluated as [| |? ? ? ? ? outcome b values' contracted cell args]; subst w.
    apply (proj1 (equality_free_contraction _ _ no_eq)) in contracted as [-> _].
    change (the_cell (now Θ st) (template_names Θ) (sub_ty (kappa st) A) b) in cell.
    rewrite contracted_type in cell.
    apply (the_cell_equal_lookup _ _ _ lookups _ _) in cell.
    destruct (proj2 (eval_all_one_all_complete fuel) (tyat Θ) (template_names Θ) A b
      (seq_NoDup _ _) pasted covered cell) as (result & listed & same).
    change (In result (template_cell_choices Θ A)) in listed.
    rewrite computed in listed. destruct listed as [<-|[]].
    eapply image_chain_permutation; [exact (proj2 values_supported _ _ _ _ cell)|exact same|].
    intros x inside. apply (proj2 (each x inside)). now apply args.
Qed.

Local Definition arrow g X Y f alpha f' :=
  Cel (Hom (Some ([var X], var Y)) g [(To, var f, var f')]) (var alpha).

Local Ltac checked_template :=
  lazymatch goal with
  | |- Forall _ _ => repeat constructor; cbn [is_eq]; tauto
  | |- pasting _ _ => apply pasting_b_sound; vm_compute; reflexivity
  | |- template_cell_choices _ _ = _ => vm_compute; reflexivity
  | |- length _ = length _ => reflexivity
  | |- Forall2 _ _ _ => repeat (constructor; [assumption|]); constructor
  end.

Local Lemma thenm_value D xs X Y Z f q :
  fixed_value D xs (var X) [GE X] ->
  fixed_value D xs (var Y) [GE Y] ->
  fixed_value D xs (var Z) [GE Z] ->
  fixed_value D xs (var f) [GN f [GE X]] ->
  fixed_value D xs (var q) [GN q [GE Y]] ->
  fixed_value D xs (thenm (var X) (var Y) (var Z) (var f) (var q))
    [GN q [GN f [GE X]]].
Proof.
  intros.
  eapply fixed_coherence with
    (ws := [[GN q [GE Y]]; [GN f [GE X]]; [GE X]; [GE Z]; [GE Y]])
    (z := [GN 0 [GN 1 [GE 2]]]);
    checked_template.
Qed.

Local Lemma pre_value D xs (first : bool) X Y Z f q beta q' :
  let g := if first then 0 else 1 in
  fixed_value D xs (var X) [GE X] ->
  fixed_value D xs (var Y) [GE Y] ->
  fixed_value D xs (var Z) [GE Z] ->
  fixed_value D xs (var f) [GN f [GE X]] ->
  fixed_value D xs (var q) [GN q [GE Y]] ->
  fixed_value D xs (var beta) [GN beta [GE Y]] ->
  fixed_value D xs (var q') [GN q' [GE Y]] ->
  fixed_value D xs (term (pre (var X) (var f) (arrow g Y Z q beta q')))
    [GN beta [GN f [GE X]]].
Proof.
  destruct first; cbv zeta; intros;
  eapply fixed_coherence with
    (ws := [[GN beta [GE Y]]; [GN q' [GE Y]]; [GN q [GE Y]]; [GN f [GE X]];
            [GE X]; [GE Z]; [GE Y]])
    (z := [GN 0 [GN 3 [GE 4]]]);
    checked_template.
Qed.

Local Lemma post_value D xs (first : bool) X Y Z f alpha f' q :
  let g := if first then 0 else 1 in
  fixed_value D xs (var X) [GE X] ->
  fixed_value D xs (var Y) [GE Y] ->
  fixed_value D xs (var Z) [GE Z] ->
  fixed_value D xs (var f) [GN f [GE X]] ->
  fixed_value D xs (var alpha) [GN alpha [GE X]] ->
  fixed_value D xs (var f') [GN f' [GE X]] ->
  fixed_value D xs (var q) [GN q [GE Y]] ->
  fixed_value D xs (term (postc (arrow g X Y f alpha f') (var Z) (var q)))
    [GN q [GN alpha [GE X]]].
Proof.
  destruct first; cbv zeta; intros;
  eapply fixed_coherence with
    (ws := [[GN alpha [GE X]]; [GN f' [GE X]]; [GN f [GE X]]; [GN q [GE Y]];
            [GE Z]; [GE Y]; [GE X]])
    (z := [GN 3 [GN 0 [GE 6]]]);
    checked_template.
Qed.

Local Lemma graft_single_input X z :
  Forall (fun G => fst (graft G [GE X]) = G) z ->
  map (fun G => fst (graft G [GE X])) z = z.
Proof. induction 1; cbn [map]; congruence. Qed.

Local Lemma seq_value D xs (first : bool) X Z s m t a b u v S M T :
  let g := if first then 0 else 1 in
  let A := Hom (Some ([var X], var Z)) g [(To, s, m)] in
  let B := Hom (Some ([var X], var Z)) g [(To, m, t)] in
  fixed_value D xs (var X) [GE X] ->
  fixed_value D xs (var Z) [GE Z] ->
  fixed_value D xs s S -> fixed_value D xs m M -> fixed_value D xs t T ->
  fixed_value D xs a u -> fixed_value D xs b v ->
  Forall (fun G => fst (graft G [GE X]) = G) u ->
  Forall (fun G => fst (graft G [GE X]) = G) v ->
  fixed_value D xs (term (seqc (Cel A a) (Cel B b))) (u ++ v).
Proof.
  destruct first; cbv zeta; intros;
  let args := constr:(v :: T :: u :: M :: S :: [GE Z] :: [GE X] :: []) in
  let top := constr:([GN 2 [GE 6]; GN 0 [GE 6]]) in
  let chain := constr:(flat_map (image (fun x => nth x args [])) top) in
  replace (u ++ v) with chain;
  [ eapply fixed_coherence with (ws := args) (z := top); checked_template | ].
  all: change (map (fun G => fst (graft G [GE X])) u ++
    (map (fun G => fst (graft G [GE X])) v ++ []) = u ++ v);
    rewrite app_nil_r, !graft_single_input; auto.
Qed.

Section NamedInterchanger.
Context (first : bool) (X Y Z f alpha f' q beta q' : nat).
Local Abbreviation gap := (if first then 0 else 1).
Local Abbreviation outer := (interchanger_tree first X Y Z f alpha f' q beta q').
Local Definition before c := pre (var X) (var c) (arrow gap Y Z q beta q').
Local Definition after d := postc (arrow gap X Y f alpha f') (var Z) (var d).
Local Definition composite c d := thenm (var X) (var Y) (var Z) (var c) (var d).

Definition interchanger_source_term :=
  if first then term (seqc (after q) (before f')) else term (seqc (before f) (after q')).
Definition interchanger_target_term :=
  if first then term (seqc (before f) (after q')) else term (seqc (after q) (before f')).
Definition reverse_interchanger_type :=
  cell To gap
    (cell To gap (maps [var X] (var Z)) (composite f q) (composite f' q'))
    interchanger_target_term interchanger_source_term.

Context (D : look) (names : list nat).
Context (survivors : Permutation (tree_vars outer) names).
Context (type_X : D X = star) (type_Y : D Y = star) (type_Z : D Z = star).
Context (type_f : D f = maps [var X] (var Y))
    (type_f' : D f' = maps [var X] (var Y))
    (type_q : D q = maps [var Y] (var Z))
    (type_q' : D q' = maps [var Y] (var Z)).
Context (type_alpha : D alpha = cell To gap (maps [var X] (var Y)) (var f) (var f'))
    (type_beta : D beta = cell To gap (maps [var Y] (var Z)) (var q) (var q')).

Local Ltac declared_name :=
  lazymatch goal with
  | |- In ?c names => apply (Permutation_in c survivors);
      change (In c [Z; q; beta; q'; Y; f; alpha; f'; X]); cbn [In]; tauto
  end.

Local Lemma object_value c :
  In c names -> D c = star -> fixed_value D names (var c) [GE c].
Proof. intros. apply fixed_variable, value_ob; assumption. Qed.

Local Lemma map_value c U V :
  In c names -> In U names -> In V names ->
  D c = maps [var U] (var V) -> fixed_value D names (var c) [GN c [GE U]].
Proof.
  intros declared input output declaration.
  apply fixed_variable.
  apply value_var with (Xs := [U]) (Y := V); [exact declared|constructor; [exact input|constructor]|exact output| |].
  all: now rewrite declaration.
Qed.

Local Lemma arrow_value c U V a a' :
  In c names -> In U names -> In V names ->
  D c = cell To gap (maps [var U] (var V)) (var a) (var a') ->
  fixed_value D names (var c) [GN c [GE U]].
Proof.
  intros declared input output declaration.
  apply fixed_variable.
  apply value_var with (Xs := [U]) (Y := V); [exact declared|constructor; [exact input|constructor]|exact output| |].
  all: rewrite declaration; cbn [view base_of all_to]; auto.
Qed.

Local Lemma composite_value c d :
  In c names -> D c = maps [var X] (var Y) ->
  In d names -> D d = maps [var Y] (var Z) ->
  fixed_value D names (composite c d) [GN d [GN c [GE X]]].
Proof.
  intros. refine (thenm_value D names X Y Z c d _ _ _ _ _).
  - apply object_value; [declared_name|exact type_X].
  - apply object_value; [declared_name|exact type_Y].
  - apply object_value; [declared_name|exact type_Z].
  - apply map_value with (V := Y); try assumption; declared_name.
  - apply map_value with (V := Z); try assumption; declared_name.
Qed.

Local Lemma before_value c :
  In c names -> D c = maps [var X] (var Y) ->
  fixed_value D names (term (before c)) [GN beta [GN c [GE X]]].
Proof.
  intros. refine (pre_value D names first X Y Z c q beta q' _ _ _ _ _ _ _).
  - apply object_value; [declared_name|exact type_X].
  - apply object_value; [declared_name|exact type_Y].
  - apply object_value; [declared_name|exact type_Z].
  - apply map_value with (V := Y); try assumption; declared_name.
  - apply map_value with (V := Z); try assumption; declared_name.
  - apply (arrow_value beta Y Z q q'); [declared_name|declared_name|declared_name|exact type_beta].
  - apply map_value with (V := Z); try assumption; declared_name.
Qed.

Local Lemma after_value d :
  In d names -> D d = maps [var Y] (var Z) ->
  fixed_value D names (term (after d)) [GN d [GN alpha [GE X]]].
Proof.
  intros. refine (post_value D names first X Y Z f alpha f' d _ _ _ _ _ _ _).
  - apply object_value; [declared_name|exact type_X].
  - apply object_value; [declared_name|exact type_Y].
  - apply object_value; [declared_name|exact type_Z].
  - apply map_value with (V := Y); try assumption; declared_name.
  - apply (arrow_value alpha X Y f f'); [declared_name|declared_name|declared_name|exact type_alpha].
  - apply map_value with (V := Y); try assumption; declared_name.
  - apply map_value with (V := Z); try assumption; declared_name.
Qed.

Local Lemma before_as_cell c :
  before c = Cel (Hom (Some ([var X], var Z)) gap
    [(To, composite c q, composite c q')]) (term (before c)).
Proof. unfold before. destruct first; reflexivity. Qed.

Local Lemma after_as_cell d :
  after d = Cel (Hom (Some ([var X], var Z)) gap
    [(To, composite f d, composite f' d)]) (term (after d)).
Proof. unfold after. destruct first; reflexivity. Qed.

Local Lemma alpha_then_beta_value :
  fixed_value D names (term (seqc (after q) (before f')))
    (alpha_then_beta_chain X alpha f' q beta).
Proof.
  rewrite (after_as_cell q), (before_as_cell f').
  refine (seq_value D names first X Z
    (composite f q) (composite f' q) (composite f' q')
    (term (after q)) (term (before f'))
    [GN q [GN alpha [GE X]]] [GN beta [GN f' [GE X]]] _ _ _
    _ _ _ _ _ _ _ _ _).
  - apply object_value; [declared_name|exact type_X].
  - apply object_value; [declared_name|exact type_Z].
  - apply (composite_value f q); try assumption; declared_name.
  - apply (composite_value f' q); try assumption; declared_name.
  - apply (composite_value f' q'); try assumption; declared_name.
  - apply (after_value q); [declared_name|exact type_q].
  - apply (before_value f'); [declared_name|exact type_f'].
  - repeat constructor.
  - repeat constructor.
Qed.

Local Lemma beta_then_alpha_value :
  fixed_value D names (term (seqc (before f) (after q')))
    (beta_then_alpha_chain X f alpha beta q').
Proof.
  rewrite (before_as_cell f), (after_as_cell q').
  refine (seq_value D names first X Z
    (composite f q) (composite f q') (composite f' q')
    (term (before f)) (term (after q'))
    [GN beta [GN f [GE X]]] [GN q' [GN alpha [GE X]]] _ _ _
    _ _ _ _ _ _ _ _ _).
  - apply object_value; [declared_name|exact type_X].
  - apply object_value; [declared_name|exact type_Z].
  - apply (composite_value f q); try assumption; declared_name.
  - apply (composite_value f q'); try assumption; declared_name.
  - apply (composite_value f' q'); try assumption; declared_name.
  - apply (before_value f); [declared_name|exact type_f].
  - apply (after_value q'); [declared_name|exact type_q'].
  - repeat constructor.
  - repeat constructor.
Qed.

Theorem interchanger_source_value :
  fixed_value D names interchanger_source_term
    (interchanger_source_chain first X f alpha f' q beta q').
Proof.
  pose proof alpha_then_beta_value as ab. pose proof beta_then_alpha_value as ba.
  unfold interchanger_source_term, interchanger_source_chain. now destruct first.
Qed.

Theorem interchanger_target_value :
  fixed_value D names interchanger_target_term
    (interchanger_target_chain first X f alpha f' q beta q').
Proof.
  pose proof alpha_then_beta_value as ab. pose proof beta_then_alpha_value as ba.
  unfold interchanger_target_term, interchanger_target_chain. now destruct first.
Qed.

Theorem reverse_interchanger_no_SC :
  NoDup names -> ~ SC D names reverse_interchanger_type.
Proof.
  intros distinct [z accepted].
  unfold reverse_interchanger_type in accepted.
  inversion accepted as [|? ? ? ? ? ? ins out a b ? base target source single|]; subst.
  change (Some ([var X], var Z) = Some (map var ins, var out)) in base.
  destruct ins as [|i [|j ins]]; try discriminate.
  injection base as <- <-.
  apply (reverse_interchanger_chain_impossible D first X Y Z f alpha f' q beta q' names
    type_X type_Y type_Z type_f type_f' type_q type_q' type_alpha type_beta survivors distinct z).
  apply (proj1 (exactly_one_cell_permute_endpoints _ _ _ _ _ _ _ _ _ _ _
    (proj2 interchanger_target_value _ target) (proj2 interchanger_source_value _ source) single)).
Qed.

End NamedInterchanger.
