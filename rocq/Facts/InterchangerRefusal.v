(* The reverse interchanger in both gaps, from kernel chains to typed terms. *)
From Stdlib Require Import Lists.List Lia.
From CaTTExp.Kernel Require Import Coherence Rules.
From CaTTExp.FreeStructure Require Import GlobeInterchanger PlanarPieces.
From CaTTExp.Checker Require Import CoherenceChoices CoherenceEvalRank.
From CaTTExp.Facts Require Import AssignedCoherenceArguments CoherenceDecision CoherenceDomain
  CoherenceEvalRank CoherenceSound ContractionChecks ContractionIdentity KernelPieces
  SimultaneousWhiskLookup Substitution TypedArgumentCertificates TypedAssignedValues.
Import ListNotations.

Definition interchanger_tree (first : bool) X Y Z f alpha f' q beta q' :=
  let gap := if first then 0 else 1 in
  Vertex (single_arrow_globe q beta q') gap Z
    [Vertex (single_arrow_globe f alpha f') gap Y [Edge X]].

Section InterchangerChains.
Context (D : look) (first : bool) (X Y Z f alpha f' q beta q' : nat).
Local Abbreviation gap := (if first then 0 else 1).
Local Abbreviation outer := (interchanger_tree first X Y Z f alpha f' q beta q').
Context (names : list nat).
Local Definition node c d := GN d [GN c [GE X]].

Definition alpha_then_beta_chain := [node alpha q; node f' beta].
Definition beta_then_alpha_chain := [node f beta; node alpha q'].
Definition interchanger_source_chain :=
  if first then alpha_then_beta_chain else beta_then_alpha_chain.
Definition interchanger_target_chain :=
  if first then beta_then_alpha_chain else alpha_then_beta_chain.

Context (type_X : D X = star) (type_Y : D Y = star) (type_Z : D Z = star).
Context (type_f : D f = maps [var X] (var Y))
    (type_f' : D f' = maps [var X] (var Y))
    (type_q : D q = maps [var Y] (var Z))
    (type_q' : D q' = maps [var Y] (var Z)).
Context (type_alpha : D alpha = cell To gap (maps [var X] (var Y)) (var f) (var f'))
    (type_beta : D beta = cell To gap (maps [var Y] (var Z)) (var q) (var q')).
Context (survivors : Permutation (tree_vars outer) names) (distinct : NoDup names).

Local Lemma full_tree_planar : planar D outer.
Proof.
  apply two_arrow_tree_planar; try assumption.
  - repeat constructor; assumption.
  - repeat constructor; assumption.
Qed.

Local Lemma full_tree_connected : connected_subtree outer outer.
Proof.
  apply connected_at_root, cut_vertex, cut_cons; [|apply cut_nil].
  apply cut_vertex, cut_cons; [exact (cut_edge (Edge X))|apply cut_nil].
Qed.

Local Lemma full_tree_degree_two a :
  piece D names a [X] Z -> degree D a = 2 -> a = node alpha beta.
Proof.
  intros built grade.
  change (piece D names a (tree_inputs outer) (root outer)) in built.
  apply (piece_on_connected_subtree D names outer outer a
    full_tree_planar survivors distinct full_tree_connected) in built.
  inversion built as [|? r ? [|b bs] ? ? members children]; subst.
  inversion children as [|? ? ? ? inner_label empty]; subst.
  inversion empty; subst.
  inversion inner_label as [|? s ? [|leaf leaves] ? ? inner_members inner_children]; subst.
  inversion inner_children as [|? ? ? ? edge_label empty']; subst.
  inversion empty'; subst. inversion edge_label; subst.
  change (In c [q; beta; q']) in members.
  change (In c0 [f; alpha; f']) in inner_members.
  change (levels (D c) + (levels (D c0) + 0 + 0) = 2) in grade.
  destruct members as [->|[->|[->|[]]]];
    destruct inner_members as [->|[->|[->|[]]]];
    rewrite ?type_q, ?type_beta, ?type_q', ?type_f, ?type_alpha, ?type_f' in grade;
    cbn [levels Nat.add] in grade; try discriminate; reflexivity.
Qed.

Local Lemma top_generator_boundary sign :
  Permutation (part D sign [node alpha beta])
    (if sign then interchanger_source_chain else interchanger_target_chain).
Proof.
  unfold part, node, interchanger_source_chain, interchanger_target_chain,
    beta_then_alpha_chain, alpha_then_beta_chain.
  destruct first, sign; cbn [part flat_map boundary degree sum firstn fold_right];
    rewrite ?type_beta, ?type_alpha; cbn [view faces gap_of levels dim rev
      app firstn fold_right degree sum Nat.add]; rewrite ?type_alpha;
    first [apply Permutation_refl | apply perm_swap].
Qed.

Local Lemma source_target_disjoint b :
  In b interchanger_target_chain -> ~ In b interchanger_source_chain.
Proof.
  pose proof (Permutation_NoDup (Permutation_sym survivors) distinct) as tree_distinct.
  change (NoDup [Z; q; beta; q'; Y; f; alpha; f'; X]) in tree_distinct.
  apply NoDup_cons_iff in tree_distinct as [_ tree_distinct].
  apply NoDup_cons_iff in tree_distinct as [q_absent tree_distinct].
  apply NoDup_cons_iff in tree_distinct as [beta_absent tree_distinct].
  assert (q_not_beta : q <> beta) by (intros ->; apply q_absent; now left).
  assert (q_not_q' : q <> q') by (intros ->; apply q_absent; now right; left).
  assert (beta_not_q' : beta <> q') by (intros ->; apply beta_absent; now left).
  do 2 (apply NoDup_cons_iff in tree_distinct as [_ tree_distinct]).
  apply NoDup_cons_iff in tree_distinct as [f_absent _].
  assert (f_not_f' : f <> f') by (intros ->; apply f_absent; now right; left).
  clear q_absent beta_absent f_absent.
  unfold interchanger_source_chain, interchanger_target_chain, alpha_then_beta_chain,
    beta_then_alpha_chain, node.
  destruct first; cbn [In]; intros [<-|[<-|[]]] [same|[same|[]]];
    injection same; congruence.
Qed.

Local Lemma target_present :
  exists b, In b interchanger_target_chain.
Proof.
  unfold interchanger_target_chain, beta_then_alpha_chain, alpha_then_beta_chain.
  destruct first; [exists (node f beta)|exists (node alpha q)]; exact (or_introl eq_refl).
Qed.

Theorem reverse_interchanger_chain_impossible z :
  ~ is_cell D names gap [X] Z 2 interchanger_target_chain interchanger_source_chain z.
Proof.
  intros (_ & _ & graded & boundary).
  assert (negative_parts : forall b, In b (part D true z) -> In b interchanger_source_chain).
  { intros b occurs. unfold part in occurs. apply in_flat_map in occurs as (G & inside & face).
    rewrite Forall_forall in graded. destruct (graded G inside) as (built & grade & _).
    rewrite (full_tree_degree_two G built grade) in face.
    apply (Permutation_in b (top_generator_boundary true)).
    cbn [part flat_map]. apply in_or_app. now left. }
  destruct target_present as [b target].
  assert (on_left : In b (part D false z ++ interchanger_target_chain)) by
    (apply in_or_app; now right).
  apply (Permutation_in b boundary) in on_left.
  apply in_app_or in on_left. destruct on_left as [in_boundary|in_source].
  - exact (source_target_disjoint b target (negative_parts b in_boundary)).
  - exact (source_target_disjoint b target in_source).
Qed.

End InterchangerChains.


(* Values of the named paths in the two-arrow orientation test. *)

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
    (apply (Logic.proj2 (equality_free_contraction _ _ no_eq)); now split).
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
    intros Θ' st' listed. exact (Logic.proj1 (Logic.proj1 (ct_all_sound Θ' st' listed))). }
  assert (z_cell : the_cell (tyat Θ) (template_names Θ) A z).
  { apply (Logic.proj2 (eval_all_one_all_sound fuel)).
    - unfold template_names. apply seq_NoDup.
    - exact pasted.
    - change (In z (template_cell_choices Θ A)). rewrite computed. now left. }
  split.
  - eapply value_coh with (st := st) (z := z).
    + exact contraction.
    + rewrite contracted_type. eapply the_cell_equal_lookup; [|exact z_cell].
      intro x. symmetry. apply lookups.
    + intros x inside. exact (Logic.proj1 (each x inside)).
  - intros w evaluated. inversion evaluated as [| |? ? ? ? ? outcome b values' contracted cell args]; subst w.
    apply (Logic.proj1 (equality_free_contraction _ _ no_eq)) in contracted as [-> _].
    change (the_cell (now Θ st) (template_names Θ) (sub_ty (kappa st) A) b) in cell.
    rewrite contracted_type in cell.
    apply (the_cell_equal_lookup _ _ _ lookups _ _) in cell.
    destruct (Logic.proj2 (eval_all_one_all_complete fuel) (tyat Θ) (template_names Θ) A b
      (seq_NoDup _ _) pasted covered cell) as (result & listed & same).
    change (In result (template_cell_choices Θ A)) in listed.
    rewrite computed in listed. destruct listed as [<-|[]].
    eapply image_chain_permutation; [exact (Logic.proj2 values_supported _ _ _ _ cell)|exact same|].
    intros x inside. apply (Logic.proj2 (each x inside)). now apply args.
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
  apply (Logic.proj1 (exactly_one_cell_permute_endpoints _ _ _ _ _ _ _ _ _ _ _
    (Logic.proj2 interchanger_target_value _ target) (Logic.proj2 interchanger_source_value _ source) single)).
Qed.

End NamedInterchanger.


(* A typed top-chain value would give the forbidden reverse interchanger
   filler. The reduction applies in both gaps and through any template. *)

Section ReverseValue.
Context (first : bool) (X Y Z f alpha f' q beta q' : nat).
Local Abbreviation gap := (if first then 0 else 1).
Local Abbreviation tree := (interchanger_tree first X Y Z f alpha f' q beta q').
Local Abbreviation reverse_type := (reverse_interchanger_type first X Y Z f alpha f' q beta q').

Context (D : look) (xs : list nat).
Context (survivors : Permutation (tree_vars tree) xs).
Context (type_X : D X = star) (type_Y : D Y = star) (type_Z : D Z = star).
Context (type_f : D f = maps [var X] (var Y))
    (type_f' : D f' = maps [var X] (var Y))
    (type_q : D q = maps [var Y] (var Z))
    (type_q' : D q' = maps [var Y] (var Z)).
Context (type_alpha : D alpha = cell To gap (maps [var X] (var Y)) (var f) (var f'))
    (type_beta : D beta = cell To gap (maps [var Y] (var Z)) (var q) (var q')).

Theorem reverse_interchanger_no_typed_value :
  NoDup xs -> forall z, ~ typed_value_at D xs reverse_type z.
Proof.
  intros distinct z interpreted.
  destruct interpreted as (ins & out & a & b & base & target & source & built).
  change (Some ([var X], var Z) = Some (map var ins, var out)) in base.
  destruct ins as [|i [|j ins]]; try discriminate.
  injection base as <- <-.
  pose proof (interchanger_target_value first X Y Z f alpha f' q beta q' D xs
    survivors type_X type_Y type_Z type_f type_f' type_q type_q' type_alpha type_beta)
    as [_ unique_target].
  pose proof (interchanger_source_value first X Y Z f alpha f' q beta q' D xs
    survivors type_X type_Y type_Z type_f type_f' type_q type_q' type_alpha type_beta)
    as [_ unique_source].
  apply (reverse_interchanger_chain_impossible D first X Y Z f alpha f' q beta q' xs
    type_X type_Y type_Z type_f type_f' type_q type_q' type_alpha type_beta survivors distinct z).
  exact (AssignedCoherenceArguments.image_cell_endpoints_permutation D xs gap [X] Z 2 a b _ _ z
    (unique_target a target) (unique_source b source) built).
Qed.
End ReverseValue.

Section FromTypedValueExistence.
Context (Σ : list opaque).
Context (typed_values : forall Γ t A,
  pasting (tyat Γ) (seq 0 (length Γ)) ->
  derivable Σ (j_tm Γ t A) -> operation_free t ->
  exists z, typed_value_at (tyat Γ) (seq 0 (length Γ)) A z).

Theorem reverse_interchanger_underivable_from_typed_values
    Γ (first : bool) X Y Z f alpha f' q beta q' t :
  let gap := if first then 0 else 1 in
  let D := tyat Γ in
  let tree := interchanger_tree first X Y Z f alpha f' q beta q' in
  Permutation (tree_vars tree) (seq 0 (length Γ)) ->
  D X = star -> D Y = star -> D Z = star ->
  D f = maps [var X] (var Y) -> D f' = maps [var X] (var Y) ->
  D q = maps [var Y] (var Z) -> D q' = maps [var Y] (var Z) ->
  D alpha = cell To gap (maps [var X] (var Y)) (var f) (var f') ->
  D beta = cell To gap (maps [var Y] (var Z)) (var q) (var q') ->
  operation_free t ->
  ~ derivable Σ (j_tm Γ t (reverse_interchanger_type first X Y Z f alpha f' q beta q')).
Proof.
  intros gap D tree survivors type_X type_Y type_Z type_f type_f' type_q type_q'
    type_alpha type_beta free typed.
  assert (pasted : pasting D (seq 0 (length Γ))).
  { exists tree. split; [|exact survivors].
    exact (full_tree_planar D first X Y Z f alpha f' q beta q'
      type_X type_Y type_Z type_f type_f' type_q type_q' type_alpha type_beta). }
  destruct (typed_values Γ t _ pasted typed free) as (z & interpreted).
  apply (reverse_interchanger_no_typed_value first X Y Z f alpha f' q beta q'
    D (seq 0 (length Γ)) survivors type_X type_Y type_Z type_f type_f'
    type_q type_q' type_alpha type_beta (seq_NoDup _ _) z interpreted).
Qed.
End FromTypedValueExistence.

Local Lemma typed_value_existence Σ :
  definitions_ok Σ ->
  forall Γ t A, pasting (tyat Γ) (seq 0 (length Γ)) ->
  derivable Σ (j_tm Γ t A) -> operation_free t ->
  exists z, typed_value_at (tyat Γ) (seq 0 (length Γ)) A z.
Proof.
  intros checked Γ t A pasted typed free.
  destruct (typed_operation_free_assigned_value Σ Γ t A checked pasted typed free)
    as (z & _ & interpreted).
  now exists z.
Qed.

Definition reverse_interchanger_underivable Σ (checked : definitions_ok Σ) :=
  reverse_interchanger_underivable_from_typed_values Σ (typed_value_existence Σ checked).
