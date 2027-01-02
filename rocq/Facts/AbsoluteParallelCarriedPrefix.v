(* The two native carrier-field actions and their literal substitutions. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsoluteParallelConeReadout AbsoluteParallelSampleObservation AbsoluteParallelPlacement AbsoluteParallelSyntax AbsoluteParallelTyping
  AbsolutePositiveDiagonalComparison AbsolutePositiveRepeat AbsolutePositiveSectionComparison AbsoluteTerminalIdentity
  AbsolutePositiveDelta CarrierSourceFormation CompleteSubstitution ConePartsSubstitution ConeSubstitution ContractionReflexivityTyping
  EqualityPathTransport EqualityTelescopeFormation NamedScope PartSourceArity ReflexivityTemplate SimultaneousWhiskArguments SimultaneousWhiskTyping SimultaneousWhiskDiskSyntax DirectedIdentityMover FieldMorphismComputation MorphismPrefixFormation MorphismSourceWeakening
  MorphismTelescopeFormation OperationFramePlugs OrdinaryMorphismFormation OrdinaryLastLiftFormation PasteSubstitution PlacesAmbientSyntax RecordedCarrierFieldFormation
  RecordedCarrierSubstitution RecordedSignatureFormation RecordedSignatureSyntax RenamingSound ResultTypeFormation Presupposition
  ResidualFormation RenamingSyntax RuleWidths SignatureContextSubstitution SourceSubstitution SubstitutionJudgment TermFormation TypedRenaming.
Import ListNotations.

Local Definition short_action g k C s tau h z :=
  let es := entries (parallel_sg g k C) in
  carried self_pull Last es (atom_of (absolute_parallel_first_ty g k C) [Some 1])
    s tau h (one_mor Last es s) z.

Local Definition long_action g k C s tau h z :=
  let es := entries (cell_sg g k C) in
  carried self_pull Last es (atom_of (absolute_parallel_second_ty g k C) [Some 1])
    s tau h (one_mor Last es s) z.

Local Definition adjacent_input_type g k C tau := (absolute_parallel_first_ty g k C)[^tau].

Local Lemma adjacent_second_instance g k C y tau :
  (absolute_parallel_second_ty g k C)[^y::tau] = adjacent_input_type g k C tau.
Proof.
  unfold adjacent_input_type. rewrite absolute_parallel_second_level.
  change ((wk_ty (length [y]) (absolute_parallel_first_ty g k C))[^ [y]++tau] =
    (absolute_parallel_first_ty g k C)[^tau]).
  now rewrite reflexivity_substitute_outer.
Qed.

Local Definition short_identity_comparison g k C s z :=
  let es := entries (parallel_sg g k C) in
  one_at self_pull Last es (atom_of (absolute_parallel_first_ty g k C) [Some 1])
    s (one_mor Last es s) z.

Local Definition long_identity_comparison g k C s z :=
  let es := entries (cell_sg g k C) in
  one_at self_pull Last es (atom_of (absolute_parallel_second_ty g k C) [Some 1])
    s (one_mor Last es s) z.

Local Lemma absolute_field_recorded g k C (first : bool) :
  let es := if first then entries (parallel_sg g k C) else entries (cell_sg g k C) in
  let A := if first then absolute_parallel_first_ty g k C else absolute_parallel_second_ty g k C in
  operation_entry es (field A [Some 1]).
Proof.
  destruct first.
  - pose proof (AbsolutePositiveDiagonalComparison.absolute_parallel_operation_entries g (S k) C) as ops.
    rewrite absolute_parallel_entries_step in ops.
    destruct (operation_entry_split _ _ ops) as [prefix _].
    now apply operation_entry_split in prefix as [_ op].
  - pose proof (AbsolutePositiveDiagonalComparison.absolute_parallel_operation_entries g (S k) C) as ops.
    rewrite absolute_parallel_entries_step in ops.
    rewrite absolute_cell_entries. now apply operation_entry_split in ops as [_ op].
Qed.

Local Lemma absolute_field_carrier_base g k C (first : bool) :
  let es := if first then entries (parallel_sg g k C) else entries (cell_sg g k C) in
  let A := if first then absolute_parallel_first_ty g k C else absolute_parallel_second_ty g k C in
  exists later Z, es = later ++ [carrier] /\
    base_of (view A) = Some ([var (total entry_size later)],Z).
Proof.
  destruct (AbsoluteParallelPlacement.absolute_parallel_fields g k C) as (later & shape & width & _).
  destruct first.
  - exists later, (wk (1+2*k) C). split; [exact shape|].
    destruct (absolute_parallel_first_base g k C) as [based base].
    apply AbsoluteParallelConeReadout.parallel_field_base; [exact based|now rewrite width].
  - exists (field (absolute_parallel_first_ty g k C) [Some 1] :: later), (wk (2+2*k) C).
    rewrite absolute_cell_entries,shape. split; [reflexivity|].
    destruct (absolute_parallel_second_base g k C) as [based base].
    apply AbsoluteParallelConeReadout.parallel_field_base; [exact based|].
    cbn [total entry_size]. now rewrite width.
Qed.

Local Lemma absolute_carried_field_formation Sigma Gamma g k C (first : bool) s tau h z y :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  let P := if first then parallel_sg g k C else cell_sg g k C in
  let es := entries P in let id := one_mor Last es s in
  let A := if first then absolute_parallel_first_ty g k C else absolute_parallel_second_ty g k C in
  derivable Sigma (j_args Gamma (z::s) (sg_ctx (field A [Some 1] :: es))) ->
  derivable Sigma (j_args Gamma (y::tau) (sg_ctx (field A [Some 1] :: es))) ->
  derivable Sigma (j_args Gamma h (mor_ctx P s tau id)) ->
  let W := last s (var 0) in let a := atom_of A [Some 1] in
  let out := pre W (last h (var 0)) (Cel (view (A[^tau])) y) in
  let point := pre W (last id (var 0)) (Cel (view (A[^s])) z) in
  derivable Sigma (j_ty Gamma
    (eqT (ty_of (hom_of out)) (carried self_pull Last es a s tau h id z) (term out))) /\
  derivable Sigma (j_tm Gamma (one_at self_pull Last es a s id z)
    (eqT (ty_of (hom_of point)) (carried self_pull Last es a s s id id z) (term point))).
Proof.
  intros checked gap Ct P es id A src tgt morph W a out point.
  destruct (absolute_field_carrier_base g k C first) as (later & Z & tail & base).
  pose proof (absolute_field_recorded g k C first) as recorded.
  cbv zeta in tail,base,recorded. fold P es A in tail,base,recorded.
  assert (shape : P = Sg Last (later ++ [carrier])).
  { destruct first; exact (f_equal (Sg Last) tail). }
  assert (fragment : operation_entries es).
  { unfold es,P. destruct first.
    - apply AbsolutePositiveDiagonalComparison.absolute_parallel_operation_entries.
    - apply AbsolutePositiveSectionComparison.absolute_cell_operation_entries. }
  assert (formed : derivable Sigma (j_ctx (sg_ctx (field A [Some 1] :: es) ++ Gamma))).
  { destruct first.
    - pose proof (absolute_cell_signature_formed Sigma Gamma g k C checked gap Ct) as full.
      inversion full as [e placed premises]; subst e.
      exact (eq_rect _ (fun es => derivable Sigma (j_ctx (sg_ctx es ++ Gamma))) (Forall_inv premises) _
        (absolute_cell_entries g k C)).
    - pose proof (absolute_parallel_signature_formed Sigma Gamma g (S k) C checked gap Ct) as full.
      inversion full as [e placed premises]; subst e.
      pose proof (Forall_inv premises) as ctx. rewrite absolute_parallel_entries_step in ctx.
      unfold A,es,P. rewrite absolute_cell_entries. exact ctx. }
  assert (placed : operation_entry es (field A [Some 1])) by (destruct first; exact recorded).
  assert (es_shape : es = later ++ [carrier]) by (destruct first; exact tail).
  unfold out,point,a,id in *.
  rewrite es_shape in src,tgt,fragment,placed,formed |- *.
  rewrite shape,es_shape in morph.
  exact (recorded_carrier_field_formation Sigma Gamma later A Z s tau h z y
    checked base fragment placed formed src tgt morph).
Qed.

Local Lemma absolute_adjacent_annotation_substitution f g k C (first : bool) :
  let P := if first then parallel_sg g k C else cell_sg g k C in
  let A := if first then absolute_parallel_first_ty g k C else absolute_parallel_second_ty g k C in
  sub_ty (up_sub (sg_size P) f) A =
    if first then absolute_parallel_first_ty g k (sub f C) else absolute_parallel_second_ty g k (sub f C).
Proof.
  destruct first; cbv zeta.
  - pose proof (f_equal entries (absolute_cell_substitution f g k C)) as comparison.
    rewrite substitute_entries_direction, !absolute_cell_entries, substitute_entries_cons in comparison.
    injection comparison as head _. exact head.
  - pose proof (f_equal entries (absolute_parallel_substitution f g (S k) C)) as comparison.
    rewrite substitute_entries_direction, !absolute_parallel_entries_step, substitute_entries_cons in comparison.
    rewrite <- (absolute_cell_entries g k C), <- (absolute_cell_entries g k (sub f C)) in comparison.
    injection comparison as head _. exact head.
Qed.

Local Lemma adjacent_prefix_signature_substitution f g k C (first : bool) :
  sub_sg f (if first then parallel_sg g k C else cell_sg g k C) =
    if first then parallel_sg g k (sub f C) else cell_sg g k (sub f C).
Proof. destruct first; [apply absolute_parallel_substitution|apply absolute_cell_substitution]. Qed.

Local Lemma absolute_adjacent_identity_substitution f g k C (first : bool) s z :
  let P := if first then parallel_sg g k C else cell_sg g k C in
  let Q := if first then parallel_sg g k (sub f C) else cell_sg g k (sub f C) in
  let A := if first then absolute_parallel_first_ty g k C else absolute_parallel_second_ty g k C in
  let B := if first then absolute_parallel_first_ty g k (sub f C) else absolute_parallel_second_ty g k (sub f C) in
  length s = sg_size P ->
  sub_args f (one_mor Last (entries P) s) = one_mor Last (entries Q) (sub_args f s) ->
  sub f (one_at self_pull Last (entries P) (atom_of A [Some 1]) s (one_mor Last (entries P) s) z) =
    one_at self_pull Last (entries Q) (atom_of B [Some 1]) (sub_args f s)
      (one_mor Last (entries Q) (sub_args f s)) (sub f z).
Proof.
  intros P Q A B width ih.
  destruct (absolute_field_carrier_base g k C first) as (later & Z & shape & base).
  assert (es : entries P = later ++ [carrier]) by (destruct first; exact shape).
  assert (psg : P = Sg Last (later ++ [carrier])) by (destruct first; exact (f_equal (Sg Last) es)).
  assert (signature : sub_sg f (Sg Last (later ++ [carrier])) = Q).
  { rewrite <- psg. unfold P,Q. apply adjacent_prefix_signature_substitution. }
  assert (force_size : sg_size P = S (total entry_size later)).
  { unfold sg_size. rewrite es,carrier_signature_width. cbn [entry_size]. lia. }
  assert (ones_width : length (one_mor Last (later ++ [carrier]) s) = S (total mor_size later)).
  { rewrite one_mor_length,carrier_signature_width. cbn [mor_size]. lia. }
  fold A in base.
  rewrite es at 1 2.
  pose proof (recorded_one_at_substitution f Last later A Z s (one_mor Last (later ++ [carrier]) s) z
    base ltac:(lia) ones_width) as step.
  cbv zeta in step. rewrite signature in step.
  pose proof (absolute_adjacent_annotation_substitution f g k C first) as annotation.
  cbv zeta in annotation. fold P A B in annotation.
  change (total entry_size (later ++ [carrier])) with (sg_size (Sg Last (later ++ [carrier]))) in step.
  rewrite <- psg,annotation, <- es,ih in step.
  rewrite <- es. exact step.
Qed.

Local Lemma prefix_one_mor_cell g k C x s :
  one_mor Last (entries (cell_sg g k C)) (x::s) =
    short_identity_comparison g k C s x :: one_mor Last (entries (parallel_sg g k C)) s.
Proof. rewrite absolute_cell_entries. reflexivity. Qed.

Local Lemma prefix_one_mor_parallel g k C y x s :
  one_mor Last (entries (parallel_sg g (S k) C)) (y::x::s) =
    long_identity_comparison g k C (x::s) y :: one_mor Last (entries (cell_sg g k C)) (x::s).
Proof. rewrite absolute_parallel_entries_step, <- absolute_cell_entries. reflexivity. Qed.

Local Lemma absolute_cell_identity_substitution_step f g k C :
  (forall s, length s = sg_size (parallel_sg g k C) ->
    sub_args f (one_mor Last (entries (parallel_sg g k C)) s) =
    one_mor Last (entries (parallel_sg g k (sub f C))) (sub_args f s)) ->
  forall s, length s = sg_size (cell_sg g k C) ->
    sub_args f (one_mor Last (entries (cell_sg g k C)) s) =
    one_mor Last (entries (cell_sg g k (sub f C))) (sub_args f s).
Proof.
  intros IH [|x s] width; [rewrite absolute_cell_size in width; discriminate|].
  assert (short_width : length s = sg_size (parallel_sg g k C)).
  { rewrite AbsoluteParallelTyping.parallel_size, absolute_cell_size in *. cbn [length] in width. lia. }
  specialize (IH s short_width).
  change (sub_args f (x::s)) with (sub f x :: sub_args f s).
  rewrite !prefix_one_mor_cell. cbn [sub_args map]. fold (sub_args f (one_mor Last (entries (parallel_sg g k C)) s)).
  rewrite IH. f_equal. exact (absolute_adjacent_identity_substitution f g k C true s x short_width IH).
Qed.

Local Lemma absolute_parallel_identity_substitution f g k C s :
  length s = sg_size (parallel_sg g k C) ->
  sub_args f (one_mor Last (entries (parallel_sg g k C)) s) =
    one_mor Last (entries (parallel_sg g k (sub f C))) (sub_args f s).
Proof.
  revert s. induction k as [|k IH]; intros [|y s] width.
  - discriminate.
  - destruct s; [|discriminate].
    change ([sub f (id_ob y)] = [id_ob (sub f y)]). now rewrite PasteSubstitution.subst_identity.
  - rewrite AbsoluteParallelTyping.parallel_size in width. discriminate.
  - destruct s as [|x s]; [rewrite AbsoluteParallelTyping.parallel_size in width; cbn [length] in width; lia|].
    assert (short_width : length (x::s) = sg_size (cell_sg g k C)).
    { rewrite AbsoluteParallelTyping.parallel_size in width. rewrite absolute_cell_size. cbn [length] in *. lia. }
    pose proof (absolute_cell_identity_substitution_step f g k C IH (x::s) short_width) as step.
    change (sub_args f (y::x::s)) with (sub f y :: sub f x :: sub_args f s).
    rewrite !prefix_one_mor_parallel.
    change (sub_args f (long_identity_comparison g k C (x::s) y :: one_mor Last (entries (cell_sg g k C)) (x::s)))
      with (sub f (long_identity_comparison g k C (x::s) y) :: sub_args f (one_mor Last (entries (cell_sg g k C)) (x::s))).
    rewrite step. f_equal. exact (absolute_adjacent_identity_substitution f g k C false (x::s) y short_width step).
Qed.

Local Lemma absolute_adjacent_action_substitution f g k C (first : bool) s tau h z :
  let P := if first then parallel_sg g k C else cell_sg g k C in
  let Q := if first then parallel_sg g k (sub f C) else cell_sg g k (sub f C) in
  let A := if first then absolute_parallel_first_ty g k C else absolute_parallel_second_ty g k C in
  let B := if first then absolute_parallel_first_ty g k (sub f C) else absolute_parallel_second_ty g k (sub f C) in
  length s = sg_size P ->
  sub f (carried self_pull Last (entries P) (atom_of A [Some 1]) s tau h (one_mor Last (entries P) s) z) =
    carried self_pull Last (entries Q) (atom_of B [Some 1])
      (sub_args f s) (sub_args f tau) (sub_args f h) (one_mor Last (entries Q) (sub_args f s)) (sub f z).
Proof.
  intros P Q A B width.
  assert (ih : sub_args f (one_mor Last (entries P) s) = one_mor Last (entries Q) (sub_args f s)).
  { unfold P,Q in *. destruct first.
    - now apply absolute_parallel_identity_substitution.
    - apply absolute_cell_identity_substitution_step; [apply absolute_parallel_identity_substitution|exact width]. }
  destruct (absolute_field_carrier_base g k C first) as (later & Z & shape & base).
  assert (es : entries P = later ++ [carrier]) by (destruct first; exact shape).
  assert (psg : P = Sg Last (later ++ [carrier])) by (destruct first; exact (f_equal (Sg Last) es)).
  assert (signature : sub_sg f (Sg Last (later ++ [carrier])) = Q).
  { rewrite <- psg. unfold P,Q. apply adjacent_prefix_signature_substitution. }
  assert (force_size : sg_size P = S (total entry_size later)).
  { unfold sg_size. rewrite es,carrier_signature_width. cbn [entry_size]. lia. }
  assert (ones_width : length (one_mor Last (later ++ [carrier]) s) = S (total mor_size later)).
  { rewrite one_mor_length,carrier_signature_width. cbn [mor_size]. lia. }
  fold A in base.
  pose proof (recorded_carried_substitution f Last later A Z s tau h (one_mor Last (later ++ [carrier]) s) z
    base ltac:(lia) ones_width) as step.
  cbv zeta in step. rewrite signature in step.
  pose proof (absolute_adjacent_annotation_substitution f g k C first) as annotation.
  cbv zeta in annotation. fold P A B in annotation.
  change (total entry_size (later ++ [carrier])) with (sg_size (Sg Last (later ++ [carrier]))) in step.
  rewrite <- psg,annotation, <- es,ih in step.
  exact step.
Qed.

Local Lemma adjacent_part_action newer arguments later A Z x s tau h :
  length arguments = length newer ->
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  cone_ones (later ++ [carrier]) s = one_mor Last (later ++ [carrier]) s ->
  let es := later ++ [carrier] in
  let P := Sg Last (newer ++ field A [Some 1] :: es) in
  carried_ (part_at P (arguments ++ x :: s) (length es)) (h++tau) =
  carried self_pull Last es (atom_of A [Some 1]) s tau h (one_mor Last es s) x.
Proof.
  intros width base ones es P. unfold P.
  rewrite part_at_from_suffix by exact width.
  unfold part_at.
  change (length (entries (Sg Last (field A [Some 1] :: es)))) with (S (length es)).
  replace (S (length es)-length es) with 1 by lia.
  cbn [entries Nat.sub nth skipn carried_]. fold es in ones. rewrite ones.
  assert (atom : atom_of A [Some 1] = Atom A [of_ty (var (total entry_size later)) (Some 1)]).
  { unfold atom_of,inputs. now rewrite base. }
  rewrite atom. symmetry. apply PullbackMorphismFormation.unary_carried_self.
Qed.

Local Lemma lift_list_successor P args i :
  lifts P args (S i) = lft P args i :: lifts P args i.
Proof.
  unfold lifts. rewrite seq_S,rev_app_distr. reflexivity.
Qed.


Local Lemma adjacent_full_carried_shape g k C s z t (first : bool) :
  length s = sg_size (parallel_sg g k C) ->
  let P := parallel_sg g (S k) C in
  let args := t::z::s in
  absolute_parallel_carried g (S k) k C args first =
  if first then short_action g k C s (skipn 2 (gens P)) (lifts P args (S (2*k))) z
  else long_action g k C (z::s) (tl (gens P)) (lifts P args (S (S (2*k)))) t.
Proof.
  intros width P args.
  assert (size : sg_size P = S (2*S k)) by apply AbsoluteParallelTyping.parallel_size.
  unfold absolute_parallel_carried. cbv zeta. fold P args.
  destruct first.
  - set (A := absolute_parallel_first_ty g k C).
    set (B := absolute_parallel_second_ty g k C).
    destruct (absolute_field_carrier_base g k C true) as (later & Z & es & base).
    cbv zeta in es,base. fold A in base.
    assert (whole : P = Sg Last ([field B [Some 1]] ++ field A [Some 1] :: later ++ [carrier])).
    { unfold P. exact (f_equal (Sg Last) (eq_trans (absolute_parallel_entries_step g k C)
      (f_equal (fun e => [field B [Some 1];field A [Some 1]] ++ e) es))). }
    assert (elen : length (later ++ [carrier]) = S (2*k))
      by (rewrite <- es; apply AbsoluteParallelConeReadout.parallel_fields_length).
    pose proof (absolute_parallel_cone_ones g k C s width) as ones. rewrite es in ones.
    unfold parallel_field_number.
    replace (sg_size P-S (2*k)) with 2 by (rewrite size; lia).
    pose proof (adjacent_part_action [field B [Some 1]] [t] later A Z z s
      (skipn 2 (gens P)) (lifts P args (S (2*k))) eq_refl base ones) as action.
    cbv zeta in action. rewrite elen, <- whole in action.
    unfold short_action. rewrite es. exact action.
  - set (B := absolute_parallel_second_ty g k C).
    destruct (absolute_field_carrier_base g k C false) as (later & Z & es & base).
    cbv zeta in es,base. fold B in base.
    assert (extension : entries P = field B [Some 1] :: entries (cell_sg g k C)).
    { unfold P. rewrite absolute_parallel_entries_step,absolute_cell_entries. reflexivity. }
    assert (whole : P = Sg Last ([] ++ field B [Some 1] :: later ++ [carrier])).
    { exact (f_equal (Sg Last) (eq_trans extension (f_equal (cons (field B [Some 1])) es))). }
    assert (elen : length (later ++ [carrier]) = S (S (2*k))).
    { rewrite <- es,absolute_cell_entries. cbn [length].
      now rewrite AbsoluteParallelConeReadout.parallel_fields_length. }
    assert (ones : cone_ones (later ++ [carrier]) (z::s) = one_mor Last (later ++ [carrier]) (z::s)).
    { pose proof (absolute_parallel_cone_ones g (S k) C args
        ltac:(unfold args; rewrite AbsoluteParallelTyping.parallel_size in width |- *; cbn [length]; lia)) as full.
      fold P in full. rewrite extension in full. unfold args in full.
      change (one_at no_self Last (entries (cell_sg g k C)) (atom_of B [Some 1]) (z::s)
        (cone_ones (entries (cell_sg g k C)) (z::s)) t :: cone_ones (entries (cell_sg g k C)) (z::s) =
        long_identity_comparison g k C (z::s) t :: one_mor Last (entries (cell_sg g k C)) (z::s)) in full.
      rewrite <- es. exact (f_equal (@tl tm) full). }
    unfold parallel_field_number.
    replace (sg_size P-S (S (2*k))) with 1 by (rewrite size; lia).
    pose proof (adjacent_part_action [] [] later B Z t (z::s)
      (tl (gens P)) (lifts P args (S (S (2*k)))) eq_refl base ones) as action.
    cbv zeta in action. rewrite elen, <- whole in action. unfold long_action. rewrite es. exact action.
Qed.
