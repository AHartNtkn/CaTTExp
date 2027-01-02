(* Read the stored morphism coordinate of a native parallel field. *)
From Stdlib Require Import Lia List.
From CaTTExp.Kernel Require Import Judgments Notions.
From CaTTExp.Facts Require Import AbsolutePositiveRepeat AbsoluteNativeMoverTypes AbsoluteParallelCarriedPrefix
  AbsoluteParallelConeEta AbsoluteParallelPlacement AbsoluteParallelSyntax AbsoluteParallelTyping
  AbsolutePositiveDiagonalComparison AbsolutePositiveSectionComparison CarrierSourceFormation
  CertifiedLiftRow ConeSubstitution MorphismTelescopeFormation Presupposition ResultTypeFormation
  RecordedSignatureFormation RecordedSignatureSyntax RuleWidths SubstitutionJudgment.
Import ListNotations.

Definition absolute_mover_field_prefix g k C (first : bool) :=
  if first then parallel_sg g k C else cell_sg g k C.

Definition absolute_mover_field_annotation g k C (first : bool) :=
  if first then absolute_parallel_first_ty g k C else absolute_parallel_second_ty g k C.

Definition absolute_mover_pair_prefix (first : bool) (s : list tm) :=
  if first then s else tl s.

Definition absolute_mover_carried_field g k C (first : bool) s tau h x :=
  if first then AbsoluteParallelCarriedPrefix.short_action g k C s tau h x
  else AbsoluteParallelCarriedPrefix.long_action g k C s tau h x.

Definition absolute_mover_carried_field_beta g k C (first : bool) s x :=
  if first then AbsoluteParallelCarriedPrefix.short_identity_comparison g k C s x
  else AbsoluteParallelCarriedPrefix.long_identity_comparison g k C s x.

Local Lemma head_morphism_field_at Sigma Gamma es A r σ τ h x y c :
  all_entries AnySignature [] [] None (field A r :: es) ->
  let P := Sg Last (field A r :: es) in
  derivable Sigma (j_args Gamma (x::σ) (sg_ctx (entries P))) ->
  derivable Sigma (j_args Gamma (y::τ) (sg_ctx (entries P))) ->
  derivable Sigma (j_args Gamma h (mor_ctx (Sg Last es) σ τ (one_mor Last es σ))) ->
  derivable Sigma (j_args Gamma (c::h) (mor_ctx P (x::σ) (y::τ) (one_mor Last (entries P) (x::σ)))) ->
  derivable Sigma (j_tm Gamma c
    (comp_at self_pull Last es (Atom A (part_sources es (field A r) 0)) σ τ h (one_mor Last es σ) x y)).
Proof.
  intros placed P src tgt morph full.
  set (e := field A r). fold e in placed.
  pose proof (arguments_length _ _ _ _ src) as ws. rewrite sg_ctx_length in ws.
  pose proof (arguments_length _ _ _ _ tgt) as wt. rewrite sg_ctx_length in wt.
  pose proof (arguments_length _ _ _ _ morph) as wh. rewrite mor_ctx_length in wh.
  change (length h = total mor_size es) in wh.
  set (id := one_mor Last (e::es) (x::σ)). fold id in full.
  assert (id_size : length id = total mor_size (e::es)) by apply one_mor_length.
  assert (index : total mor_size es < total mor_size (e::es)).
  { unfold e. cbn [total mor_size]. lia. }
  pose proof (instantiated_morphism_component AnySignature Last (e::es) (x::σ) (y::τ)
    h id (total mor_size es) None placed ws wt wh id_size index) as instance.
  assert (unfolded : id = one_comp Last es e 0 (x::σ) (one_mor Last es σ) :: one_mor Last es σ).
  { unfold id. apply identity_at_new_entry; reflexivity. }
  change (derivable Sigma (j_args Gamma (c::h) (mor_ctx (Sg Last (e::es)) (x::σ) (y::τ) id))) in full.
  rewrite unfolded in full.
  rewrite morphism_context_new_entry in full by reflexivity.
  cbv zeta in full. fold e in full.
  apply arguments_ext_iff in full as [_ component].
  rewrite <- unfolded in component.
  change (derivable Sigma (j_tm Gamma c
    (sub_ty (at_ h) (mor_ty Last (entries (wk_sg (total mor_size es) P)) (total mor_size es)
      (map (wk (total mor_size es)) (x::σ)) (map (wk (total mor_size es)) (y::τ))
      (vs 0 (total mor_size es)) (map (wk (total mor_size es)) id))))) in component.
  unfold P in component. fold e in component. rewrite instance in component.
  rewrite unfolded,mor_type_at_new_entry in component by reflexivity.
  exact component.
Qed.

Local Lemma absolute_mover_pair_annotation g k C (first : bool) s :
  (if first then True else s <> []) ->
  (absolute_mover_field_annotation g k C first)[^s] =
    absolute_mover_raw_type g k C (absolute_mover_pair_prefix first s).
Proof.
  destruct first; [reflexivity|].
  destruct s as [|x s]; [contradiction|].
  intros _. apply AbsoluteParallelCarriedPrefix.adjacent_second_instance.
Qed.

Local Lemma absolute_mover_pair_width Sigma Gamma g k C (first : bool) s :
  derivable Sigma (j_args Gamma s (sg_ctx (entries (absolute_mover_field_prefix g k C first)))) ->
  length (absolute_mover_pair_prefix first s) = 1+2*k /\
  (if first then True else s <> []) /\
  last s (var 0) = last (absolute_mover_pair_prefix first s) (var 0).
Proof.
  intro typed. pose proof (arguments_length _ _ _ _ typed) as len.
  rewrite sg_ctx_length in len.
  destruct first.
  - unfold absolute_mover_field_prefix in len.
    change (length s = sg_size (parallel_sg g k C)) in len.
    rewrite AbsoluteParallelTyping.parallel_size in len. now repeat split.
  - unfold absolute_mover_field_prefix in len.
    change (length s = sg_size (cell_sg g k C)) in len.
    rewrite AbsolutePositiveRepeat.absolute_cell_size in len.
    destruct s as [|a [|b rest]]; cbn [length] in len; try lia.
    split; [cbn [absolute_mover_pair_prefix tl length]; lia|].
    split; [discriminate|reflexivity].
Qed.

Local Lemma absolute_mover_field_last g k C (first : bool) s :
  length (absolute_mover_pair_prefix first s) = 1+2*k ->
  (if first then True else s <> []) ->
  let P := absolute_mover_field_prefix g k C first in
  last (one_mor Last (entries P) s) (var 0) = id_ob (last s (var 0)).
Proof.
  intros width nonempty P.
  destruct (AbsoluteParallelPlacement.absolute_parallel_fields g k C) as (later & shape & size & fields).
  assert (bare : Forall (fun e => match e with field _ _ => True | _ => False end) later).
  { induction fields as [|e rest tag tags IH]; [constructor|].
    destruct e; cbn in tag; try contradiction. now constructor. }
  destruct first.
  - unfold P,absolute_mover_field_prefix. rewrite shape.
    apply AbsoluteParallelConeEta.last_one_morphism; [exact bare|cbn [absolute_mover_pair_prefix] in width; lia].
  - unfold P,absolute_mover_field_prefix. rewrite absolute_cell_entries,shape.
    change (last (one_mor Last ((field (absolute_parallel_first_ty g k C) [Some 1]::later) ++ [carrier]) s) (var 0) =
      id_ob (last s (var 0))).
    apply AbsoluteParallelConeEta.last_one_morphism; [now constructor|].
    cbn [total entry_size].
    destruct s as [|x s]; [contradiction|]. cbn [absolute_mover_pair_prefix tl length] in *. lia.
Qed.

Local Lemma absolute_mover_field_placement g k C (first : bool) :
  let P := absolute_mover_field_prefix g k C first in
  let A := absolute_mover_field_annotation g k C first in
  all_entries AnySignature [] [] None (field A [Some 1] :: entries P).
Proof.
  intros P A.
  assert (frag : operation_entries (field A [Some 1] :: entries P)).
  { pose proof (AbsolutePositiveDiagonalComparison.absolute_parallel_operation_entries g (S k) C) as full.
    rewrite absolute_parallel_entries_step in full. destruct first.
    - now apply operation_entry_split in full as [short _].
    - unfold P,A,absolute_mover_field_prefix,absolute_mover_field_annotation. now rewrite absolute_cell_entries. }
  destruct (RecordedSignatureSyntax.operation_entry_properties [] _ frag) as (_ & _ & _ & place). exact place.
Qed.

Theorem absolute_mover_carried_field_typed Sigma Gamma g k C (first : bool) s tau h x y :
  definitions_ok Sigma -> g <= 1 -> derivable Sigma (j_tm Gamma C star) ->
  let P := absolute_mover_field_prefix g k C first in let A := absolute_mover_field_annotation g k C first in
  derivable Sigma (j_args Gamma (x::s) (sg_ctx (field A [Some 1]::entries P))) ->
  derivable Sigma (j_args Gamma (y::tau) (sg_ctx (field A [Some 1]::entries P))) ->
  derivable Sigma (j_args Gamma h (mor_ctx P s tau (one_mor Last (entries P) s))) ->
  let W := last s (var 0) in let K := absolute_mover_observation_gap g k in
  let T := absolute_mover_pair_prefix first tau in let S := absolute_mover_pair_prefix first s in
  let L := absolute_mover_image_type g k C T W (last h (var 0)) in
  let I := absolute_mover_image_type g k C S W (id_ob W) in
  derivable Sigma (j_tm Gamma (absolute_mover_carried_field g k C first s tau h x) L) /\
  derivable Sigma (j_tm Gamma (absolute_mover_image g k C T W (last h (var 0)) y) L) /\
  derivable Sigma (j_tm Gamma (absolute_mover_carried_field_beta g k C first s x)
    (cell Eq K I (absolute_mover_carried_field g k C first s s (one_mor Last (entries P) s) x)
      (absolute_mover_image g k C S W (id_ob W) x))) /\
  forall c, derivable Sigma (j_args Gamma (c::h)
    (mor_ctx (Sg Last (field A [Some 1]::entries P)) (x::s) (y::tau)
      (one_mor Last (field A [Some 1]::entries P) (x::s)))) ->
    derivable Sigma (j_tm Gamma c (cell Eq K L (absolute_mover_carried_field g k C first s tau h x)
      (absolute_mover_image g k C T W (last h (var 0)) y))).
Proof.
  intros checked gap Ct P A src tgt morph W K T S L I.
  pose proof src as source. change (derivable Sigma (j_args Gamma (x::s) (A::sg_ctx (entries P)))) in source.
  apply arguments_ext_iff in source as [source _].
  pose proof tgt as target. change (derivable Sigma (j_args Gamma (y::tau) (A::sg_ctx (entries P)))) in target.
  apply arguments_ext_iff in target as [target _].
  destruct (absolute_mover_pair_width Sigma Gamma g k C first s source) as (swidth & source_guard & _).
  destruct (absolute_mover_pair_width Sigma Gamma g k C first tau target) as (twidth & target_guard & _).
  fold S in swidth. fold T in twidth.
  pose proof (absolute_mover_pair_annotation g k C first s source_guard) as source_type.
  pose proof (absolute_mover_pair_annotation g k C first tau target_guard) as target_type.
  fold A S in source_type. fold A T in target_type.
  pose proof (absolute_mover_field_last g k C first s swidth source_guard) as last_identity.
  cbv zeta in last_identity. fold P W in last_identity.
  pose proof (AbsoluteParallelCarriedPrefix.absolute_carried_field_formation Sigma Gamma g k C first
    s tau h x y checked gap Ct src tgt morph) as formed.
  cbv zeta in formed. fold A P W in formed.
  set (a := atom_of A [Some 1]).
  fold a in formed.
  assert (carry : forall tau' h', carried self_pull Last (entries P) a s tau' h'
      (one_mor Last (entries P) s) x = absolute_mover_carried_field g k C first s tau' h' x)
    by (destruct first; reflexivity).
  assert (beta : one_at self_pull Last (entries P) a s (one_mor Last (entries P) s) x =
    absolute_mover_carried_field_beta g k C first s x) by (destruct first; reflexivity).
  destruct formed as [formed identity].
  change (derivable Sigma (j_ty Gamma (eqT (ty_of (hom_of (pre W (last h (var 0))
    (Cel (view (A[^tau])) y)))) (carried self_pull Last (entries P) a s tau h (one_mor Last (entries P) s) x)
    (term (pre W (last h (var 0)) (Cel (view (A[^tau])) y)))))) in formed.
  set (id := one_mor Last (entries P) s).
  change (derivable Sigma (j_tm Gamma (one_at self_pull Last (entries P) a s id x)
    (eqT (ty_of (hom_of (pre W (last id (var 0)) (Cel (view (A[^s])) x))))
      (carried self_pull Last (entries P) a s s id id x)
      (term (pre W (last id (var 0)) (Cel (view (A[^s])) x)))))) in identity.
  unfold id in identity.
  rewrite !carry,target_type in formed.
  rewrite !carry,beta,source_type,last_identity in identity.
  destruct (absolute_mover_image_matches_native g k C T W (last h (var 0)) y gap twidth) as [tshape tterm].
  destruct (absolute_mover_image_matches_native g k C S W (id_ob W) x gap swidth) as [ishape iterm].
  cbv zeta in tshape,tterm,ishape,iterm. fold L in tshape. fold I in ishape.
  rewrite tshape,tterm in formed. rewrite ishape,iterm in identity.
  unfold L in formed. unfold I in identity.
  rewrite absolute_mover_image_equality in formed,identity by assumption.
  fold K in formed,identity.
  destruct (typed_cell_endpoints _ _ _ _ _ _ _ formed) as [left right].
  split; [exact left|]. split; [exact right|]. split; [exact identity|].
  intros c full.
  pose proof (absolute_mover_field_placement g k C first) as placed.
  cbv zeta in placed. fold P A in placed.
  assert (Pshape : Sg Last (entries P) = P) by (destruct first; reflexivity).
  assert (morph0 : derivable Sigma (j_args Gamma h (mor_ctx (Sg Last (entries P)) s tau
    (one_mor Last (entries P) s)))) by now rewrite Pshape.
  pose proof (head_morphism_field_at Sigma Gamma (entries P) A [Some 1] s tau h x y c
    placed src tgt morph0 full) as component.
  destruct (AbsoluteParallelCarriedPrefix.absolute_field_carrier_base g k C first) as (tail & Z & es & base).
  cbv zeta in es,base. fold P A in es,base.
  change (base_of (view A) = Some ([var (total entry_size tail)],Z)) in base.
  assert (es0 : entries P = tail ++ [carrier]) by (destruct first; exact es).
  assert (atom : Atom A (part_sources (entries P) (field A [Some 1]) 0) = a).
  { unfold a,atom_of. cbn [part_sources]. unfold inputs. now rewrite base. }
  rewrite atom in component. unfold comp_at in component.
  assert (along_eq : along self_pull Last (entries P) a s tau h (one_mor Last (entries P) s) y =
    pre W (last h (var 0)) (Cel (view (A[^tau])) y)).
  { pose proof (arguments_length _ _ _ _ source) as ws.
    rewrite sg_ctx_length,es0,carrier_signature_width in ws. cbn [entry_size] in ws.
    pose proof (arguments_length _ _ _ _ morph0) as wh. rewrite mor_ctx_length in wh.
    change (length h = total mor_size (entries P)) in wh.
    rewrite es0,carrier_signature_width in wh. cbn [mor_size] in wh.
    unfold a. rewrite es0.
    exact (along_from_carrier self_pull Last tail A Z s tau h (one_mor Last (tail++[carrier]) s) y
      base ltac:(lia) ltac:(lia)). }
  rewrite along_eq,carry,target_type,tshape,tterm in component.
  unfold L in component.
  rewrite absolute_mover_image_equality in component by assumption. exact component.
Qed.
