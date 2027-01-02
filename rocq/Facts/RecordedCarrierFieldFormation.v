(* Typed carrier-field action and its exact comparison at the identity. *)
From Stdlib Require Import List Lia.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import ConeSubstitution RecordedSignatureFormation RecordedSignatureSyntax
  RuleWidths SubstitutionJudgment.
Import ListNotations.

Theorem recorded_carrier_field_formation Sigma Gamma later A Z source target h x y :
  definitions_ok Sigma ->
  base_of (view A) = Some ([var (total entry_size later)], Z) ->
  let es := later ++ [carrier] in let entry := field A [Some 1] in
  let P := Sg Last es in let id := one_mor Last es source in
  operation_entries es -> operation_entry es entry ->
  derivable Sigma (j_ctx (sg_ctx (entry :: es) ++ Gamma)) ->
  derivable Sigma (j_args Gamma (x :: source) (sg_ctx (entry :: es))) ->
  derivable Sigma (j_args Gamma (y :: target) (sg_ctx (entry :: es))) ->
  derivable Sigma (j_args Gamma h (mor_ctx P source target id)) ->
  let W := last source (var 0) in
  let a := atom_of A [Some 1] in
  let out := pre W (last h (var 0)) (Cel (view (A[^target])) y) in
  let point := pre W (last id (var 0)) (Cel (view (A[^source])) x) in
  derivable Sigma (j_ty Gamma
    (eqT (ty_of (hom_of out)) (carried self_pull Last es a source target h id x) (term out))) /\
  derivable Sigma (j_tm Gamma (one_at self_pull Last es a source id x)
    (eqT (ty_of (hom_of point)) (carried self_pull Last es a source source id id x) (term point))).
Proof.
  intros checked base es entry P id fragment placed formed src tgt morph W a out point.
  assert (available : operation_predecessors Sigma es).
  { intros earlier shorter valid. exact (operation_morphism_context_and_identity Sigma checked earlier valid). }
  destruct (RecordedSignatureFormation.operation_new_component Sigma Gamma Last es entry source target h x y
    checked fragment placed formed src tgt morph available) as [component identity].
  assert (src_width : length source = S (total entry_size later)).
  { change (derivable Sigma (j_args Gamma (x::source) (A :: sg_ctx es))) in src.
    apply arguments_ext_iff in src as [src _].
    pose proof (arguments_length _ _ _ _ src) as width. rewrite sg_ctx_length in width.
    unfold es in width. rewrite carrier_signature_width in width. cbn [entry_size] in width. lia. }
  pose proof (arguments_length _ _ _ _ morph) as hwidth.
  rewrite mor_ctx_length in hwidth. unfold sg_mor,P,es in hwidth.
  cbn [entries] in hwidth. rewrite carrier_signature_width in hwidth. cbn [mor_size] in hwidth.
  assert (id_width : length id = S (total mor_size later)).
  { unfold id,es. rewrite one_mor_length,carrier_signature_width. cbn [mor_size]. lia. }
  assert (atom : Atom A (part_sources es entry 0) = a).
  { unfold a,entry,atom_of. cbn [part_sources]. unfold inputs. rewrite base. reflexivity. }
  cbv zeta in component,identity.
  change (derivable Sigma (j_ty Gamma
    (comp_at self_pull Last es (Atom A (part_sources es entry 0)) source target h id x y))) in component.
  change (derivable Sigma (j_tm Gamma (one_at self_pull Last es (Atom A (part_sources es entry 0)) source id x)
    (comp_at self_pull Last es (Atom A (part_sources es entry 0)) source source id id x x))) in identity.
  rewrite atom in component,identity. unfold comp_at in component,identity.
  unfold es,a in component,identity.
  rewrite (along_from_carrier self_pull Last later A Z) in component,identity by (try assumption; lia).
  exact (conj component identity).
Qed.
