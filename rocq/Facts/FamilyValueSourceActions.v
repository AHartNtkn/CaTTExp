(* Source actions for pulled and itself values use the recorded total object. *)
From Stdlib Require Import List.
From CaTTExp.Kernel Require Import Judgments.
From CaTTExp.Facts Require Import BasedSourceActions MorphismSourceWeakening
  RecordedSignatureSyntax RecordedSourceActions SimultaneousWhiskArguments.
Import ListNotations.

Definition uses_object_source (w : value) : Prop :=
  match w with structure _ _ => False | _ => True end.

Lemma value_object_source_map d es σ τ h ones w r :
  uses_object_source w ->
  source_map self_pull d es σ τ h ones (of_value w r) =
  source_map self_pull d es σ τ h ones (of_ty (val_total w) r).
Proof. now destruct w, r. Qed.

Lemma unrecorded_value_source_map d es σ τ h ones w :
  source_map self_pull d es σ τ h ones (of_value w None) = None.
Proof. reflexivity. Qed.

Theorem checked_value_object_source_plug Σ Γ d es σ τ h ones w r :
  definitions_ok Σ -> any_signature (Sg d es) ->
  Forall (derivable Σ) (sg_ok Γ (Sg d es)) ->
  (r <> None -> uses_object_source w) -> operation_source es (val_total w) r ->
  derivable Σ (j_tm (sg_ctx es ++ Γ) (val_total w) star) ->
  derivable Σ (j_args Γ σ (sg_ctx es)) -> derivable Σ (j_args Γ τ (sg_ctx es)) ->
  derivable Σ (j_args Γ h (mor_ctx (Sg d es) σ τ (one_mor d es σ))) ->
  checked_suffix_frames Σ Γ d es ->
  typed_input_plugs Σ Γ [sub (at_ τ) (val_total w)]
    [source_map self_pull d es σ τ h ones (of_value w r)].
Proof.
  intros checked placement premises direct record total source target morphism frames.
  destruct r as [r|].
  - rewrite value_object_source_map by (apply direct; discriminate).
    destruct (checked_recorded_object_source_typed Σ Γ d es σ τ h ones (val_total w) r checked
      placement premises record total source target morphism frames) as (f & -> & typed).
    apply typed_plugs_insert; [|exact typed|constructor].
    constructor; [exact (substitute_relative_term Σ Γ _ σ (val_total w) star checked source total)|constructor].
  - apply typed_plugs_skip. constructor.
Qed.

Local Lemma value_object_renaming f w :
  uses_object_source w -> uses_object_source (tr_value (nat -> nat) (fun g i => var (g i)) up_ren f w).
Proof. now destruct w. Qed.

Definition family_value_atom A w r := Atom A [of_value w r].
Definition family_object_atom A w r := Atom A [of_ty (val_total w) r].

Lemma family_value_along_as_object d es A w r σ τ h ones t :
  (r <> None -> uses_object_source w) ->
  along self_pull d es (family_value_atom A w r) σ τ h ones t =
  along self_pull d es (family_object_atom A w r) σ τ h ones t.
Proof.
  intro direct. unfold along, family_value_atom, family_object_atom. cbn [sources atom_ty map].
  destruct r as [r|]; [|reflexivity].
  rewrite value_object_source_map; [reflexivity|apply direct; discriminate].
Qed.

Lemma family_value_generic_motive_as_object d es A w r σ ones :
  (r <> None -> uses_object_source w /\
    Forall (fun F => length (data F) = fib_size) (value_families w)) ->
  gen_C self_pull d es (family_value_atom A w r) σ ones =
  gen_C self_pull d es (family_object_atom A w r) σ ones.
Proof.
  intro direct. unfold gen_C, along, family_value_atom, family_object_atom.
  cbn [wk_atom sources atom_ty map].
  destruct r as [r|]; [|reflexivity].
  destruct (direct ltac:(discriminate)) as [shape widths].
  rewrite value_object_source_map by now apply value_object_renaming.
  now rewrite value_total_renaming.
Qed.

Theorem family_value_component_as_object d es A w r σ τ h ones x y :
  (r <> None -> uses_object_source w /\
    Forall (fun F => length (data F) = fib_size) (value_families w)) ->
  comp_at self_pull d es (family_value_atom A w r) σ τ h ones x y =
  comp_at self_pull d es (family_object_atom A w r) σ τ h ones x y /\
  one_at self_pull d es (family_value_atom A w r) σ ones x =
  one_at self_pull d es (family_object_atom A w r) σ ones x.
Proof.
  intro direct.
  assert (nonstructural : r <> None -> uses_object_source w)
    by (intro recorded; exact (Logic.proj1 (direct recorded))).
  split.
  - unfold comp_at, carried, point_of.
    now rewrite !family_value_along_as_object, family_value_generic_motive_as_object.
  - unfold one_at, point_of.
    now rewrite family_value_along_as_object, family_value_generic_motive_as_object.
Qed.
